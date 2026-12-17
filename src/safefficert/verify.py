"""3-Way Semantic-Fidelity Verifier: Lean 4.37.0 Golden Vectors <-> Python/Z3 <-> C++20/AVX-512."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .ffi_layout import layout_struct, verify_niche_value
from .ir import (
    ABIType,
    BorrowMode,
    CertificateTamperError,
    FieldSpec,
    PartialBorrow,
    PartialBorrowQuery,
    SliceInterval64,
    TargetABI,
    X86Instr,
    X86Opcode,
    X86RegState,
)
from .native_bridge import NativeSafeFFIBridge, default_repo_root
from .partial_borrow import verify_partial_borrow_query
from .r2c2_refiner import eval_r2c2_add_concrete
from .sail_x86_abi import abi_clobber_safe, eval_x86_block, stack_aligned_16

_X86_GOLDEN_BLOCKS: dict[str, tuple[X86Instr, ...]] = {
    "branchless_umin_lt": (
        X86Instr(X86Opcode.MOV, 2, 1),
        X86Instr(X86Opcode.CMP, 0, 1),
        X86Instr(X86Opcode.CMOVB, 2, 0),
    ),
    "branchless_umin_gt": (
        X86Instr(X86Opcode.MOV, 2, 1),
        X86Instr(X86Opcode.CMP, 0, 1),
        X86Instr(X86Opcode.CMOVB, 2, 0),
    ),
    "branchless_umax_gt": (
        X86Instr(X86Opcode.MOV, 2, 1),
        X86Instr(X86Opcode.CMP, 0, 1),
        X86Instr(X86Opcode.CMOVA, 2, 0),
    ),
    "bug4a_add_imm1_cf_clobber": (X86Instr(X86Opcode.ADD_IMM, 0, 0, 1),),
    "bug4a_inc_cf_preserve": (X86Instr(X86Opcode.INC, 0),),
    "bug4b_sysv_rsi_rdi_clobber": (
        X86Instr(X86Opcode.MOV_IMM, 6, 0, 1),
        X86Instr(X86Opcode.MOV_IMM, 7, 0, 2),
    ),
    "stack_misaligned_8b": (X86Instr(X86Opcode.XOR, 0, 0),),
}


def _fields_from_sizes_aligns(sizes: list[int], aligns: list[int]) -> tuple[FieldSpec, ...]:
    out: list[FieldSpec] = []
    for idx, (sz, al) in enumerate(zip(sizes, aligns, strict=True)):
        if al == 1 and sz == 1:
            ty = ABIType.scalar("u8")
        elif al == 1 and sz > 1:
            ty = ABIType.array("u8", sz)
        elif al == 2 and sz == 2:
            ty = ABIType.scalar("u16")
        elif al == 4 and sz == 4:
            ty = ABIType.scalar("u32")
        elif al == 8 and sz == 8:
            ty = ABIType.scalar("u64")
        elif sz % al == 0 and al in (2, 4, 8):
            base = {2: "u16", 4: "u32", 8: "u64"}[al]
            ty = ABIType.array(base, sz // al)
        else:
            raise CertificateTamperError(f"Unsupported golden field shape: size={sz}, align={al}")
        out.append(FieldSpec(name=f"f{idx}", ty=ty))
    return tuple(out)


@dataclass(frozen=True)
class ThreeWayParityReport:
    passed: bool
    sha256_expected: str
    sha256_python: str
    sha256_cpp: str
    total_vectors: int
    mismatches: tuple[str, ...]
    section_counts: dict[str, int]


def verify_three_way_golden(
    golden_path: Path | None = None,
    sha256_path: Path | None = None,
    bridge: NativeSafeFFIBridge | None = None,
    *,
    fail_closed: bool = True,
) -> ThreeWayParityReport:
    """Verify Lean 4.37.0 golden_vectors.json + .sha256 against Python/Z3 and C++20/AVX-512."""
    root = default_repo_root()
    g_path = (
        golden_path if golden_path is not None else (root / "artifacts" / "golden_vectors.json")
    )
    s_path = sha256_path if sha256_path is not None else Path(f"{g_path}.sha256")
    if not g_path.exists():
        raise CertificateTamperError(f"Missing golden vectors file: {g_path}")
    if not s_path.exists():
        raise CertificateTamperError(f"Missing golden SHA-256 sidecar: {s_path}")

    raw_bytes = g_path.read_bytes()
    expected_sha = s_path.read_text(encoding="utf-8").strip().split()[0].lower()
    py_sha = hashlib.sha256(raw_bytes).hexdigest().lower()

    dll = bridge if bridge is not None else NativeSafeFFIBridge()
    cpp_sha = dll.sha256_canonical(raw_bytes).lower()

    mismatches: list[str] = []
    if expected_sha != py_sha or expected_sha != cpp_sha or py_sha != cpp_sha:
        mismatches.append(
            f"SHA-256 integrity mismatch: sidecar={expected_sha}, py={py_sha}, cpp={cpp_sha}"
        )
        if fail_closed:
            raise CertificateTamperError(mismatches[-1])

    data: dict[str, Any] = json.loads(raw_bytes.decode("utf-8"))
    counts: dict[str, int] = {}

    # 1. SF1 Layouts (Lean == Python == C++ compute & AVX-512/Scalar batch)
    sf1_layouts = data["sf1_layouts"]
    counts["sf1_layouts"] = len(sf1_layouts)
    for row in sf1_layouts:
        rid = row["id"]
        packed = bool(row["packed"])
        sizes = [int(x) for x in row["sizes"]]
        aligns = [int(x) for x in row["aligns"]]
        expected_offs = [int(x) for x in row["offsets"]]
        fields = _fields_from_sizes_aligns(sizes, aligns)
        py_lay = layout_struct(fields, packed=packed)
        py_offs = [f.offset for f in py_lay.fields]
        cpp_offs, cpp_sz, cpp_al = dll.compute_struct_layout(sizes, aligns, packed=packed)
        if (
            py_offs != expected_offs
            or py_lay.size != row["size"]
            or py_lay.align != row["align"]
            or cpp_offs != expected_offs
            or cpp_sz != row["size"]
            or cpp_al != row["align"]
        ):
            mismatches.append(f"sf1_layouts/{rid}: Lean != Python != C++")

        # Also check AVX-512 vs Scalar batch field parity
        n_f = len(expected_offs)
        z_sgn = [0] * n_f
        avx_ok, avx_m = dll.verify_abi_layouts_batch(
            expected_offs, sizes, aligns, z_sgn, cpp_offs, sizes, aligns, z_sgn, use_avx512=True
        )
        sca_ok, sca_m = dll.verify_abi_layouts_batch(
            expected_offs, sizes, aligns, z_sgn, cpp_offs, sizes, aligns, z_sgn, use_avx512=False
        )
        if avx_m != 0 or sca_m != 0 or avx_ok != sca_ok:
            mismatches.append(f"sf1_layouts/{rid}: AVX-512 vs Scalar parity mismatch")

    # 2. SF1 Niches
    sf1_niches = data["sf1_niches"]
    counts["sf1_niches"] = len(sf1_niches)
    bool_ty = ABIType.scalar("bool")
    for row in sf1_niches:
        py_ok = verify_niche_value(bool_ty, int(row["raw"]), fail_closed=False)
        if py_ok != bool(row["valid"]):
            mismatches.append(f"sf1_niches/{row['id']}: Lean={row['valid']} vs Py={py_ok}")

    # 3. SF1 Slices (Lean == Python == C++ AVX-512 & Scalar)
    sf1_slices = data["sf1_slices"]
    counts["sf1_slices"] = len(sf1_slices)
    b1s = [int(r["base1"]) for r in sf1_slices]
    l1s = [int(r["len1"]) for r in sf1_slices]
    b2s = [int(r["base2"]) for r in sf1_slices]
    l2s = [int(r["len2"]) for r in sf1_slices]
    avx_s, _ = dll.scan_slice_overlaps_batch(b1s, l1s, b2s, l2s, use_avx512=True)
    sca_s, _ = dll.scan_slice_overlaps_batch(b1s, l1s, b2s, l2s, use_avx512=False)
    for idx, row in enumerate(sf1_slices):
        s1 = SliceInterval64(b1s[idx], l1s[idx])
        s2 = SliceInterval64(b2s[idx], l2s[idx])
        py_nw1, py_nw2 = s1.no_wrap(), s2.no_wrap()
        py_disj = s1.disjoint(s2)
        py_safe = py_nw1 and py_nw2 and py_disj
        if (
            py_nw1 != bool(row["no_wrap1"])
            or py_nw2 != bool(row["no_wrap2"])
            or py_disj != bool(row["disjoint"])
            or py_safe != bool(row["safe"])
            or bool(avx_s[idx]) != bool(row["safe"])
            or bool(sca_s[idx]) != bool(row["safe"])
        ):
            mismatches.append(f"sf1_slices/{row['id']}: 3-way slice mismatch")

    # 4. SF2 R2C2 Concrete + Bit-Exact Sign/Zero-Ext Parity
    sf2_r2c2 = data["sf2_r2c2"]
    counts["sf2_r2c2"] = len(sf2_r2c2)
    for row in sf2_r2c2:
        got = eval_r2c2_add_concrete(int(row["a"]), int(row["b"]))
        for k in (
            "sext_a",
            "zext_a",
            "sext_sum32",
            "sum_sext64",
            "nsw_guard",
            "add_refines",
            "sext_eq_zext",
        ):
            if got[k] != row[k]:
                mismatches.append(f"sf2_r2c2/{row['id']}.{k}: Lean={row[k]} vs Py={got[k]}")

    # 5. SF3 Partial Borrows (Lean == Python == C++ AVX-512 & Scalar)
    sf3_borrows = data["sf3_borrows"]
    counts["sf3_borrows"] = len(sf3_borrows)
    m1s = [1 if r["m1"] == "mut" else 0 for r in sf3_borrows]
    v1s = [int(r["v1"]) for r in sf3_borrows]
    m2s = [1 if r["m2"] == "mut" else 0 for r in sf3_borrows]
    v2s = [int(r["v2"]) for r in sf3_borrows]
    accs = [int(r["access"]) for r in sf3_borrows]
    avx_b, _ = dll.check_partial_borrows_batch(m1s, v1s, m2s, v2s, accs, use_avx512=True)
    sca_b, _ = dll.check_partial_borrows_batch(m1s, v1s, m2s, v2s, accs, use_avx512=False)
    for idx, row in enumerate(sf3_borrows):
        q = PartialBorrowQuery(
            name=row["id"],
            b1=PartialBorrow(BorrowMode(row["m1"]), v1s[idx]),
            b2=PartialBorrow(BorrowMode(row["m2"]), v2s[idx]),
            callee_access_mask=accs[idx],
        )
        rec = verify_partial_borrow_query(q, fail_closed=False)
        if (
            rec.compatible != bool(row["compatible"])
            or rec.view_contained != bool(row["view_contained"])
            or rec.safe != bool(row["safe"])
            or bool(avx_b[idx]) != bool(row["safe"])
            or bool(sca_b[idx]) != bool(row["safe"])
        ):
            mismatches.append(f"sf3_borrows/{row['id']}: 3-way borrow mismatch")

    # 6. SF4 sail-x86 Blocks & Win64/SysV ABI (Lean == Python == C++)
    sf4_x86 = data["sf4_x86"]
    counts["sf4_x86"] = len(sf4_x86)
    for row in sf4_x86:
        rid = row["id"]
        blk = _X86_GOLDEN_BLOCKS[rid]
        st0 = X86RegState.default_aligned(
            rax=int(row["rax_in"]),
            rcx=int(row["rcx_in"]),
            rsp=int(row["rsp_in"]),
            cf=bool(row["cf_in"]),
        )
        py_st = eval_x86_block(st0, blk)
        cpp_st, cpp_cmask = dll.eval_x86_block(st0, blk)
        py_w64 = abi_clobber_safe(TargetABI.WIN64, cpp_cmask)
        py_sysv = abi_clobber_safe(TargetABI.SYSV, cpp_cmask)
        py_rsp = stack_aligned_16(int(row["rsp_in"]))
        if (
            py_st != cpp_st
            or py_st.regs[0] != int(row["rax_out"])
            or py_st.regs[2] != int(row["rdx_out"])
            or py_st.cf != bool(row["cf_out"])
            or py_st.zf != bool(row["zf_out"])
            or py_st.sf != bool(row["sf_out"])
            or py_st.of != bool(row["of_out"])
            or cpp_cmask != int(row["clobber_mask"])
            or py_w64 != bool(row["win64_safe"])
            or py_sysv != bool(row["sysv_safe"])
            or py_rsp != bool(row["rsp_aligned16"])
        ):
            mismatches.append(f"sf4_x86/{rid}: 3-way x86-64/ABI mismatch")

    # Also verify AVX-512 vs Scalar batch x86/ABI verifier on all 7 rows
    raxs = [int(r["rax_in"]) for r in sf4_x86]
    rcxs = [int(r["rcx_in"]) for r in sf4_x86]
    rsps = [int(r["rsp_in"]) for r in sf4_x86]
    cmasks = [int(r["clobber_mask"]) for r in sf4_x86]
    w64_flags = [1] * len(sf4_x86)
    avx_u, avx_ok, _ = dll.eval_x86_blocks_and_abi_batch(
        raxs, rcxs, rsps, cmasks, w64_flags, use_avx512=True
    )
    sca_u, sca_ok, _ = dll.eval_x86_blocks_and_abi_batch(
        raxs, rcxs, rsps, cmasks, w64_flags, use_avx512=False
    )
    if avx_u != sca_u or avx_ok != sca_ok:
        mismatches.append("sf4_x86: AVX-512 vs Scalar batch x86/ABI mismatch")
    for idx, row in enumerate(sf4_x86):
        exp_ok = bool(row["win64_safe"]) and bool(row["rsp_aligned16"])
        if bool(avx_ok[idx]) != exp_ok or avx_u[idx] != min(raxs[idx], rcxs[idx]):
            mismatches.append(f"sf4_x86/{row['id']}: batch ABI/umin mismatch")

    total = sum(counts.values())
    passed = len(mismatches) == 0
    if fail_closed and not passed:
        raise CertificateTamperError("; ".join(mismatches))

    return ThreeWayParityReport(
        passed=passed,
        sha256_expected=expected_sha,
        sha256_python=py_sha,
        sha256_cpp=cpp_sha,
        total_vectors=total,
        mismatches=tuple(mismatches),
        section_counts=counts,
    )
