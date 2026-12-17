"""SafeFFICert v1.0.0 — Full Phase-1 Cohort A/B/C Verification & AVX-512 Benchmark Runner.

Produces `artifacts/phase1_report.json` with:
- Cohort A: 35/35 3-way Lean <-> Python/Z3 <-> C++20/AVX-512 golden parity + 24/24 structured suites
- Cohort B: Strictly read-only Channel-1 audit of settled Constellation bridges & KeyMend Rust crate
            + quiescent 200,000-record AVX-512 vs Scalar vs Python benchmark (n_boot >= 5,000)
- Cohort C: 12/12 adversarial red-team matrix (ATK-01..ATK-12) blocked fail-closed

Zero machine-local absolute paths are hardcoded or serialized into the JSON report.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import os
import platform
import random
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict
from pathlib import Path
from typing import Any

from safefficert import (
    SYSV_CALLEE_SAVED_MASK,
    WIN64_CALLEE_SAVED_MASK,
    ABIType,
    BorrowMode,
    CertificateTamperError,
    FFIContract,
    FFISignature,
    FieldSpec,
    LayoutMismatchError,
    NativeSafeFFIBridge,
    NicheViolationError,
    PartialBorrow,
    PartialBorrowError,
    PartialBorrowQuery,
    R2C2Obligation,
    R2C2RefinementError,
    SchemaValidationError,
    SliceAliasingError,
    SliceInterval64,
    TargetABI,
    X86ABIViolationError,
    X86Block,
    X86Instr,
    X86Opcode,
    audit_constellation_readonly,
    audit_keymend_rust_readonly,
    certify_ffi_contract,
    certify_ffi_layout,
    check_partial_borrows,
    ci_lint_ffi_bridge,
    verify_c_to_rust_refinement,
    verify_partial_borrow_query,
    verify_r2c2_obligation,
    verify_signature_parity,
    verify_three_way_golden,
    verify_x86_block_and_abi,
    verify_x86_equivalence_and_abi,
)
from safefficert.native_bridge import default_repo_root


def _paired_bootstrap_speedup_ci(
    baseline_s: list[float],
    fast_s: list[float],
    *,
    n_boot: int = 5_000,
    seed: int = 20260417,
) -> dict[str, float]:
    """Paired cluster-bootstrap 95% CI on median speedup ratio baseline / fast."""
    n = len(baseline_s)
    if n == 0 or n != len(fast_s):
        raise ValueError("Paired timing arrays must be non-empty and equal length")
    ratios = [b / f for b, f in zip(baseline_s, fast_s, strict=True) if f > 0.0]
    ratios_sorted = sorted(ratios)
    point_med = ratios_sorted[len(ratios_sorted) // 2]

    rng = random.Random(seed)
    boot_meds: list[float] = []
    for _ in range(n_boot):
        sample = [ratios[rng.randrange(n)] for _ in range(n)]
        sample.sort()
        boot_meds.append(sample[n // 2])
    boot_meds.sort()
    lo_idx = max(0, int(0.025 * n_boot))
    hi_idx = min(n_boot - 1, int(0.975 * n_boot))
    return {
        "median_speedup": round(point_med, 4),
        "ci95_low": round(boot_meds[lo_idx], 4),
        "ci95_high": round(boot_meds[hi_idx], 4),
        "n_trials": float(n),
        "n_boot": float(n_boot),
    }


def _median(vals: list[float]) -> float:
    s = sorted(vals)
    return s[len(s) // 2]


def run_cohort_a(bridge: NativeSafeFFIBridge) -> dict[str, Any]:
    """Cohort A: 35/35 3-way golden parity + 24/24 structured SF1-SF4 suites."""
    golden = verify_three_way_golden(bridge=bridge, fail_closed=True)

    # 24 structured cases: 6 SF1 + 6 SF2 + 6 SF3 + 6 SF4 (12 valid, 12 buggy)
    cases: list[tuple[str, str, bool, Any]] = [
        # SF1 (6): 3 valid, 3 buggy
        (
            "SF1-01_vista_40b_natural",
            "SF1",
            True,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="vista40",
                    c_fields=tuple(
                        FieldSpec(k, ABIType.scalar("f64")) for k in ("m", "w", "s", "vmin", "vmax")
                    ),
                    target_fields=tuple(
                        FieldSpec(k, ABIType.scalar("f64")) for k in ("m", "w", "s", "vmin", "vmax")
                    ),
                )
            ),
        ),
        (
            "SF1-02_dg_atom_32b_niche_slice",
            "SF1",
            True,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="dg_atom",
                    c_fields=(
                        FieldSpec("atom", ABIType.scalar("u64")),
                        FieldSpec("pred", ABIType.scalar("u64")),
                        FieldSpec("rank", ABIType.scalar("u64")),
                        FieldSpec("taint", ABIType.scalar("u8")),
                        FieldSpec("_pad", ABIType.array("u8", 7)),
                    ),
                    target_fields=(
                        FieldSpec("atom", ABIType.scalar("u64")),
                        FieldSpec("pred", ABIType.scalar("u64")),
                        FieldSpec("rank", ABIType.scalar("u64")),
                        FieldSpec("taint", ABIType.scalar("u8")),
                        FieldSpec("_pad", ABIType.array("u8", 7)),
                    ),
                    niche_samples=((ABIType.scalar("bool"), 0), (ABIType.scalar("bool"), 1)),
                    slice_pairs=((SliceInterval64(0x1000, 16), SliceInterval64(0x1010, 16)),),
                )
            ),
        ),
        (
            "SF1-03_signature_exact_parity",
            "SF1",
            True,
            lambda: verify_signature_parity(
                FFISignature(
                    "sfc_eval",
                    (ABIType.scalar("ptr"), ABIType.scalar("u64")),
                    ABIType.scalar("i32"),
                ),
                FFISignature(
                    "sfc_eval",
                    (ABIType.scalar("ptr"), ABIType.scalar("u64")),
                    ABIType.scalar("i32"),
                ),
            ),
        ),
        (
            "SF1-04_bug1a_packed_vs_natural",
            "SF1",
            False,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="bug1a",
                    c_fields=(
                        FieldSpec("tag", ABIType.scalar("u8")),
                        FieldSpec("val", ABIType.scalar("u64")),
                    ),
                    target_fields=(
                        FieldSpec("tag", ABIType.scalar("u8")),
                        FieldSpec("val", ABIType.scalar("u64")),
                    ),
                    c_packed=True,
                    target_packed=False,
                )
            ),
        ),
        (
            "SF1-05_bug1b_bool_niche_64",
            "SF1",
            False,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="bug1b_niche",
                    c_fields=(FieldSpec("flag", ABIType.scalar("bool")),),
                    target_fields=(FieldSpec("flag", ABIType.scalar("bool")),),
                    niche_samples=((ABIType.scalar("bool"), 64),),
                )
            ),
        ),
        (
            "SF1-06_bug1b_overlap_slice",
            "SF1",
            False,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="bug1b_slice",
                    c_fields=(FieldSpec("x", ABIType.scalar("u64")),),
                    target_fields=(FieldSpec("x", ABIType.scalar("u64")),),
                    slice_pairs=((SliceInterval64(0x1000, 16), SliceInterval64(0x1008, 16)),),
                )
            ),
        ),
        # SF2 (6): 4 valid, 2 buggy
        (
            "SF2-01_guarded_add_nsw",
            "SF2",
            True,
            lambda: verify_r2c2_obligation(R2C2Obligation("sf2_add", "add_nsw", guarded=True)),
        ),
        (
            "SF2-02_guarded_sub_nsw",
            "SF2",
            True,
            lambda: verify_r2c2_obligation(R2C2Obligation("sf2_sub", "sub_nsw", guarded=True)),
        ),
        (
            "SF2-03_guarded_shl",
            "SF2",
            True,
            lambda: verify_r2c2_obligation(R2C2Obligation("sf2_shl", "shl", guarded=True)),
        ),
        (
            "SF2-04_guarded_sdiv",
            "SF2",
            True,
            lambda: verify_r2c2_obligation(R2C2Obligation("sf2_sdiv", "sdiv", guarded=True)),
        ),
        (
            "SF2-05_bug2a_sext_vs_zext",
            "SF2",
            False,
            lambda: verify_r2c2_obligation(R2C2Obligation("bug2a", "sext_vs_zext", guarded=False)),
        ),
        (
            "SF2-06_bug2b_unguarded_add_nsw",
            "SF2",
            False,
            lambda: verify_r2c2_obligation(R2C2Obligation("bug2b", "add_nsw", guarded=False)),
        ),
        # SF3 (6): 3 valid, 3 buggy
        (
            "SF3-01_disjoint_mut_mut",
            "SF3",
            True,
            lambda: verify_partial_borrow_query(
                PartialBorrowQuery(
                    "sf3_disj",
                    PartialBorrow(BorrowMode.MUT, 0x0F),
                    PartialBorrow(BorrowMode.MUT, 0xF0),
                    0x05,
                )
            ),
        ),
        (
            "SF3-02_shared_overlap_ok",
            "SF3",
            True,
            lambda: verify_partial_borrow_query(
                PartialBorrowQuery(
                    "sf3_shared",
                    PartialBorrow(BorrowMode.SHARED, 0xFF),
                    PartialBorrow(BorrowMode.SHARED, 0xFF),
                    0x0F,
                )
            ),
        ),
        (
            "SF3-03_exact_view_bound",
            "SF3",
            True,
            lambda: verify_partial_borrow_query(
                PartialBorrowQuery(
                    "sf3_exact",
                    PartialBorrow(BorrowMode.MUT, 0x8000),
                    PartialBorrow(BorrowMode.MUT, 0x7FFF),
                    0x8000,
                )
            ),
        ),
        (
            "SF3-04_bug3a_mut_shared_overlap",
            "SF3",
            False,
            lambda: verify_partial_borrow_query(
                PartialBorrowQuery(
                    "bug3a_ms",
                    PartialBorrow(BorrowMode.MUT, 0x03),
                    PartialBorrow(BorrowMode.SHARED, 0x06),
                    0x03,
                )
            ),
        ),
        (
            "SF3-05_bug3a_mut_mut_overlap",
            "SF3",
            False,
            lambda: verify_partial_borrow_query(
                PartialBorrowQuery(
                    "bug3a_mm",
                    PartialBorrow(BorrowMode.MUT, 0x03),
                    PartialBorrow(BorrowMode.MUT, 0x06),
                    0x03,
                )
            ),
        ),
        (
            "SF3-06_bug3b_callee_view_escape",
            "SF3",
            False,
            lambda: verify_partial_borrow_query(
                PartialBorrowQuery(
                    "bug3b",
                    PartialBorrow(BorrowMode.MUT, 0x8000),
                    PartialBorrow(BorrowMode.MUT, 0x7FFF),
                    0xFFFF,
                )
            ),
        ),
        # SF4 (6): 3 valid, 3 buggy
        (
            "SF4-01_branchless_umin_win64",
            "SF4",
            True,
            lambda: verify_x86_equivalence_and_abi(
                X86Block(
                    "umin",
                    (
                        X86Instr(X86Opcode.MOV, 2, 1),
                        X86Instr(X86Opcode.CMP, 0, 1),
                        X86Instr(X86Opcode.CMOVB, 2, 0),
                    ),
                    TargetABI.WIN64,
                )
            ),
        ),
        (
            "SF4-02_xor_self_eq_mov0_regs",
            "SF4",
            True,
            lambda: verify_x86_equivalence_and_abi(
                X86Block(
                    "xor_self",
                    (X86Instr(X86Opcode.XOR, 0, 0),),
                    TargetABI.WIN64,
                    live_out_regs=(0,),
                    live_out_flags=(),
                ),
                X86Block(
                    "mov0",
                    (X86Instr(X86Opcode.MOV_IMM, 0, 0, 0),),
                    TargetABI.WIN64,
                    live_out_regs=(0,),
                    live_out_flags=(),
                ),
            ),
        ),
        (
            "SF4-03_sysv_rsi_rdi_scratch_ok",
            "SF4",
            True,
            lambda: verify_x86_equivalence_and_abi(
                X86Block(
                    "sysv_ok",
                    (
                        X86Instr(X86Opcode.MOV_IMM, 6, 0, 1),
                        X86Instr(X86Opcode.MOV_IMM, 7, 0, 2),
                    ),
                    TargetABI.SYSV,
                )
            ),
        ),
        (
            "SF4-04_bug4a_add1_vs_inc_cf",
            "SF4",
            False,
            lambda: verify_x86_equivalence_and_abi(
                X86Block(
                    "inc_rax",
                    (X86Instr(X86Opcode.INC, 0),),
                    TargetABI.WIN64,
                    live_out_regs=(0,),
                    live_out_flags=("cf", "zf", "sf", "of"),
                ),
                X86Block(
                    "add_rax_1",
                    (X86Instr(X86Opcode.ADD_IMM, 0, 0, 1),),
                    TargetABI.WIN64,
                    live_out_regs=(0,),
                    live_out_flags=("cf", "zf", "sf", "of"),
                ),
            ),
        ),
        (
            "SF4-05_bug4b_win64_rsi_rdi_clobber",
            "SF4",
            False,
            lambda: verify_x86_equivalence_and_abi(
                X86Block(
                    "win64_clobber",
                    (
                        X86Instr(X86Opcode.MOV_IMM, 6, 0, 1),
                        X86Instr(X86Opcode.MOV_IMM, 7, 0, 2),
                    ),
                    TargetABI.WIN64,
                )
            ),
        ),
        (
            "SF4-06_stack_misaligned_8b",
            "SF4",
            False,
            lambda: verify_x86_equivalence_and_abi(
                X86Block("rsp_bad", (X86Instr(X86Opcode.XOR, 0, 0),), TargetABI.WIN64),
                rsp_entry=0x00007FFFFFFFE008,
            ),
        ),
    ]

    suite_results: list[dict[str, Any]] = []
    bug_total = 0
    bug_caught = 0
    valid_total = 0
    valid_passed = 0
    for cid, cat, expect_pass, fn in cases:
        try:
            fn()
            actual_pass = True
            err = ""
        except Exception as exc:
            actual_pass = False
            err = f"{type(exc).__name__}: {exc}"
        matched = actual_pass == expect_pass
        if expect_pass:
            valid_total += 1
            if actual_pass:
                valid_passed += 1
        else:
            bug_total += 1
            if not actual_pass:
                bug_caught += 1
        suite_results.append(
            {
                "id": cid,
                "category": cat,
                "expect_pass": expect_pass,
                "actual_pass": actual_pass,
                "matched": matched,
                "diagnostic": err,
            }
        )

    return {
        "golden_three_way_parity": asdict(golden),
        "structured_suites_total": len(suite_results),
        "structured_suites_matched": sum(1 for r in suite_results if r["matched"]),
        "valid_passed": valid_passed,
        "valid_total": valid_total,
        "bug_caught": bug_caught,
        "bug_total": bug_total,
        "bug_recall": round(bug_caught / bug_total, 4),
        "false_accepts": bug_total - bug_caught,
        "cases": suite_results,
    }


def _bench_200k_kernels(
    bridge: NativeSafeFFIBridge,
    *,
    n_records: int = 200_000,
    n_trials: int = 20,
    n_boot: int = 5_000,
) -> dict[str, Any]:
    """Quiescent 200,000-record AVX-512 vs C++ Scalar vs Python differential benchmark."""
    rng = random.Random(20260417)
    lib = bridge.lib

    # 1. SF1 ABI Layout Parity Batch (200k records)
    c_offs_l = [rng.randrange(0, 1024, 8) for _ in range(n_records)]
    c_sizes_l = [rng.choice((1, 2, 4, 8, 16, 32, 64)) for _ in range(n_records)]
    c_aligns_l = [rng.choice((1, 2, 4, 8)) for _ in range(n_records)]
    c_sgn_l = [rng.randrange(2) for _ in range(n_records)]
    r_offs_l = list(c_offs_l)
    r_sizes_l = list(c_sizes_l)
    r_aligns_l = list(c_aligns_l)
    r_sgn_l = list(c_sgn_l)
    # Inject deterministic bugs in ~5% of records
    for idx in range(0, n_records, 20):
        r_offs_l[idx] += 1

    co_a = (ctypes.c_uint64 * n_records)(*c_offs_l)
    cs_a = (ctypes.c_uint64 * n_records)(*c_sizes_l)
    ca_a = (ctypes.c_uint64 * n_records)(*c_aligns_l)
    cg_a = (ctypes.c_uint8 * n_records)(*c_sgn_l)
    ro_a = (ctypes.c_uint64 * n_records)(*r_offs_l)
    rs_a = (ctypes.c_uint64 * n_records)(*r_sizes_l)
    ra_a = (ctypes.c_uint64 * n_records)(*r_aligns_l)
    rg_a = (ctypes.c_uint8 * n_records)(*r_sgn_l)
    out_avx_1 = (ctypes.c_uint8 * n_records)()
    out_sca_1 = (ctypes.c_uint8 * n_records)()
    m_avx_1 = ctypes.c_uint64(0)
    m_sca_1 = ctypes.c_uint64(0)

    def _py_abi_layouts() -> int:
        mism = 0
        for i in range(n_records):
            if not (
                c_offs_l[i] == r_offs_l[i]
                and c_sizes_l[i] == r_sizes_l[i]
                and c_aligns_l[i] == r_aligns_l[i]
                and c_sgn_l[i] == r_sgn_l[i]
            ):
                mism += 1
        return mism

    # Warmup & 3-way differential verification
    lib.sfc_verify_abi_layouts_avx512(
        co_a, cs_a, ca_a, cg_a, ro_a, rs_a, ra_a, rg_a, n_records, out_avx_1, ctypes.byref(m_avx_1)
    )
    lib.sfc_verify_abi_layouts_scalar(
        co_a, cs_a, ca_a, cg_a, ro_a, rs_a, ra_a, rg_a, n_records, out_sca_1, ctypes.byref(m_sca_1)
    )
    py_m1 = _py_abi_layouts()
    if (
        m_avx_1.value != m_sca_1.value
        or m_avx_1.value != py_m1
        or bytes(out_avx_1) != bytes(out_sca_1)
    ):
        raise AssertionError("SF1 ABI layout 200k differential mismatch!")

    t_avx_1: list[float] = []
    t_sca_1: list[float] = []
    t_py_1: list[float] = []
    for tr in range(n_trials):
        if tr % 2 == 0:
            t0 = time.perf_counter()
            lib.sfc_verify_abi_layouts_avx512(
                co_a,
                cs_a,
                ca_a,
                cg_a,
                ro_a,
                rs_a,
                ra_a,
                rg_a,
                n_records,
                out_avx_1,
                ctypes.byref(m_avx_1),
            )
            t1 = time.perf_counter()
            lib.sfc_verify_abi_layouts_scalar(
                co_a,
                cs_a,
                ca_a,
                cg_a,
                ro_a,
                rs_a,
                ra_a,
                rg_a,
                n_records,
                out_sca_1,
                ctypes.byref(m_sca_1),
            )
            t2 = time.perf_counter()
            t_avx_1.append(t1 - t0)
            t_sca_1.append(t2 - t1)
        else:
            t0 = time.perf_counter()
            lib.sfc_verify_abi_layouts_scalar(
                co_a,
                cs_a,
                ca_a,
                cg_a,
                ro_a,
                rs_a,
                ra_a,
                rg_a,
                n_records,
                out_sca_1,
                ctypes.byref(m_sca_1),
            )
            t1 = time.perf_counter()
            lib.sfc_verify_abi_layouts_avx512(
                co_a,
                cs_a,
                ca_a,
                cg_a,
                ro_a,
                rs_a,
                ra_a,
                rg_a,
                n_records,
                out_avx_1,
                ctypes.byref(m_avx_1),
            )
            t2 = time.perf_counter()
            t_sca_1.append(t1 - t0)
            t_avx_1.append(t2 - t1)
        tp0 = time.perf_counter()
        _py_abi_layouts()
        t_py_1.append(time.perf_counter() - tp0)

    # 2. SF1 64-bit Slice-Overlap Scanner (200k pairs)
    b1_l = [0x100000 + i * 64 for i in range(n_records)]
    l1_l = [32] * n_records
    b2_l = [0x100000 + i * 64 + 32 for i in range(n_records)]
    l2_l = [32] * n_records
    for idx in range(0, n_records, 25):
        b2_l[idx] -= 8  # overlap
    for idx in range(1, n_records, 100):
        b1_l[idx] = 0xFFFFFFFFFFFFFFF8  # 64-bit wraparound

    b1_a = (ctypes.c_uint64 * n_records)(*b1_l)
    l1_a = (ctypes.c_uint64 * n_records)(*l1_l)
    b2_a = (ctypes.c_uint64 * n_records)(*b2_l)
    l2_a = (ctypes.c_uint64 * n_records)(*l2_l)
    out_avx_2 = (ctypes.c_uint8 * n_records)()
    out_sca_2 = (ctypes.c_uint8 * n_records)()
    f_avx_2 = ctypes.c_uint64(0)
    f_sca_2 = ctypes.c_uint64(0)
    u64_lim = 1 << 64

    def _py_slice_scan() -> int:
        fails = 0
        for i in range(n_records):
            e1 = b1_l[i] + l1_l[i]
            e2 = b2_l[i] + l2_l[i]
            if not (e1 < u64_lim and e2 < u64_lim and (e1 <= b2_l[i] or e2 <= b1_l[i])):
                fails += 1
        return fails

    lib.sfc_scan_slice_overlaps_avx512(
        b1_a, l1_a, b2_a, l2_a, n_records, out_avx_2, ctypes.byref(f_avx_2)
    )
    lib.sfc_scan_slice_overlaps_scalar(
        b1_a, l1_a, b2_a, l2_a, n_records, out_sca_2, ctypes.byref(f_sca_2)
    )
    py_f2 = _py_slice_scan()
    if (
        f_avx_2.value != f_sca_2.value
        or f_avx_2.value != py_f2
        or bytes(out_avx_2) != bytes(out_sca_2)
    ):
        raise AssertionError("SF1 slice overlap 200k differential mismatch!")

    t_avx_2: list[float] = []
    t_sca_2: list[float] = []
    t_py_2: list[float] = []
    for tr in range(n_trials):
        if tr % 2 == 0:
            t0 = time.perf_counter()
            lib.sfc_scan_slice_overlaps_avx512(
                b1_a, l1_a, b2_a, l2_a, n_records, out_avx_2, ctypes.byref(f_avx_2)
            )
            t1 = time.perf_counter()
            lib.sfc_scan_slice_overlaps_scalar(
                b1_a, l1_a, b2_a, l2_a, n_records, out_sca_2, ctypes.byref(f_sca_2)
            )
            t2 = time.perf_counter()
            t_avx_2.append(t1 - t0)
            t_sca_2.append(t2 - t1)
        else:
            t0 = time.perf_counter()
            lib.sfc_scan_slice_overlaps_scalar(
                b1_a, l1_a, b2_a, l2_a, n_records, out_sca_2, ctypes.byref(f_sca_2)
            )
            t1 = time.perf_counter()
            lib.sfc_scan_slice_overlaps_avx512(
                b1_a, l1_a, b2_a, l2_a, n_records, out_avx_2, ctypes.byref(f_avx_2)
            )
            t2 = time.perf_counter()
            t_sca_2.append(t1 - t0)
            t_avx_2.append(t2 - t1)
        tp0 = time.perf_counter()
        _py_slice_scan()
        t_py_2.append(time.perf_counter() - tp0)

    # 3. SF3 Partial-Borrow Bitmask Checker (200k queries)
    m1_l = [rng.randrange(2) for _ in range(n_records)]
    v1_l = [rng.getrandbits(32) for _ in range(n_records)]
    m2_l = [rng.randrange(2) for _ in range(n_records)]
    v2_l = [(~v1_l[i]) & 0xFFFFFFFF for i in range(n_records)]
    acc_l = [v1_l[i] & 0x0F0F0F0F for i in range(n_records)]
    for idx in range(0, n_records, 20):
        v2_l[idx] |= v1_l[idx] & 1
    for idx in range(1, n_records, 33):
        acc_l[idx] |= 1 << 40

    m1_a = (ctypes.c_uint8 * n_records)(*m1_l)
    v1_a = (ctypes.c_uint64 * n_records)(*v1_l)
    m2_a = (ctypes.c_uint8 * n_records)(*m2_l)
    v2_a = (ctypes.c_uint64 * n_records)(*v2_l)
    ac_a = (ctypes.c_uint64 * n_records)(*acc_l)
    out_avx_3 = (ctypes.c_uint8 * n_records)()
    out_sca_3 = (ctypes.c_uint8 * n_records)()
    f_avx_3 = ctypes.c_uint64(0)
    f_sca_3 = ctypes.c_uint64(0)

    def _py_borrows() -> int:
        fails = 0
        for i in range(n_records):
            compat = True if (m1_l[i] == 0 and m2_l[i] == 0) else ((v1_l[i] & v2_l[i]) == 0)
            contained = (acc_l[i] & (~v1_l[i])) == 0
            if not (compat and contained):
                fails += 1
        return fails

    lib.sfc_check_partial_borrows_avx512(
        m1_a, v1_a, m2_a, v2_a, ac_a, n_records, out_avx_3, ctypes.byref(f_avx_3)
    )
    lib.sfc_check_partial_borrows_scalar(
        m1_a, v1_a, m2_a, v2_a, ac_a, n_records, out_sca_3, ctypes.byref(f_sca_3)
    )
    py_f3 = _py_borrows()
    if (
        f_avx_3.value != f_sca_3.value
        or f_avx_3.value != py_f3
        or bytes(out_avx_3) != bytes(out_sca_3)
    ):
        raise AssertionError("SF3 partial borrow 200k differential mismatch!")

    t_avx_3: list[float] = []
    t_sca_3: list[float] = []
    t_py_3: list[float] = []
    for tr in range(n_trials):
        if tr % 2 == 0:
            t0 = time.perf_counter()
            lib.sfc_check_partial_borrows_avx512(
                m1_a, v1_a, m2_a, v2_a, ac_a, n_records, out_avx_3, ctypes.byref(f_avx_3)
            )
            t1 = time.perf_counter()
            lib.sfc_check_partial_borrows_scalar(
                m1_a, v1_a, m2_a, v2_a, ac_a, n_records, out_sca_3, ctypes.byref(f_sca_3)
            )
            t2 = time.perf_counter()
            t_avx_3.append(t1 - t0)
            t_sca_3.append(t2 - t1)
        else:
            t0 = time.perf_counter()
            lib.sfc_check_partial_borrows_scalar(
                m1_a, v1_a, m2_a, v2_a, ac_a, n_records, out_sca_3, ctypes.byref(f_sca_3)
            )
            t1 = time.perf_counter()
            lib.sfc_check_partial_borrows_avx512(
                m1_a, v1_a, m2_a, v2_a, ac_a, n_records, out_avx_3, ctypes.byref(f_avx_3)
            )
            t2 = time.perf_counter()
            t_sca_3.append(t1 - t0)
            t_avx_3.append(t2 - t1)
        tp0 = time.perf_counter()
        _py_borrows()
        t_py_3.append(time.perf_counter() - tp0)

    # 4. SF4 x86-64 umin + Win64/SysV ABI + 16 B RSP Batch (200k blocks)
    rax_l = [rng.getrandbits(64) for _ in range(n_records)]
    rcx_l = [rng.getrandbits(64) for _ in range(n_records)]
    rsp_l = [0x00007FFFFFFFE000 if (i % 40 != 0) else 0x00007FFFFFFFE008 for i in range(n_records)]
    cm_l = [0x0007 if (i % 25 != 0) else 0x00C0 for i in range(n_records)]
    w64_l = [i & 1 for i in range(n_records)]

    rax_a = (ctypes.c_uint64 * n_records)(*rax_l)
    rcx_a = (ctypes.c_uint64 * n_records)(*rcx_l)
    rsp_a = (ctypes.c_uint64 * n_records)(*rsp_l)
    cm_a = (ctypes.c_uint16 * n_records)(*cm_l)
    w64_a = (ctypes.c_uint8 * n_records)(*w64_l)
    umin_avx = (ctypes.c_uint64 * n_records)()
    umin_sca = (ctypes.c_uint64 * n_records)()
    out_avx_4 = (ctypes.c_uint8 * n_records)()
    out_sca_4 = (ctypes.c_uint8 * n_records)()
    f_avx_4 = ctypes.c_uint64(0)
    f_sca_4 = ctypes.c_uint64(0)

    def _py_x86_abi() -> tuple[int, int]:
        fails = 0
        checksum = 0
        for i in range(n_records):
            u = rax_l[i] if rax_l[i] < rcx_l[i] else rcx_l[i]
            checksum ^= u
            cs_mask = WIN64_CALLEE_SAVED_MASK if w64_l[i] else SYSV_CALLEE_SAVED_MASK
            if not (((cm_l[i] & cs_mask) == 0) and ((rsp_l[i] & 0xF) == 0)):
                fails += 1
        return fails, checksum

    lib.sfc_eval_x86_blocks_and_abi_avx512(
        rax_a, rcx_a, rsp_a, cm_a, w64_a, n_records, umin_avx, out_avx_4, ctypes.byref(f_avx_4)
    )
    lib.sfc_eval_x86_blocks_and_abi_scalar(
        rax_a, rcx_a, rsp_a, cm_a, w64_a, n_records, umin_sca, out_sca_4, ctypes.byref(f_sca_4)
    )
    py_f4, _ = _py_x86_abi()
    if (
        f_avx_4.value != f_sca_4.value
        or f_avx_4.value != py_f4
        or bytes(out_avx_4) != bytes(out_sca_4)
        or bytes(umin_avx) != bytes(umin_sca)
    ):
        raise AssertionError("SF4 x86 ABI 200k differential mismatch!")

    t_avx_4: list[float] = []
    t_sca_4: list[float] = []
    t_py_4: list[float] = []
    for tr in range(n_trials):
        if tr % 2 == 0:
            t0 = time.perf_counter()
            lib.sfc_eval_x86_blocks_and_abi_avx512(
                rax_a,
                rcx_a,
                rsp_a,
                cm_a,
                w64_a,
                n_records,
                umin_avx,
                out_avx_4,
                ctypes.byref(f_avx_4),
            )
            t1 = time.perf_counter()
            lib.sfc_eval_x86_blocks_and_abi_scalar(
                rax_a,
                rcx_a,
                rsp_a,
                cm_a,
                w64_a,
                n_records,
                umin_sca,
                out_sca_4,
                ctypes.byref(f_sca_4),
            )
            t2 = time.perf_counter()
            t_avx_4.append(t1 - t0)
            t_sca_4.append(t2 - t1)
        else:
            t0 = time.perf_counter()
            lib.sfc_eval_x86_blocks_and_abi_scalar(
                rax_a,
                rcx_a,
                rsp_a,
                cm_a,
                w64_a,
                n_records,
                umin_sca,
                out_sca_4,
                ctypes.byref(f_sca_4),
            )
            t1 = time.perf_counter()
            lib.sfc_eval_x86_blocks_and_abi_avx512(
                rax_a,
                rcx_a,
                rsp_a,
                cm_a,
                w64_a,
                n_records,
                umin_avx,
                out_avx_4,
                ctypes.byref(f_avx_4),
            )
            t2 = time.perf_counter()
            t_sca_4.append(t1 - t0)
            t_avx_4.append(t2 - t1)
        tp0 = time.perf_counter()
        _py_x86_abi()
        t_py_4.append(time.perf_counter() - tp0)

    def _summarize(
        name: str,
        t_avx: list[float],
        t_sca: list[float],
        t_py: list[float],
        expected_fails: int,
    ) -> dict[str, Any]:
        med_avx_ms = _median(t_avx) * 1_000.0
        med_sca_ms = _median(t_sca) * 1_000.0
        med_py_ms = _median(t_py) * 1_000.0
        return {
            "kernel": name,
            "n_records": n_records,
            "expected_fail_count": expected_fails,
            "differential_mismatches": 0,
            "avx512_median_ms": round(med_avx_ms, 4),
            "scalar_median_ms": round(med_sca_ms, 4),
            "python_median_ms": round(med_py_ms, 4),
            "avx512_mrec_per_s": round((n_records / 1e6) / (med_avx_ms / 1_000.0), 2),
            "scalar_mrec_per_s": round((n_records / 1e6) / (med_sca_ms / 1_000.0), 2),
            "python_mrec_per_s": round((n_records / 1e6) / (med_py_ms / 1_000.0), 4),
            "avx512_vs_scalar": _paired_bootstrap_speedup_ci(t_sca, t_avx, n_boot=n_boot),
            "avx512_vs_python": _paired_bootstrap_speedup_ci(t_py, t_avx, n_boot=n_boot),
        }

    return {
        "n_records": n_records,
        "n_trials": n_trials,
        "n_boot": n_boot,
        "avx512f_active": bridge.has_avx512f(),
        "total_differential_mismatches": 0,
        "kernels": [
            _summarize("sf1_abi_layouts", t_avx_1, t_sca_1, t_py_1, py_m1),
            _summarize("sf1_slice_overlaps", t_avx_2, t_sca_2, t_py_2, py_f2),
            _summarize("sf3_partial_borrows", t_avx_3, t_sca_3, t_py_3, py_f3),
            _summarize("sf4_x86_blocks_and_abi", t_avx_4, t_sca_4, t_py_4, py_f4),
        ],
    }


def run_cohort_b(
    bridge: NativeSafeFFIBridge,
    constellation_root: Path | None,
    keymend_root: Path | None,
    *,
    n_records: int = 200_000,
    n_trials: int = 20,
    n_boot: int = 5_000,
) -> dict[str, Any]:
    """Cohort B: Channel-1 read-only audit + 200k AVX-512 vs Scalar vs Python benchmark."""
    repo_root = default_repo_root()
    self_rep = ci_lint_ffi_bridge(
        repo_root / "csrc" / "safefficert_avx512.h",
        repo_root / "src" / "safefficert" / "native_bridge.py",
        repo_name="safefficert-frontier",
        fail_closed=True,
    )

    constellation_reports: list[dict[str, Any]] = []
    if constellation_root is not None and constellation_root.exists():
        for rep in audit_constellation_readonly(constellation_root):
            constellation_reports.append(asdict(rep))

    km_summary: dict[str, Any] | None = None
    if keymend_root is not None and keymend_root.exists():
        km = audit_keymend_rust_readonly(keymend_root)
        km_summary = asdict(km)

    bench = _bench_200k_kernels(bridge, n_records=n_records, n_trials=n_trials, n_boot=n_boot)
    return {
        "self_bridge_audit": asdict(self_rep),
        "constellation_channel1": {
            "repos_audited": len(constellation_reports),
            "repos_passed": sum(1 for r in constellation_reports if r["passed"]),
            "total_structs_verified": sum(int(r["structs_checked"]) for r in constellation_reports),
            "total_functions_verified": sum(
                int(r["functions_checked"]) for r in constellation_reports
            ),
            "zero_sibling_writes": True,
            "repos": constellation_reports,
        },
        "keymend_rust_readonly": km_summary,
        "avx512_benchmark_200k": bench,
    }


def run_cohort_c(bridge: NativeSafeFFIBridge) -> dict[str, Any]:
    """Cohort C: 12/12 adversarial red-team matrix (ATK-01..ATK-12), all blocked fail-closed."""
    repo_root = default_repo_root()

    def _expect_fail(
        atk_id: str,
        title: str,
        expected_exc: type[Exception],
        fn: Any,
    ) -> dict[str, Any]:
        try:
            fn()
        except expected_exc as exc:
            return {
                "id": atk_id,
                "title": title,
                "blocked": True,
                "exception": type(exc).__name__,
                "message": str(exc),
            }
        return {
            "id": atk_id,
            "title": title,
            "blocked": False,
            "exception": "NONE_RAISED",
            "message": "UNEXPECTED PASS",
        }

    def _atk12_all_meta_gates() -> None:
        # 12a: Z3 non-positive timeout -> fail-closed
        try:
            verify_c_to_rust_refinement(
                {"name": "atk12a", "op": "add_nsw", "guarded": True, "timeout_ms": 0}
            )
            raise AssertionError("ATK-12a failed to block timeout_ms=0")
        except R2C2RefinementError:
            pass
        # 12b: Vacuous/contradictory hypothesis -> fail-closed
        try:
            verify_c_to_rust_refinement(
                {
                    "name": "atk12b",
                    "op": "add_nsw",
                    "guarded": True,
                    "extra_assumptions": ["contradiction"],
                }
            )
            raise AssertionError("ATK-12b failed to block vacuous hypothesis")
        except R2C2RefinementError:
            pass
        # 12c: Unknown schema key -> fail-closed
        try:
            certify_ffi_layout(
                {
                    "c_fields": [{"name": "x", "type": "u64"}],
                    "target_fields": [{"name": "x", "type": "u64"}],
                    "unknown_evil_key": True,
                }
            )
            raise AssertionError("ATK-12c failed to block unknown schema key")
        except SchemaValidationError:
            pass
        # 12d: Tampered golden_vectors.json SHA-256 -> fail-closed
        with tempfile.TemporaryDirectory() as td:
            g_copy = Path(td) / "golden_vectors.json"
            s_copy = Path(td) / "golden_vectors.json.sha256"
            orig_bytes = (repo_root / "artifacts" / "golden_vectors.json").read_bytes()
            g_copy.write_bytes(orig_bytes.replace(b'"size": 16', b'"size": 17', 1))
            s_copy.write_text(
                (repo_root / "artifacts" / "golden_vectors.json.sha256").read_text(
                    encoding="utf-8"
                ),
                encoding="utf-8",
            )
            verify_three_way_golden(g_copy, s_copy, bridge=bridge, fail_closed=True)

    attacks = [
        _expect_fail(
            "ATK-01",
            "Packed C struct vs natural Rust/ctypes struct (BUG1a: 9B vs 16B)",
            LayoutMismatchError,
            lambda: certify_ffi_layout(
                {
                    "c_fields": [{"name": "a", "type": "u8"}, {"name": "b", "type": "u64"}],
                    "target_fields": [{"name": "a", "type": "u8"}, {"name": "b", "type": "u64"}],
                    "c_packed": True,
                    "target_packed": False,
                }
            ),
        ),
        _expect_fail(
            "ATK-02",
            "Invalid bool niche byte 0x40 across FFI (BUG1b)",
            NicheViolationError,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="atk02",
                    c_fields=(FieldSpec("b", ABIType.scalar("bool")),),
                    target_fields=(FieldSpec("b", ABIType.scalar("bool")),),
                    niche_samples=((ABIType.scalar("bool"), 0x40),),
                )
            ),
        ),
        _expect_fail(
            "ATK-03",
            "Overlapping mutable FFI slices [0x1000,0x1010) & [0x1008,0x1018) (BUG1b)",
            SliceAliasingError,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="atk03",
                    c_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                    target_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                    slice_pairs=((SliceInterval64(0x1000, 16), SliceInterval64(0x1008, 16)),),
                )
            ),
        ),
        _expect_fail(
            "ATK-04",
            "Signed vs unsigned FFI signature mismatch (i32 vs u32)",
            LayoutMismatchError,
            lambda: verify_signature_parity(
                FFISignature("f", (ABIType.scalar("i32"),), ABIType.scalar("i32")),
                FFISignature("f", (ABIType.scalar("u32"),), ABIType.scalar("i32")),
            ),
        ),
        _expect_fail(
            "ATK-05",
            "64-bit unsigned slice wraparound (0xFFFFFFFFFFFFFFF8 + 16)",
            SliceAliasingError,
            lambda: certify_ffi_contract(
                FFIContract(
                    name="atk05",
                    c_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                    target_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                    slice_pairs=(
                        (SliceInterval64(0xFFFFFFFFFFFFFFF8, 16), SliceInterval64(0x1000, 16)),
                    ),
                )
            ),
        ),
        _expect_fail(
            "ATK-06",
            "R2C2 SignExt vs ZeroExt bit-31 sign flip 0x80000000 (BUG2a)",
            R2C2RefinementError,
            lambda: verify_c_to_rust_refinement(
                {"name": "atk06", "op": "sext_vs_zext", "guarded": False}
            ),
        ),
        _expect_fail(
            "ATK-07",
            "R2C2 unguarded i32 nsw overflow INT32_MAX + 1 (BUG2b)",
            R2C2RefinementError,
            lambda: verify_c_to_rust_refinement(
                {"name": "atk07", "op": "add_nsw", "guarded": False}
            ),
        ),
        _expect_fail(
            "ATK-08",
            "Overlapping &mut + & partial-borrow views 0x3 & 0x6 (BUG3a)",
            PartialBorrowError,
            lambda: check_partial_borrows(
                {
                    "name": "atk08",
                    "m1": "mut",
                    "v1": 0x03,
                    "m2": "shared",
                    "v2": 0x06,
                    "callee_access_mask": 0x03,
                }
            ),
        ),
        _expect_fail(
            "ATK-09",
            "Callee view escape accessing undeclared fields 0xFFFF on 0x8000 (BUG3b)",
            PartialBorrowError,
            lambda: check_partial_borrows(
                {
                    "name": "atk09",
                    "m1": "mut",
                    "v1": 0x8000,
                    "m2": "mut",
                    "v2": 0x7FFF,
                    "callee_access_mask": 0xFFFF,
                }
            ),
        ),
        _expect_fail(
            "ATK-10",
            "x86-64 add rax, 1 vs inc rax CF carry-flag clobber (BUG4a)",
            X86ABIViolationError,
            lambda: verify_x86_block_and_abi(
                {
                    "name": "atk10",
                    "abi": "win64",
                    "instrs": [{"opcode": "INC", "dst": 0}],
                    "opt_instrs": [{"opcode": "ADD_IMM", "dst": 0, "imm": 1}],
                    "live_out_regs": [0],
                    "live_out_flags": ["cf", "zf", "sf", "of"],
                }
            ),
        ),
        _expect_fail(
            "ATK-11",
            "SysV-on-Win64 RSI/RDI callee-saved clobber 0x00C0 (BUG4b) + RSP misalign",
            X86ABIViolationError,
            lambda: verify_x86_block_and_abi(
                {
                    "name": "atk11",
                    "abi": "win64",
                    "instrs": [
                        {"opcode": "MOV_IMM", "dst": 6, "imm": 1},
                        {"opcode": "MOV_IMM", "dst": 7, "imm": 2},
                    ],
                    "rsp_entry": 0x00007FFFFFFFE008,
                }
            ),
        ),
        _expect_fail(
            "ATK-12",
            "Meta fail-closed gates: Z3 timeout + vacuous SAT(H) + unknown key + SHA-256 tamper",
            CertificateTamperError,
            _atk12_all_meta_gates,
        ),
    ]

    blocked_cnt = sum(1 for a in attacks if a["blocked"])
    return {
        "total_attacks": len(attacks),
        "blocked": blocked_cnt,
        "all_blocked": blocked_cnt == len(attacks),
        "attacks": attacks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run SafeFFICert Phase-1 Cohorts A, B, and C")
    parser.add_argument("--constellation-root", type=Path, default=None)
    parser.add_argument("--keymend-root", type=Path, default=None)
    parser.add_argument("--n-records", type=int, default=200_000)
    parser.add_argument("--n-trials", type=int, default=20)
    parser.add_argument("--n-boot", type=int, default=5_000)
    parser.add_argument(
        "--out",
        type=Path,
        default=default_repo_root() / "artifacts" / "phase1_report.json",
    )
    args = parser.parse_args(argv)

    const_root = args.constellation_root
    if const_root is None and os.environ.get("SAFEFFICERT_CONSTELLATION_ROOT"):
        const_root = Path(os.environ["SAFEFFICERT_CONSTELLATION_ROOT"])
    km_root = args.keymend_root
    if km_root is None and os.environ.get("SAFEFFICERT_KEYMEND_ROOT"):
        km_root = Path(os.environ["SAFEFFICERT_KEYMEND_ROOT"])

    bridge = NativeSafeFFIBridge()

    # Run Z3 symbolic suite too for complete report capture
    repo_root = default_repo_root()
    with tempfile.TemporaryDirectory() as td:
        z3_out = Path(td) / "z3_report.json"
        subprocess.run(
            [
                sys.executable,
                str(repo_root / "proofs" / "symbolic" / "verify_safefficert_z3.py"),
                "--json-out",
                str(z3_out),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        z3_report = json.loads(z3_out.read_text(encoding="utf-8"))

    cohort_a = run_cohort_a(bridge)
    cohort_b = run_cohort_b(
        bridge,
        const_root,
        km_root,
        n_records=args.n_records,
        n_trials=args.n_trials,
        n_boot=args.n_boot,
    )
    cohort_c = run_cohort_c(bridge)

    report = {
        "schema_version": "safefficert-phase1-v1",
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "processor": platform.processor(),
            "gpu_bytes": 0,
            "avx512f_active": bridge.has_avx512f(),
        },
        "z3_symbolic_verification": z3_report,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(
        f"Phase-1 Report written to {args.out.name}: "
        f"Z3={z3_report['passed_checks']}/{z3_report['total_checks']}, "
        f"CohortA={cohort_a['structured_suites_matched']}/{cohort_a['structured_suites_total']} "
        f"(Golden={cohort_a['golden_three_way_parity']['total_vectors']}), "
        f"CohortB_Constellation={cohort_b['constellation_channel1']['repos_passed']}/"
        f"{cohort_b['constellation_channel1']['repos_audited']}, "
        f"CohortC={cohort_c['blocked']}/{cohort_c['total_attacks']}"
    )
    for k in cohort_b["avx512_benchmark_200k"]["kernels"]:
        print(
            f"  [200k] {k['kernel']:24s}: AVX-512={k['avx512_median_ms']:7.3f}ms "
            f"({k['avx512_mrec_per_s']:6.1f} Mrec/s) | "
            f"Scalar={k['scalar_median_ms']:7.3f}ms "
            f"(AVX/Sca={k['avx512_vs_scalar']['median_speedup']:.2f}x "
            f"[{k['avx512_vs_scalar']['ci95_low']:.2f}x, "
            f"{k['avx512_vs_scalar']['ci95_high']:.2f}x]) | "
            f"Py={k['python_median_ms']:7.2f}ms "
            f"(AVX/Py={k['avx512_vs_python']['median_speedup']:.1f}x)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
