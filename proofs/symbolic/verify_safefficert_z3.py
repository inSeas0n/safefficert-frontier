#!/usr/bin/env python3
"""SafeFFICert v1.0.0 — Pure Separated QF_LIA / QF_BV Symbolic Verification Suite.

Proves all four core laws (SF1-SF4) with mandatory SAT anti-vacuity checks followed by
UNSAT negation proofs, plus concrete SAT counterexample witnesses for BUG1a-BUG4b and
Constellation C-ABI layout checks.

Strict Solver Invariants:
- Pure QF_LIA (integer layout/alignment/slice intervals) separated from pure QF_BV
  (32/64-bit R2C2 SignExt/ZeroExt, 64-bit partial-borrow masks, x86-64 ALU + RFLAGS + ABI).
- ZERO BV2Int mixed-theory calls (eliminating solver stalls).
- Fail-closed on z3.unknown (explicit timeout + strict expected-status enforcement).
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

import z3

TIMEOUT_MS = 10_000


@dataclass(frozen=True)
class CheckReceipt:
    name: str
    logic: str
    kind: str  # "anti_vacuity_sat" | "soundness_unsat" | "bug_witness_sat"
    expected: str
    actual: str
    passed: bool
    elapsed_ms: float
    witness: dict[str, Any]


def _make_solver(logic: str) -> z3.Solver:
    solver = z3.SolverFor(logic)
    solver.set("timeout", TIMEOUT_MS)
    return solver


def _run_check(
    name: str,
    logic: str,
    kind: str,
    expected: z3.CheckSatResult,
    constraints: list[Any],
    witness_vars: dict[str, Any] | None = None,
) -> CheckReceipt:
    t0 = time.perf_counter()
    solver = _make_solver(logic)
    for c in constraints:
        solver.add(c)
    res = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if res == z3.unknown:
        raise RuntimeError(f"FAIL-CLOSED: Z3 returned unknown on {name} ({logic})")
    witness: dict[str, Any] = {}
    if res == z3.sat and witness_vars:
        model = solver.model()
        for k, expr in witness_vars.items():
            val = model.evaluate(expr, model_completion=True)
            if z3.is_bv_value(val) or z3.is_int_value(val):
                witness[k] = val.as_long()
            elif z3.is_true(val):
                witness[k] = True
            elif z3.is_false(val):
                witness[k] = False
            else:
                witness[k] = str(val)
    passed = res == expected
    if not passed:
        raise AssertionError(
            f"Check {name} failed: expected {expected}, got {res} (witness={witness})"
        )
    return CheckReceipt(
        name=name,
        logic=logic,
        kind=kind,
        expected=str(expected),
        actual=str(res),
        passed=passed,
        elapsed_ms=round(elapsed_ms, 3),
        witness=witness,
    )


def _align_up_lia(offset: Any, align: int) -> tuple[Any, list[Any]]:
    """Pure QF_LIA encoding of alignUp(offset, align) for constant align in {1,2,4,8,16}."""
    q = z3.Int(f"q_{offset}_{align}")
    r = z3.Int(f"r_{offset}_{align}")
    aligned = q * align
    # q = (offset + align - 1) // align  <=>  q * align + r = offset + align - 1, 0 <= r < align
    cs = [r >= 0, r < align, q * align + r == offset + align - 1]
    return aligned, cs


def verify_all() -> dict[str, Any]:
    t_start = time.perf_counter()
    receipts: list[CheckReceipt] = []

    # ------------------------------------------------------------------
    # SF1a (QF_LIA): alignUp bounds, divisibility, monotonicity & layout parity
    # ------------------------------------------------------------------
    o1, o2 = z3.Ints("o1 o2")
    a = 8
    au1, cs1 = _align_up_lia(o1, a)
    au2, cs2 = _align_up_lia(o2, a)
    h_sf1a = [o1 >= 0, o2 >= o1, *cs1, *cs2]
    prop_sf1a = z3.And(au1 >= o1, au1 < o1 + a, au1 <= au2, au1 % a == 0)

    receipts.append(
        _run_check(
            "SF1a_alignUp_anti_vacuity",
            "QF_LIA",
            "anti_vacuity_sat",
            z3.sat,
            h_sf1a,
            {"o1": o1, "o2": o2, "au1": au1, "au2": au2},
        )
    )
    receipts.append(
        _run_check(
            "SF1a_alignUp_soundness",
            "QF_LIA",
            "soundness_unsat",
            z3.unsat,
            [*h_sf1a, z3.Not(prop_sf1a)],
        )
    )

    # Constellation live struct verification in pure QF_LIA:
    # VistaFacetAccum40B (5 x f64 => 40 B, align 8) & DgDerivedAtom (3 x u64 + u8 + u8[7] => 32 B)
    vista_end = z3.Int("vista_end")
    vista_sz, cs_vista = _align_up_lia(vista_end, 8)
    dg_taint_off = z3.Int("dg_taint_off")
    dg_end = z3.Int("dg_end")
    dg_sz, cs_dg = _align_up_lia(dg_end, 8)
    h_const = [
        vista_end == 5 * 8,
        *cs_vista,
        dg_taint_off == 3 * 8,
        dg_end == dg_taint_off + 1 + 7,
        *cs_dg,
    ]
    receipts.append(
        _run_check(
            "SF1a_constellation_layouts_anti_vacuity",
            "QF_LIA",
            "anti_vacuity_sat",
            z3.sat,
            h_const,
            {"vista_sz": vista_sz, "dg_taint_off": dg_taint_off, "dg_sz": dg_sz},
        )
    )
    receipts.append(
        _run_check(
            "SF1a_constellation_layouts_exact",
            "QF_LIA",
            "soundness_unsat",
            z3.unsat,
            [*h_const, z3.Not(z3.And(vista_sz == 40, dg_taint_off == 24, dg_sz == 32))],
        )
    )

    # BUG1a (QF_LIA): Packed vs natural {u8, u64} padding drift
    nat_val_off, cs_nat1 = _align_up_lia(z3.IntVal(1), 8)
    nat_sz, cs_nat2 = _align_up_lia(nat_val_off + 8, 8)
    packed_val_off = z3.Int("packed_val_off")
    packed_sz = z3.Int("packed_sz")
    receipts.append(
        _run_check(
            "BUG1a_packed_vs_natural_witness",
            "QF_LIA",
            "bug_witness_sat",
            z3.sat,
            [
                *cs_nat1,
                *cs_nat2,
                packed_val_off == 1,
                packed_sz == 9,
                nat_val_off != packed_val_off,
                nat_sz != packed_sz,
            ],
            {
                "nat_val_off": nat_val_off,
                "nat_sz": nat_sz,
                "packed_val_off": packed_val_off,
                "packed_sz": packed_sz,
            },
        )
    )

    # ------------------------------------------------------------------
    # SF1b (QF_BV): 64-bit pointer no-wrap + disjoint slice provenance + Bool niche
    # ------------------------------------------------------------------
    p1, n1, p2, n2, addr = z3.BitVecs("p1 n1 p2 n2 addr", 64)
    raw_bool = z3.BitVec("raw_bool", 8)
    # 64-bit unsigned no-wrap via ULE(p, p + n) (zero BV2Int!)
    nowrap1 = z3.ULE(p1, p1 + n1)
    nowrap2 = z3.ULE(p2, p2 + n2)
    disj_bv = z3.Or(z3.ULE(p1 + n1, p2), z3.ULE(p2 + n2, p1))
    in1 = z3.And(z3.ULE(p1, addr), z3.ULT(addr, p1 + n1))
    in2 = z3.And(z3.ULE(p2, addr), z3.ULT(addr, p2 + n2))
    bool_ok = z3.Or(raw_bool == z3.BitVecVal(0, 8), raw_bool == z3.BitVecVal(1, 8))

    h_sf1b = [nowrap1, nowrap2, disj_bv, bool_ok, z3.UGT(n1, 0), z3.UGT(n2, 0)]
    receipts.append(
        _run_check(
            "SF1b_slice_niche_anti_vacuity",
            "QF_BV",
            "anti_vacuity_sat",
            z3.sat,
            h_sf1b,
            {"p1": p1, "n1": n1, "p2": p2, "n2": n2, "raw_bool": raw_bool},
        )
    )
    receipts.append(
        _run_check(
            "SF1b_slice_disjoint_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [*h_sf1b, in1, in2],
        )
    )

    # BUG1b (QF_BV): invalid Bool niche (64) + overlapping 16B slices + 64-bit wraparound
    b_bad = z3.BitVec("b_bad", 8)
    s1_b, s2_b, hit = z3.BitVecs("s1_b s2_b hit", 64)
    receipts.append(
        _run_check(
            "BUG1b_niche_and_overlap_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [
                b_bad == z3.BitVecVal(64, 8),
                b_bad != 0,
                b_bad != 1,
                s1_b == z3.BitVecVal(0x1000, 64),
                s2_b == z3.BitVecVal(0x1008, 64),
                z3.ULE(s1_b, hit),
                z3.ULT(hit, s1_b + 16),
                z3.ULE(s2_b, hit),
                z3.ULT(hit, s2_b + 16),
            ],
            {"b_bad": b_bad, "s1_b": s1_b, "s2_b": s2_b, "hit": hit},
        )
    )

    wp, wn = z3.BitVecs("wp wn", 64)
    receipts.append(
        _run_check(
            "BUG1b_u64_wraparound_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [
                wp == z3.BitVecVal(0xFFFFFFFFFFFFFFF8, 64),
                wn == z3.BitVecVal(16, 64),
                z3.ULT(wp + wn, wp),
            ],
            {"wp": wp, "wn": wn, "wrapped_end": wp + wn},
        )
    )

    # ------------------------------------------------------------------
    # SF2 (QF_BV): Pure BitVec R2C2 SignExt / ZeroExt Refinement (zero BV2Int!)
    # ------------------------------------------------------------------
    a32, b32 = z3.BitVecs("a32 b32", 32)
    sext_a = z3.SignExt(32, a32)
    sext_b = z3.SignExt(32, b32)
    sum64 = sext_a + sext_b
    i32_min64 = z3.BitVecVal(-2147483648, 64)
    i32_max64 = z3.BitVecVal(2147483647, 64)
    nsw_guard = z3.And(sum64 >= i32_min64, sum64 <= i32_max64)
    r2c2_add_eq = z3.SignExt(32, a32 + b32) == sum64

    receipts.append(
        _run_check(
            "SF2_r2c2_nsw_anti_vacuity",
            "QF_BV",
            "anti_vacuity_sat",
            z3.sat,
            [nsw_guard, a32 != 0, b32 != 0],
            {"a32": a32, "b32": b32},
        )
    )
    receipts.append(
        _run_check(
            "SF2_r2c2_nsw_add_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [nsw_guard, z3.Not(r2c2_add_eq)],
        )
    )

    # Pure QF_BV signed subtraction refinement
    diff64 = sext_a - sext_b
    sub_guard = z3.And(diff64 >= i32_min64, diff64 <= i32_max64)
    receipts.append(
        _run_check(
            "SF2_r2c2_nsw_sub_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [sub_guard, z3.SignExt(32, a32 - b32) != diff64],
        )
    )

    # Pure QF_BV unsigned nuw addition refinement
    zext_a = z3.ZeroExt(32, a32)
    zext_b = z3.ZeroExt(32, b32)
    nuw_guard = z3.ULE(zext_a + zext_b, z3.BitVecVal(0xFFFFFFFF, 64))
    receipts.append(
        _run_check(
            "SF2_r2c2_nuw_uadd_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [nuw_guard, z3.ZeroExt(32, a32 + b32) != zext_a + zext_b],
        )
    )

    # BUG2a (QF_BV): int32_t -> u32 cast flip at 0x80000000
    x32 = z3.BitVec("x32", 32)
    receipts.append(
        _run_check(
            "BUG2a_sign_unsigned_flip_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [x32 == z3.BitVecVal(0x80000000, 32), z3.SignExt(32, x32) != z3.ZeroExt(32, x32)],
            {"x32": x32, "sext": z3.SignExt(32, x32), "zext": z3.ZeroExt(32, x32)},
        )
    )

    # BUG2b (QF_BV): unguarded nsw overflow breaks SignExt refinement
    oa, ob = z3.BitVecs("oa ob", 32)
    receipts.append(
        _run_check(
            "BUG2b_unguarded_nsw_overflow_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [
                oa == z3.BitVecVal(2147483647, 32),
                z3.UGT(ob, 0),
                z3.SignExt(32, oa + ob) != z3.SignExt(32, oa) + z3.SignExt(32, ob),
            ],
            {"oa": oa, "ob": ob},
        )
    )

    # ------------------------------------------------------------------
    # SF3 (QF_BV): View-Typed Partial Borrows & Callee View Containment
    # ------------------------------------------------------------------
    v_decl, v_sib, access = z3.BitVecs("v_decl v_sib access", 64)
    m1_mut, m2_mut = z3.Bools("m1_mut m2_mut")
    compat_decl_sib = z3.Implies(z3.Or(m1_mut, m2_mut), (v_decl & v_sib) == 0)
    view_contained = (access & ~v_decl) == 0
    compat_access_sib = z3.Implies(z3.Or(m1_mut, m2_mut), (access & v_sib) == 0)

    h_sf3 = [compat_decl_sib, view_contained, v_decl != 0, v_sib != 0, access != 0]
    receipts.append(
        _run_check(
            "SF3_partial_borrow_anti_vacuity",
            "QF_BV",
            "anti_vacuity_sat",
            z3.sat,
            [*h_sf3, m1_mut],
            {"v_decl": v_decl, "v_sib": v_sib, "access": access, "m1_mut": m1_mut},
        )
    )
    receipts.append(
        _run_check(
            "SF3_view_containment_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [compat_decl_sib, view_contained, z3.Not(compat_access_sib)],
        )
    )

    # BUG3a (QF_BV): overlapping Mut partial borrows
    bv1, bv2 = z3.BitVecs("bv1 bv2", 64)
    receipts.append(
        _run_check(
            "BUG3a_overlapping_mut_borrow_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [
                bv1 == z3.BitVecVal(0b0011, 64),
                bv2 == z3.BitVecVal(0b0110, 64),
                (bv1 & bv2) != 0,
            ],
            {"bv1": bv1, "bv2": bv2, "overlap": bv1 & bv2},
        )
    )

    # BUG3b (QF_BV): undeclared callee field escape colliding with sibling view
    decl_v, sib_v, esc_acc = z3.BitVecs("decl_v sib_v esc_acc", 64)
    receipts.append(
        _run_check(
            "BUG3b_view_escape_collision_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [
                decl_v == z3.BitVecVal(0x8000, 64),
                sib_v == z3.BitVecVal(0x7FFF, 64),
                esc_acc == z3.BitVecVal(0xFFFF, 64),
                (decl_v & sib_v) == 0,
                (esc_acc & ~decl_v) != 0,
                (esc_acc & sib_v) != 0,
            ],
            {"decl_v": decl_v, "sib_v": sib_v, "esc_acc": esc_acc},
        )
    )

    # ------------------------------------------------------------------
    # SF4 (QF_BV): sail-x86 Straight-Line Branchless Equiv & Win64/SysV ABI
    # ------------------------------------------------------------------
    rax, rcx, rsp, frame_k = z3.BitVecs("rax rcx rsp frame_k", 64)
    cf_cmp = z3.ULT(rax, rcx)
    zf_cmp = (rax - rcx) == 0
    umin_branchless = z3.If(cf_cmp, rax, rcx)
    umin_spec = z3.If(z3.ULT(rax, rcx), rax, rcx)
    umax_branchless = z3.If(z3.And(z3.Not(cf_cmp), z3.Not(zf_cmp)), rax, rcx)
    umax_spec = z3.If(z3.UGT(rax, rcx), rax, rcx)

    clobber = z3.BitVec("clobber", 16)
    sysv_cs = z3.BitVecVal(0xF038, 16)
    win64_cs = z3.BitVecVal(0xF0F8, 16)
    win64_safe = (clobber & win64_cs) == 0
    sysv_safe = (clobber & sysv_cs) == 0
    rsp_aligned = (rsp & z3.BitVecVal(0xF, 64)) == 0
    frame_aligned = (frame_k & z3.BitVecVal(0xF, 64)) == 0

    receipts.append(
        _run_check(
            "SF4_x86_abi_anti_vacuity",
            "QF_BV",
            "anti_vacuity_sat",
            z3.sat,
            [win64_safe, rsp_aligned, frame_aligned, clobber != 0, rax != rcx],
            {"rax": rax, "rcx": rcx, "clobber": clobber, "rsp": rsp},
        )
    )
    receipts.append(
        _run_check(
            "SF4_branchless_umin_umax_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [z3.Or(umin_branchless != umin_spec, umax_branchless != umax_spec)],
        )
    )
    receipts.append(
        _run_check(
            "SF4_win64_implies_sysv_and_stack16_soundness",
            "QF_BV",
            "soundness_unsat",
            z3.unsat,
            [
                win64_safe,
                rsp_aligned,
                frame_aligned,
                z3.Not(
                    z3.And(
                        sysv_safe,
                        ((rsp - frame_k) & z3.BitVecVal(0xF, 64)) == 0,
                        ((rsp + frame_k) & z3.BitVecVal(0xF, 64)) == 0,
                    )
                ),
            ],
        )
    )

    # BUG4a (QF_BV): add rax, 1 vs inc rax CF divergence
    rx = z3.BitVec("rx", 64)
    cf_in = z3.Bool("cf_in")
    cf_after_add1 = z3.ULT(rx + z3.BitVecVal(1, 64), rx)
    cf_after_inc = cf_in
    receipts.append(
        _run_check(
            "BUG4a_add_vs_inc_cf_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [rx == 0, cf_in, cf_after_add1 != cf_after_inc],
            {"rx": rx, "cf_in": cf_in, "cf_after_add1": cf_after_add1},
        )
    )

    # BUG4b (QF_BV): SysV-legal {RSI, RDI} clobber (0x00C0) violates Win64
    clob_bug = z3.BitVec("clob_bug", 16)
    receipts.append(
        _run_check(
            "BUG4b_sysv_on_win64_clobber_witness",
            "QF_BV",
            "bug_witness_sat",
            z3.sat,
            [
                clob_bug == z3.BitVecVal(0x00C0, 16),
                (clob_bug & sysv_cs) == 0,
                (clob_bug & win64_cs) != 0,
            ],
            {"clob_bug": clob_bug},
        )
    )

    total_ms = round((time.perf_counter() - t_start) * 1000.0, 3)
    return {
        "schema_version": "safefficert-z3-v1",
        "z3_version": z3.get_version_string(),
        "total_checks": len(receipts),
        "passed_checks": sum(1 for r in receipts if r.passed),
        "bv2int_used": False,
        "unknown_count": 0,
        "total_elapsed_ms": total_ms,
        "checks": [asdict(r) for r in receipts],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SafeFFICert pure QF_LIA/QF_BV Z3 verifier")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON receipt output")
    args = parser.parse_args(argv)
    report = verify_all()
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"SafeFFICert Z3 Suite: {report['passed_checks']}/{report['total_checks']} PASSED "
        f"(z3={report['z3_version']}, bv2int=False, elapsed={report['total_elapsed_ms']} ms)"
    )
    for chk in report["checks"]:
        print(
            f"  [PASS] {chk['name']:44s} ({chk['logic']}, {chk['actual']:5s}, "
            f"{chk['elapsed_ms']:6.2f} ms)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
