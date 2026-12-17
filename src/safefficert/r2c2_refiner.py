"""SF2: Pure-QF_BV R2C2 C-to-Rust LLVM-IR Abstract-Value Refinement Certifier.

Strict solver discipline:
- Pure QF_BV only (zero BV2Int mixed-theory calls).
- Mandatory SAT anti-vacuity inhabitation check on hypotheses H BEFORE UNSAT proof of H & ~P.
- Fail-closed on z3.unknown or timeout.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import z3

from .ir import INT32_MAX, INT32_MIN, U32_MASK, U64_MASK, R2C2Obligation, R2C2RefinementError

DEFAULT_TIMEOUT_MS = 10_000


def sext32_to_64(x: int) -> int:
    """Bit-exact 32->64 sign extension returning unsigned 64-bit representation."""
    x32 = x & U32_MASK
    if x32 & 0x80000000:
        return (x32 | 0xFFFFFFFF00000000) & U64_MASK
    return x32


def zext32_to_64(x: int) -> int:
    """Bit-exact 32->64 zero extension returning unsigned 64-bit representation."""
    return x & U32_MASK


def to_signed32(x: int) -> int:
    v = x & U32_MASK
    return v - (1 << 32) if v & 0x80000000 else v


def eval_r2c2_add_concrete(a: int, b: int) -> dict[str, int | bool]:
    """Concrete 32/64-bit evaluation matching Lean `GoldenAndChallenge.jsonR2C2Entry` 1:1."""
    a32 = a & U32_MASK
    b32 = b & U32_MASK
    sum32 = (a32 + b32) & U32_MASK
    sext_a = sext32_to_64(a32)
    zext_a = zext32_to_64(a32)
    sext_b = sext32_to_64(b32)
    sext_sum32 = sext32_to_64(sum32)
    sum_sext64 = (sext_a + sext_b) & U64_MASK
    s_sum = to_signed32(a32) + to_signed32(b32)
    nsw_guard = INT32_MIN <= s_sum <= INT32_MAX
    return {
        "a": a32,
        "b": b32,
        "sext_a": sext_a,
        "zext_a": zext_a,
        "sext_sum32": sext_sum32,
        "sum_sext64": sum_sext64,
        "nsw_guard": nsw_guard,
        "add_refines": sext_sum32 == sum_sext64,
        "sext_eq_zext": sext_a == zext_a,
    }


@dataclass(frozen=True)
class R2C2RefinementReceipt:
    name: str
    op: str
    guarded: bool
    anti_vacuity_sat: bool
    refines: bool
    counterexample: dict[str, int]


def _check_solver(solver: z3.Solver, label: str) -> z3.CheckSatResult:
    res = solver.check()
    if res == z3.unknown:
        raise R2C2RefinementError(f"FAIL-CLOSED: Z3 returned unknown on {label}")
    return res


def _extract_model_ints(model: z3.ModelRef, vars_map: dict[str, Any]) -> dict[str, int]:
    out: dict[str, int] = {}
    for k, expr in vars_map.items():
        val = model.evaluate(expr, model_completion=True)
        if z3.is_bv_value(val):
            out[k] = val.as_long()
    return out


def verify_r2c2_obligation(
    obligation: R2C2Obligation,
    *,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
    fail_closed: bool = True,
) -> R2C2RefinementReceipt:
    """Verify an R2C2 C-to-Rust LLVM-IR refinement obligation in pure QF_BV."""
    if timeout_ms <= 0:
        raise R2C2RefinementError(f"FAIL-CLOSED: non-positive timeout_ms={timeout_ms}")

    a = z3.BitVec("a", 32)
    b = z3.BitVec("b", 32)
    i32_min = z3.BitVecVal(INT32_MIN, 64)
    i32_max = z3.BitVecVal(INT32_MAX, 64)
    sext_a = z3.SignExt(32, a)
    sext_b = z3.SignExt(32, b)
    zext_a = z3.ZeroExt(32, a)
    zext_b = z3.ZeroExt(32, b)

    hypotheses: list[Any] = []
    vars_map: dict[str, Any] = {"a": a, "b": b}

    if obligation.op == "add_nsw":
        if obligation.guarded:
            hypotheses.append(sext_a + sext_b >= i32_min)
            hypotheses.append(sext_a + sext_b <= i32_max)
        goal = z3.SignExt(32, a + b) == sext_a + sext_b
    elif obligation.op == "sub_nsw":
        if obligation.guarded:
            hypotheses.append(sext_a - sext_b >= i32_min)
            hypotheses.append(sext_a - sext_b <= i32_max)
        goal = z3.SignExt(32, a - b) == sext_a - sext_b
    elif obligation.op == "uadd_nuw":
        if obligation.guarded:
            hypotheses.append(z3.ULE(zext_a + zext_b, z3.BitVecVal(0xFFFFFFFF, 64)))
        goal = z3.ZeroExt(32, a + b) == zext_a + zext_b
    elif obligation.op == "sext_vs_zext":
        vars_map = {"a": a}
        if obligation.guarded:
            hypotheses.append(z3.Extract(31, 31, a) == z3.BitVecVal(0, 1))
        goal = sext_a == zext_a
    elif obligation.op == "shl":
        if obligation.guarded:
            hypotheses.append(z3.ULT(b, z3.BitVecVal(32, 32)))
        goal = (a << b) == (a << (b & z3.BitVecVal(31, 32)))
    elif obligation.op == "sdiv":
        if obligation.guarded:
            hypotheses.append(b != z3.BitVecVal(0, 32))
            hypotheses.append(
                z3.Not(z3.And(a == z3.BitVecVal(0x80000000, 32), b == z3.BitVecVal(0xFFFFFFFF, 32)))
            )
        # No UB => divisor non-zero and 64-bit signed quotient fits in signed 32-bit range
        q64 = sext_a / sext_b
        goal = z3.And(b != z3.BitVecVal(0, 32), q64 >= i32_min, q64 <= i32_max)
    else:
        raise R2C2RefinementError(f"Unsupported R2C2 op: {obligation.op}")

    for extra in obligation.extra_assumptions:
        if extra == "contradiction":
            hypotheses.append(a == z3.BitVecVal(0, 32))
            hypotheses.append(a == z3.BitVecVal(1, 32))
        elif extra == "a_nonneg":
            hypotheses.append(z3.Extract(31, 31, a) == z3.BitVecVal(0, 1))
        elif extra == "b_nonneg":
            hypotheses.append(z3.Extract(31, 31, b) == z3.BitVecVal(0, 1))
        else:
            raise R2C2RefinementError(f"Unknown R2C2 assumption token: {extra}")

    # Mandatory SAT anti-vacuity gate on H
    s_av = z3.SolverFor("QF_BV")
    s_av.set("timeout", timeout_ms)
    for h in hypotheses:
        s_av.add(h)
    av_res = _check_solver(s_av, f"{obligation.name}:anti_vacuity")
    if av_res != z3.sat:
        receipt = R2C2RefinementReceipt(
            name=obligation.name,
            op=obligation.op,
            guarded=obligation.guarded,
            anti_vacuity_sat=False,
            refines=False,
            counterexample={},
        )
        if fail_closed:
            raise R2C2RefinementError(
                f"FAIL-CLOSED: Vacuous/contradictory hypotheses in R2C2 {obligation.name}"
            )
        return receipt

    # Soundness check: H & ~goal must be UNSAT
    s_pf = z3.SolverFor("QF_BV")
    s_pf.set("timeout", timeout_ms)
    for h in hypotheses:
        s_pf.add(h)
    s_pf.add(z3.Not(goal))
    pf_res = _check_solver(s_pf, f"{obligation.name}:refinement")
    if pf_res == z3.unsat:
        return R2C2RefinementReceipt(
            name=obligation.name,
            op=obligation.op,
            guarded=obligation.guarded,
            anti_vacuity_sat=True,
            refines=True,
            counterexample={},
        )
    cex = _extract_model_ints(s_pf.model(), vars_map)
    receipt = R2C2RefinementReceipt(
        name=obligation.name,
        op=obligation.op,
        guarded=obligation.guarded,
        anti_vacuity_sat=True,
        refines=False,
        counterexample=cex,
    )
    if fail_closed:
        raise R2C2RefinementError(
            f"R2C2 refinement FAILED for {obligation.name} (op={obligation.op}, "
            f"guarded={obligation.guarded}): counterexample={cex}"
        )
    return receipt


def verify_r2c2_chain(
    obligations: list[R2C2Obligation],
    *,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
    fail_closed: bool = True,
) -> tuple[bool, tuple[R2C2RefinementReceipt, ...]]:
    """Transitively certify an R2C2 abstract-value refinement chain."""
    receipts: list[R2C2RefinementReceipt] = []
    all_ok = True
    for ob in obligations:
        rec = verify_r2c2_obligation(ob, timeout_ms=timeout_ms, fail_closed=fail_closed)
        receipts.append(rec)
        if not rec.refines:
            all_ok = False
    return all_ok, tuple(receipts)
