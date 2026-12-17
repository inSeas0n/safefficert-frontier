"""SF4: sail-x86 Straight-Line Semantics, Symbolic QF_BV Equivalence & Win64/SysV ABI Certifier."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

import z3

from .ir import (
    REG_NAMES,
    U64_MASK,
    TargetABI,
    X86ABIViolationError,
    X86Block,
    X86Instr,
    X86Opcode,
    X86RegState,
)


def _msb64(x: int) -> bool:
    return bool((x >> 63) & 1)


def instr_write_mask(ins: X86Instr) -> int:
    if ins.opcode is X86Opcode.CMP:
        return 0
    return 1 << ins.dst


def block_clobber_mask(instrs: Sequence[X86Instr]) -> int:
    mask = 0
    for ins in instrs:
        mask |= instr_write_mask(ins)
    return mask & 0xFFFF


def abi_clobber_safe(abi: TargetABI, clobber_mask: int) -> bool:
    return ((clobber_mask & 0xFFFF) & abi.callee_saved_mask) == 0


def stack_aligned_16(rsp: int) -> bool:
    return ((rsp & U64_MASK) & 0xF) == 0


def eval_x86_instr(st: X86RegState, ins: X86Instr) -> X86RegState:
    """Bit-exact straight-line x86-64 step matching Lean `evalX86Instr` & C++ `sfc_eval_x86`."""
    regs = list(st.regs)
    cf, zf, sf, of = st.cf, st.zf, st.sf, st.of
    op = ins.opcode

    if op is X86Opcode.MOV:
        regs[ins.dst] = regs[ins.src]
    elif op is X86Opcode.MOV_IMM:
        regs[ins.dst] = ins.imm & U64_MASK
    elif op is X86Opcode.ADD:
        a = regs[ins.dst]
        b = regs[ins.src]
        r = (a + b) & U64_MASK
        regs[ins.dst] = r
        cf = r < a
        zf = r == 0
        sf = _msb64(r)
        of = (_msb64(a) == _msb64(b)) and (_msb64(r) != _msb64(a))
    elif op is X86Opcode.ADD_IMM:
        a = regs[ins.dst]
        b = ins.imm & U64_MASK
        r = (a + b) & U64_MASK
        regs[ins.dst] = r
        cf = r < a
        zf = r == 0
        sf = _msb64(r)
        of = (_msb64(a) == _msb64(b)) and (_msb64(r) != _msb64(a))
    elif op is X86Opcode.INC:
        a = regs[ins.dst]
        r = (a + 1) & U64_MASK
        regs[ins.dst] = r
        # x86-64 INC explicitly preserves CF!
        zf = r == 0
        sf = _msb64(r)
        of = (not _msb64(a)) and _msb64(r)
    elif op is X86Opcode.SUB:
        a = regs[ins.dst]
        b = regs[ins.src]
        r = (a - b) & U64_MASK
        regs[ins.dst] = r
        cf = a < b
        zf = r == 0
        sf = _msb64(r)
        of = (_msb64(a) != _msb64(b)) and (_msb64(r) != _msb64(a))
    elif op is X86Opcode.SUB_IMM:
        a = regs[ins.dst]
        b = ins.imm & U64_MASK
        r = (a - b) & U64_MASK
        regs[ins.dst] = r
        cf = a < b
        zf = r == 0
        sf = _msb64(r)
        of = (_msb64(a) != _msb64(b)) and (_msb64(r) != _msb64(a))
    elif op is X86Opcode.CMP:
        a = regs[ins.dst]
        b = regs[ins.src]
        r = (a - b) & U64_MASK
        cf = a < b
        zf = r == 0
        sf = _msb64(r)
        of = (_msb64(a) != _msb64(b)) and (_msb64(r) != _msb64(a))
    elif op is X86Opcode.CMOVB:
        if cf:
            regs[ins.dst] = regs[ins.src]
    elif op is X86Opcode.CMOVA:
        if (not cf) and (not zf):
            regs[ins.dst] = regs[ins.src]
    elif op is X86Opcode.CMOVL:
        if sf != of:
            regs[ins.dst] = regs[ins.src]
    elif op is X86Opcode.CMOVG:
        if (not zf) and (sf == of):
            regs[ins.dst] = regs[ins.src]
    elif op is X86Opcode.XOR:
        r = (regs[ins.dst] ^ regs[ins.src]) & U64_MASK
        regs[ins.dst] = r
        cf = False
        zf = r == 0
        sf = _msb64(r)
        of = False
    elif op is X86Opcode.AND:
        r = (regs[ins.dst] & regs[ins.src]) & U64_MASK
        regs[ins.dst] = r
        cf = False
        zf = r == 0
        sf = _msb64(r)
        of = False
    elif op is X86Opcode.OR:
        r = (regs[ins.dst] | regs[ins.src]) & U64_MASK
        regs[ins.dst] = r
        cf = False
        zf = r == 0
        sf = _msb64(r)
        of = False
    else:
        raise X86ABIViolationError(f"Unsupported opcode: {op}")

    return X86RegState(regs=tuple(regs), cf=cf, zf=zf, sf=sf, of=of)


def eval_x86_block(st: X86RegState, instrs: Sequence[X86Instr]) -> X86RegState:
    cur = st
    for ins in instrs:
        cur = eval_x86_instr(cur, ins)
    return cur


def _bv_msb(x: Any) -> Any:
    return z3.Extract(63, 63, x) == z3.BitVecVal(1, 1)


def _sym_eval_block(
    instrs: Sequence[X86Instr],
    init_regs: list[Any],
    init_flags: dict[str, Any],
) -> tuple[list[Any], dict[str, Any]]:
    regs = list(init_regs)
    cf = init_flags["cf"]
    zf = init_flags["zf"]
    sf = init_flags["sf"]
    of = init_flags["of"]
    zero64 = z3.BitVecVal(0, 64)
    one64 = z3.BitVecVal(1, 64)

    for ins in instrs:
        op = ins.opcode
        if op is X86Opcode.MOV:
            regs[ins.dst] = regs[ins.src]
        elif op is X86Opcode.MOV_IMM:
            regs[ins.dst] = z3.BitVecVal(ins.imm & U64_MASK, 64)
        elif op is X86Opcode.ADD:
            a, b = regs[ins.dst], regs[ins.src]
            r = a + b
            regs[ins.dst] = r
            cf = z3.ULT(r, a)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.And(_bv_msb(a) == _bv_msb(b), _bv_msb(r) != _bv_msb(a))
        elif op is X86Opcode.ADD_IMM:
            a, b = regs[ins.dst], z3.BitVecVal(ins.imm & U64_MASK, 64)
            r = a + b
            regs[ins.dst] = r
            cf = z3.ULT(r, a)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.And(_bv_msb(a) == _bv_msb(b), _bv_msb(r) != _bv_msb(a))
        elif op is X86Opcode.INC:
            a = regs[ins.dst]
            r = a + one64
            regs[ins.dst] = r
            # CF preserved!
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.And(z3.Not(_bv_msb(a)), _bv_msb(r))
        elif op is X86Opcode.SUB:
            a, b = regs[ins.dst], regs[ins.src]
            r = a - b
            regs[ins.dst] = r
            cf = z3.ULT(a, b)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.And(_bv_msb(a) != _bv_msb(b), _bv_msb(r) != _bv_msb(a))
        elif op is X86Opcode.SUB_IMM:
            a, b = regs[ins.dst], z3.BitVecVal(ins.imm & U64_MASK, 64)
            r = a - b
            regs[ins.dst] = r
            cf = z3.ULT(a, b)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.And(_bv_msb(a) != _bv_msb(b), _bv_msb(r) != _bv_msb(a))
        elif op is X86Opcode.CMP:
            a, b = regs[ins.dst], regs[ins.src]
            r = a - b
            cf = z3.ULT(a, b)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.And(_bv_msb(a) != _bv_msb(b), _bv_msb(r) != _bv_msb(a))
        elif op is X86Opcode.CMOVB:
            regs[ins.dst] = z3.If(cf, regs[ins.src], regs[ins.dst])
        elif op is X86Opcode.CMOVA:
            regs[ins.dst] = z3.If(z3.And(z3.Not(cf), z3.Not(zf)), regs[ins.src], regs[ins.dst])
        elif op is X86Opcode.CMOVL:
            regs[ins.dst] = z3.If(sf != of, regs[ins.src], regs[ins.dst])
        elif op is X86Opcode.CMOVG:
            regs[ins.dst] = z3.If(z3.And(z3.Not(zf), sf == of), regs[ins.src], regs[ins.dst])
        elif op is X86Opcode.XOR:
            r = regs[ins.dst] ^ regs[ins.src]
            regs[ins.dst] = r
            cf = z3.BoolVal(False)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.BoolVal(False)
        elif op is X86Opcode.AND:
            r = regs[ins.dst] & regs[ins.src]
            regs[ins.dst] = r
            cf = z3.BoolVal(False)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.BoolVal(False)
        elif op is X86Opcode.OR:
            r = regs[ins.dst] | regs[ins.src]
            regs[ins.dst] = r
            cf = z3.BoolVal(False)
            zf = r == zero64
            sf = _bv_msb(r)
            of = z3.BoolVal(False)
        else:
            raise X86ABIViolationError(f"Unsupported symbolic opcode: {op}")

    return regs, {"cf": cf, "zf": zf, "sf": sf, "of": of}


@dataclass(frozen=True)
class X86VerificationReceipt:
    name: str
    abi: str
    clobber_mask: int
    abi_safe: bool
    stack_aligned_16: bool
    equivalent: bool
    clobbered_callee_saved: tuple[str, ...]
    counterexample: dict[str, Any]


def verify_x86_equivalence_and_abi(
    block_orig: X86Block,
    block_opt: X86Block | None = None,
    *,
    rsp_entry: int = 0x00007FFFFFFFE000,
    timeout_ms: int = 10_000,
    fail_closed: bool = True,
) -> X86VerificationReceipt:
    """Verify Win64/SysV callee-saved ABI, 16 B stack alignment, and optional QF_BV equivalence."""
    target = block_opt if block_opt is not None else block_orig
    cmask = block_clobber_mask(target.instrs)
    cs_overlap = cmask & target.abi.callee_saved_mask
    abi_ok = cs_overlap == 0
    clobbered_names = tuple(REG_NAMES[i] for i in range(16) if (cs_overlap >> i) & 1)

    # Check 16-byte stack alignment on entry and after executing target block
    init_st = X86RegState.default_aligned(rsp=rsp_entry)
    end_st = eval_x86_block(init_st, target.instrs)
    rsp_ok = stack_aligned_16(rsp_entry) and stack_aligned_16(end_st.regs[4])

    equiv_ok = True
    cex: dict[str, Any] = {}
    if block_opt is not None:
        sym_regs = [z3.BitVec(f"r_{name}", 64) for name in REG_NAMES]
        sym_flags = {f: z3.Bool(f"in_{f}") for f in ("cf", "zf", "sf", "of")}
        r1, f1 = _sym_eval_block(block_orig.instrs, sym_regs, sym_flags)
        r2, f2 = _sym_eval_block(block_opt.instrs, sym_regs, sym_flags)

        diffs: list[Any] = []
        for idx in block_orig.live_out_regs:
            diffs.append(r1[idx] != r2[idx])
        for flg in block_orig.live_out_flags:
            diffs.append(f1[flg] != f2[flg])

        solver = z3.SolverFor("QF_BV")
        solver.set("timeout", timeout_ms)
        if diffs:
            solver.add(z3.Or(*diffs))
            res = solver.check()
            if res == z3.unknown:
                raise X86ABIViolationError(
                    f"FAIL-CLOSED: Z3 returned unknown checking {block_orig.name}"
                )
            if res == z3.sat:
                equiv_ok = False
                m = solver.model()
                for idx, name in enumerate(REG_NAMES):
                    v = m.evaluate(sym_regs[idx], model_completion=True)
                    if z3.is_bv_value(v):
                        cex[name] = v.as_long()
                for flg in ("cf", "zf", "sf", "of"):
                    v = m.evaluate(sym_flags[flg], model_completion=True)
                    cex[f"in_{flg}"] = z3.is_true(v)

    receipt = X86VerificationReceipt(
        name=target.name,
        abi=target.abi.value,
        clobber_mask=cmask,
        abi_safe=abi_ok,
        stack_aligned_16=rsp_ok,
        equivalent=equiv_ok,
        clobbered_callee_saved=clobbered_names,
        counterexample=cex,
    )
    if fail_closed and not (abi_ok and rsp_ok and equiv_ok):
        reasons: list[str] = []
        if not abi_ok:
            reasons.append(
                f"{target.abi.value} callee-saved clobber: {list(clobbered_names)} "
                f"(mask={hex(cmask)})"
            )
        if not rsp_ok:
            reasons.append(
                f"16-byte stack misalignment: entry={hex(rsp_entry)}, exit={hex(end_st.regs[4])}"
            )
        if not equiv_ok:
            reasons.append(f"block equivalence divergence (counterexample={cex})")
        raise X86ABIViolationError(
            f"sail-x86 ABI check failed for {target.name}: {'; '.join(reasons)}"
        )
    return receipt
