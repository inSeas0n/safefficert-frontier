"""Unit and invariant tests for SafeFFICert SF1-SF4 engines and Lean emitter."""

from __future__ import annotations

import pytest

from safefficert import (
    ABIType,
    BorrowMode,
    FFISignature,
    FieldSpec,
    LayoutMismatchError,
    NicheViolationError,
    PartialBorrow,
    PartialBorrowError,
    PartialBorrowQuery,
    R2C2Obligation,
    R2C2RefinementError,
    SliceAliasingError,
    SliceInterval64,
    TargetABI,
    X86ABIViolationError,
    X86Block,
    X86Instr,
    X86Opcode,
    X86RegState,
    align_up,
    borrows_compatible,
    check_borrow_graph,
    emit_layout_certificate_lean,
    emit_partial_borrow_certificate_lean,
    emit_slice_certificate_lean,
    emit_x86_abi_certificate_lean,
    eval_r2c2_add_concrete,
    eval_x86_block,
    layout_struct,
    lifetime_outlives,
    verify_niche_value,
    verify_r2c2_chain,
    verify_r2c2_obligation,
    verify_signature_parity,
    verify_slice_pair,
    verify_struct_parity,
    verify_x86_equivalence_and_abi,
    view_subset,
)


def test_sf1_align_and_layout_natural_vs_packed() -> None:
    assert align_up(0, 8) == 0
    assert align_up(1, 8) == 8
    assert align_up(8, 8) == 8
    assert align_up(9, 8) == 16

    fields = (FieldSpec("tag", ABIType.scalar("u8")), FieldSpec("val", ABIType.scalar("u64")))
    nat = layout_struct(fields, packed=False)
    pkd = layout_struct(fields, packed=True)
    assert (nat.size, nat.align, [f.offset for f in nat.fields]) == (16, 8, [0, 8])
    assert (pkd.size, pkd.align, [f.offset for f in pkd.fields]) == (9, 1, [0, 1])

    rep = verify_struct_parity(fields, fields, c_packed=False, target_packed=False)
    assert rep.ok
    with pytest.raises(LayoutMismatchError):
        verify_struct_parity(fields, fields, c_packed=True, target_packed=False)


def test_sf1_niche_slices_and_signatures() -> None:
    assert verify_niche_value(ABIType.scalar("bool"), 0)
    assert verify_niche_value(ABIType.scalar("bool"), 1)
    with pytest.raises(NicheViolationError):
        verify_niche_value(ABIType.scalar("bool"), 64)

    ok, msg = verify_slice_pair(SliceInterval64(0x1000, 16), SliceInterval64(0x1010, 16))
    assert ok and msg is None
    with pytest.raises(SliceAliasingError):
        verify_slice_pair(SliceInterval64(0x1000, 16), SliceInterval64(0x1008, 16))
    with pytest.raises(SliceAliasingError):
        verify_slice_pair(SliceInterval64(0xFFFFFFFFFFFFFFF8, 16), SliceInterval64(0x1000, 16))

    s_c = FFISignature("foo", (ABIType.scalar("i32"), ABIType.scalar("ptr")), ABIType.scalar("i32"))
    s_bad = FFISignature(
        "foo", (ABIType.scalar("u32"), ABIType.scalar("ptr")), ABIType.scalar("i32")
    )
    assert verify_signature_parity(s_c, s_c)[0]
    with pytest.raises(LayoutMismatchError):
        verify_signature_parity(s_c, s_bad)


def test_sf2_r2c2_all_ops_and_chain() -> None:
    concrete = eval_r2c2_add_concrete(0x7FFFFFFF, 1)
    assert concrete["nsw_guard"] is False
    assert concrete["add_refines"] is False

    guarded_ops = [
        R2C2Obligation(f"g_{op}", op, guarded=True)
        for op in ("add_nsw", "sub_nsw", "uadd_nuw", "sext_vs_zext", "shl", "sdiv")
    ]
    all_ok, receipts = verify_r2c2_chain(guarded_ops)
    assert all_ok and len(receipts) == 6
    assert all(r.anti_vacuity_sat and r.refines for r in receipts)

    for op in ("add_nsw", "sext_vs_zext", "shl", "sdiv"):
        with pytest.raises(R2C2RefinementError):
            verify_r2c2_obligation(R2C2Obligation(f"u_{op}", op, guarded=False))


def test_sf3_partial_borrows_graph_and_lifetimes() -> None:
    b1 = PartialBorrow(BorrowMode.MUT, 0x0F, "left")
    b2 = PartialBorrow(BorrowMode.MUT, 0xF0, "right")
    b3 = PartialBorrow(BorrowMode.SHARED, 0xF0, "right_ro")
    assert borrows_compatible(b1, b2)
    assert view_subset(0x05, 0x0F)
    assert not view_subset(0x15, 0x0F)

    ok, errs = check_borrow_graph([b1, b2], callee_accesses=[(0, 0x05), (1, 0xA0)])
    assert ok and errs == ()

    with pytest.raises(PartialBorrowError):
        check_borrow_graph([b1, b2, b3])  # b2 (&mut 0xF0) vs b3 (& 0xF0)

    assert lifetime_outlives((0, 100), (10, 50))
    assert lifetime_outlives((10, 50), (20, 40))
    assert lifetime_outlives((0, 100), (20, 40))
    assert not lifetime_outlives((10, 50), (0, 60))


def test_sf4_x86_eval_branchless_and_abi() -> None:
    umin = (
        X86Instr(X86Opcode.MOV, 2, 1),
        X86Instr(X86Opcode.CMP, 0, 1),
        X86Instr(X86Opcode.CMOVB, 2, 0),
    )
    st = eval_x86_block(X86RegState.default_aligned(rax=17, rcx=42), umin)
    assert st.regs[2] == 17 and st.cf is True

    rec = verify_x86_equivalence_and_abi(X86Block("umin", umin, TargetABI.WIN64))
    assert rec.abi_safe and rec.stack_aligned_16 and rec.equivalent

    with pytest.raises(X86ABIViolationError):
        verify_x86_equivalence_and_abi(
            X86Block("inc", (X86Instr(X86Opcode.INC, 0),), TargetABI.WIN64, live_out_regs=(0,)),
            X86Block(
                "add1",
                (X86Instr(X86Opcode.ADD_IMM, 0, 0, 1),),
                TargetABI.WIN64,
                live_out_regs=(0,),
            ),
        )


def test_lean_certificate_emitters() -> None:
    lay = emit_layout_certificate_lean(
        "demo", (FieldSpec("a", ABIType.scalar("u8")), FieldSpec("b", ABIType.scalar("u64"))), 16, 8
    )
    assert "import SafeFFICert" in lay and "theorem cert_layout_demo" in lay

    slc = emit_slice_certificate_lean(
        "adj", SliceInterval64(0x1000, 16), SliceInterval64(0x1010, 16)
    )
    assert "theorem cert_slice_adj" in slc

    brw = emit_partial_borrow_certificate_lean(
        PartialBorrowQuery(
            "disj", PartialBorrow(BorrowMode.MUT, 0x0F), PartialBorrow(BorrowMode.MUT, 0xF0), 0x05
        )
    )
    assert "theorem cert_borrow_disj" in brw

    abi = emit_x86_abi_certificate_lean(
        "umin", (X86Instr(X86Opcode.MOV, 2, 1), X86Instr(X86Opcode.CMP, 0, 1)), TargetABI.WIN64
    )
    assert "theorem cert_abi_umin" in abi and "TargetABI.win64" in abi
