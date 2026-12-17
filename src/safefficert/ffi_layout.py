"""SF1: Natural/Packed C-ABI Struct Layout, Signature Parity, Niche & 64-Bit Slice Auditor."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

from .ir import (
    ABIType,
    FFIContract,
    FFISignature,
    FieldSpec,
    LayoutMismatchError,
    NicheViolationError,
    PlacedField,
    SliceAliasingError,
    SliceInterval64,
    StructLayout,
)


def align_up(offset: int, align: int) -> int:
    """Exact natural alignment rounding matching Lean `SafeFFICert.alignUp`."""
    if align <= 0:
        return offset
    return ((offset + align - 1) // align) * align


def layout_struct(fields: Sequence[FieldSpec], *, packed: bool = False) -> StructLayout:
    """Compute exact `#[repr(C)]` (or `#[repr(C, packed)]`) struct layout."""
    cur_off = 0
    max_align = 1
    placed: list[PlacedField] = []
    for f in fields:
        sz = f.ty.byte_size
        al = 1 if packed else f.ty.byte_align
        off = cur_off if packed else align_up(cur_off, al)
        placed.append(PlacedField(name=f.name, ty=f.ty, offset=off, size=sz, align=al))
        cur_off = off + sz
        if al > max_align:
            max_align = al
    final_align = 1 if packed else max_align
    final_size = cur_off if packed else align_up(cur_off, final_align)
    return StructLayout(fields=tuple(placed), size=final_size, align=final_align, packed=packed)


@dataclass(frozen=True)
class LayoutParityReport:
    ok: bool
    c_layout: StructLayout
    target_layout: StructLayout
    mismatches: tuple[str, ...]


def verify_struct_parity(
    c_fields: Sequence[FieldSpec],
    target_fields: Sequence[FieldSpec],
    *,
    c_packed: bool = False,
    target_packed: bool = False,
    fail_closed: bool = True,
) -> LayoutParityReport:
    """Check exact field-by-field offset, size, alignment, signedness, and sizeof/alignof parity."""
    c_lay = layout_struct(c_fields, packed=c_packed)
    t_lay = layout_struct(target_fields, packed=target_packed)
    mismatches: list[str] = []

    if len(c_lay.fields) != len(t_lay.fields):
        mismatches.append(
            f"Field count mismatch: C has {len(c_lay.fields)}, target has {len(t_lay.fields)}"
        )
    for idx, (cf, tf) in enumerate(zip(c_lay.fields, t_lay.fields, strict=False)):
        if cf.offset != tf.offset:
            mismatches.append(
                f"Field[{idx}] ({cf.name}/{tf.name}) offset mismatch: "
                f"C={cf.offset} vs target={tf.offset}"
            )
        if cf.size != tf.size:
            mismatches.append(
                f"Field[{idx}] ({cf.name}/{tf.name}) size mismatch: C={cf.size} vs target={tf.size}"
            )
        if cf.align != tf.align:
            mismatches.append(
                f"Field[{idx}] ({cf.name}/{tf.name}) align mismatch: "
                f"C={cf.align} vs target={tf.align}"
            )
        if cf.ty.is_signed != tf.ty.is_signed:
            mismatches.append(
                f"Field[{idx}] ({cf.name}/{tf.name}) signedness mismatch: "
                f"C={cf.ty.is_signed} vs target={tf.ty.is_signed}"
            )
    if c_lay.size != t_lay.size:
        mismatches.append(f"Total sizeof mismatch: C={c_lay.size} vs target={t_lay.size}")
    if c_lay.align != t_lay.align:
        mismatches.append(f"Total alignof mismatch: C={c_lay.align} vs target={t_lay.align}")

    report = LayoutParityReport(
        ok=len(mismatches) == 0,
        c_layout=c_lay,
        target_layout=t_lay,
        mismatches=tuple(mismatches),
    )
    if fail_closed and not report.ok:
        raise LayoutMismatchError("; ".join(report.mismatches))
    return report


def verify_signature_parity(
    c_sig: FFISignature,
    target_sig: FFISignature,
    *,
    fail_closed: bool = True,
) -> tuple[bool, tuple[str, ...]]:
    """Verify exact C <-> ctypes/Rust function signature arity, width, and signedness parity."""
    errs: list[str] = []
    if len(c_sig.argtypes) != len(target_sig.argtypes):
        errs.append(
            f"Function {c_sig.name} arity mismatch: "
            f"C={len(c_sig.argtypes)} vs target={len(target_sig.argtypes)}"
        )
    for i, (ca, ta) in enumerate(zip(c_sig.argtypes, target_sig.argtypes, strict=False)):
        if (
            ca.byte_size != ta.byte_size
            or ca.is_signed != ta.is_signed
            or (ca.kind.value == "ptr") != (ta.kind.value == "ptr")
        ):
            errs.append(
                f"Function {c_sig.name} arg[{i}] ABI mismatch: "
                f"C={ca.kind.value}({ca.byte_size}B,signed={ca.is_signed}) vs "
                f"target={ta.kind.value}({ta.byte_size}B,signed={ta.is_signed})"
            )
    cr, tr = c_sig.restype, target_sig.restype
    if (
        cr.byte_size != tr.byte_size
        or cr.is_signed != tr.is_signed
        or (cr.kind.value == "ptr") != (tr.kind.value == "ptr")
    ):
        errs.append(
            f"Function {c_sig.name} restype ABI mismatch: "
            f"C={cr.kind.value}({cr.byte_size}B,signed={cr.is_signed}) vs "
            f"target={tr.kind.value}({tr.byte_size}B,signed={tr.is_signed})"
        )
    ok = len(errs) == 0
    if fail_closed and not ok:
        raise LayoutMismatchError("; ".join(errs))
    return ok, tuple(errs)


def verify_niche_value(ty: ABIType, raw: int, *, fail_closed: bool = True) -> bool:
    """Verify a raw FFI integer/byte falls inside `ty`'s valid niche domain (e.g. bool in {0,1})."""
    ok = ty.niche_valid(raw)
    if fail_closed and not ok:
        raise NicheViolationError(
            f"Raw value {raw} violates niche domain for ABI type {ty.kind.value}"
        )
    return ok


def verify_slice_pair(
    s1: SliceInterval64,
    s2: SliceInterval64,
    *,
    fail_closed: bool = True,
) -> tuple[bool, str | None]:
    """Verify 64-bit unsigned no-wrap and disjointness of two concurrent FFI byte slices."""
    if not s1.no_wrap():
        msg = f"Slice 1 wraps 64-bit address space: base={hex(s1.base)}, len={s1.length}"
        if fail_closed:
            raise SliceAliasingError(msg)
        return False, msg
    if not s2.no_wrap():
        msg = f"Slice 2 wraps 64-bit address space: base={hex(s2.base)}, len={s2.length}"
        if fail_closed:
            raise SliceAliasingError(msg)
        return False, msg
    if not s1.disjoint(s2):
        hit = max(s1.base, s2.base)
        msg = (
            f"Overlapping mutable slices [{hex(s1.base)}, {hex(s1.base + s1.length)}) and "
            f"[{hex(s2.base)}, {hex(s2.base + s2.length)}) collide at {hex(hit)}"
        )
        if fail_closed:
            raise SliceAliasingError(msg)
        return False, msg
    return True, None


@dataclass(frozen=True)
class FFIContractReceipt:
    name: str
    passed: bool
    layout_report: LayoutParityReport
    signature_errors: tuple[str, ...]
    niche_checked: int
    slices_checked: int


def certify_ffi_contract(contract: FFIContract, *, fail_closed: bool = True) -> FFIContractReceipt:
    """Run complete SF1 contract certification: layout + signature + niches + 64-bit slices."""
    layout_rep = verify_struct_parity(
        contract.c_fields,
        contract.target_fields,
        c_packed=contract.c_packed,
        target_packed=contract.target_packed,
        fail_closed=fail_closed,
    )
    sig_errs: tuple[str, ...] = ()
    sig_ok = True
    if contract.c_signature is not None and contract.target_signature is not None:
        sig_ok, sig_errs = verify_signature_parity(
            contract.c_signature,
            contract.target_signature,
            fail_closed=fail_closed,
        )
    niches_ok = True
    for ty, raw in contract.niche_samples:
        if not verify_niche_value(ty, raw, fail_closed=fail_closed):
            niches_ok = False
    slices_ok = True
    for s1, s2 in contract.slice_pairs:
        ok, _ = verify_slice_pair(s1, s2, fail_closed=fail_closed)
        if not ok:
            slices_ok = False
    passed = layout_rep.ok and sig_ok and niches_ok and slices_ok
    return FFIContractReceipt(
        name=contract.name,
        passed=passed,
        layout_report=layout_rep,
        signature_errors=sig_errs,
        niche_checked=len(contract.niche_samples),
        slices_checked=len(contract.slice_pairs),
    )
