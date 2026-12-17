"""Pure-Init Lean 4.37.0 proof-carrying certificate emitter for SafeFFICert obligations."""

from __future__ import annotations

import re
from collections.abc import Sequence

from .ir import (
    ABIType,
    BorrowMode,
    FieldSpec,
    PartialBorrowQuery,
    PrimitiveKind,
    SliceInterval64,
    TargetABI,
    X86Instr,
    X86Opcode,
)

_LEAN_TYPE_MAP: dict[PrimitiveKind, str] = {
    PrimitiveKind.U8: "ABIType.u8",
    PrimitiveKind.I8: "ABIType.i8",
    PrimitiveKind.U16: "ABIType.u16",
    PrimitiveKind.I16: "ABIType.i16",
    PrimitiveKind.U32: "ABIType.u32",
    PrimitiveKind.I32: "ABIType.i32",
    PrimitiveKind.U64: "ABIType.u64",
    PrimitiveKind.I64: "ABIType.i64",
    PrimitiveKind.F32: "ABIType.f32",
    PrimitiveKind.F64: "ABIType.f64",
    PrimitiveKind.BOOL: "ABIType.bool",
    PrimitiveKind.PTR: "ABIType.ptr",
    PrimitiveKind.VOID: "ABIType.u8",
}

_LEAN_OPCODE_MAP: dict[X86Opcode, str] = {
    X86Opcode.MOV: "mov",
    X86Opcode.MOV_IMM: "movImm",
    X86Opcode.ADD: "add",
    X86Opcode.ADD_IMM: "addImm",
    X86Opcode.INC: "inc",
    X86Opcode.SUB: "sub",
    X86Opcode.SUB_IMM: "subImm",
    X86Opcode.CMP: "cmp",
    X86Opcode.CMOVB: "cmovb",
    X86Opcode.CMOVA: "cmova",
    X86Opcode.CMOVL: "cmovl",
    X86Opcode.CMOVG: "cmovg",
    X86Opcode.XOR: "xor",
    X86Opcode.AND: "and",
    X86Opcode.OR: "or",
}


def _sanitize_ident(name: str) -> str:
    clean = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not clean or clean[0].isdigit():
        clean = f"cert_{clean}"
    return clean


def _render_abi_type(ty: ABIType) -> str:
    base = _LEAN_TYPE_MAP[ty.kind]
    if ty.array_len is not None:
        return f"(ABIType.array {base} {ty.array_len})"
    return base


def emit_layout_certificate_lean(
    name: str,
    fields: Sequence[FieldSpec],
    expected_size: int,
    expected_align: int,
    *,
    packed: bool = False,
) -> str:
    """Emit a standalone Pure-Init Lean 4.37.0 theorem certifying exact struct layout."""
    ident = _sanitize_ident(name)
    fn_name = "layoutStructPacked" if packed else "layoutStruct"
    rendered_fields = ", ".join(
        f'{{ name := "{f.name}", ty := {_render_abi_type(f.ty)} }}' for f in fields
    )
    return "\n".join(
        [
            "import SafeFFICert",
            "open SafeFFICert",
            "",
            f"def certFields_{ident} : List FieldSpec := [{rendered_fields}]",
            "",
            f"theorem cert_layout_{ident} :",
            f"    ({fn_name} certFields_{ident}).size = {expected_size} ∧",
            f"    ({fn_name} certFields_{ident}).align = {expected_align} := by",
            "  decide",
            "",
        ]
    )


def emit_slice_certificate_lean(name: str, s1: SliceInterval64, s2: SliceInterval64) -> str:
    """Emit a Pure-Init Lean 4.37.0 theorem certifying 64-bit no-wrap & disjointness."""
    ident = _sanitize_ident(name)
    return "\n".join(
        [
            "import SafeFFICert",
            "open SafeFFICert",
            "",
            f"theorem cert_slice_{ident} :",
            f"    SliceInterval64.noWrap {{ base := {s1.base}, len := {s1.length} }} ∧",
            f"    SliceInterval64.noWrap {{ base := {s2.base}, len := {s2.length} }} ∧",
            f"    SliceInterval64.disjoint {{ base := {s1.base}, len := {s1.length} }}"
            f" {{ base := {s2.base}, len := {s2.length} }} := by",
            "  dsimp [SliceInterval64.noWrap, SliceInterval64.disjoint, u64Limit]",
            "  decide",
            "",
        ]
    )


def emit_partial_borrow_certificate_lean(query: PartialBorrowQuery) -> str:
    """Emit a Pure-Init Lean 4.37.0 theorem certifying partial-borrow & view safety."""
    ident = _sanitize_ident(query.name)
    m1 = "BorrowMode.mut" if query.b1.mode is BorrowMode.MUT else "BorrowMode.shared"
    m2 = "BorrowMode.mut" if query.b2.mode is BorrowMode.MUT else "BorrowMode.shared"
    return "\n".join(
        [
            "import SafeFFICert",
            "open SafeFFICert",
            "",
            f"theorem cert_borrow_{ident} :",
            f"    borrowsCompatibleBool {{ mode := {m1}, view := {query.b1.view_mask}#64 }}",
            f"      {{ mode := {m2}, view := {query.b2.view_mask}#64 }} = true ∧",
            f"    viewSubsetBool {query.callee_access_mask}#64 {query.b1.view_mask}#64 = true"
            " := by",
            "  decide",
            "",
        ]
    )


def emit_x86_abi_certificate_lean(
    name: str,
    instrs: Sequence[X86Instr],
    abi: TargetABI,
) -> str:
    """Emit a Pure-Init Lean 4.37.0 theorem certifying x86-64 callee-saved ABI preservation."""
    ident = _sanitize_ident(name)
    abi_ctor = "TargetABI.win64" if abi is TargetABI.WIN64 else "TargetABI.sysv"
    rendered: list[str] = []
    for ins in instrs:
        ctor = _LEAN_OPCODE_MAP[ins.opcode]
        if ins.opcode in (X86Opcode.MOV_IMM, X86Opcode.ADD_IMM, X86Opcode.SUB_IMM):
            rendered.append(f"X86Instr.{ctor} ⟨{ins.dst}, by decide⟩ {ins.imm}#64")
        elif ins.opcode is X86Opcode.INC:
            rendered.append(f"X86Instr.inc ⟨{ins.dst}, by decide⟩")
        else:
            rendered.append(f"X86Instr.{ctor} ⟨{ins.dst}, by decide⟩ ⟨{ins.src}, by decide⟩")
    body = ", ".join(rendered)
    return "\n".join(
        [
            "import SafeFFICert",
            "open SafeFFICert",
            "",
            f"def certBlock_{ident} : List X86Instr := [{body}]",
            "",
            f"theorem cert_abi_{ident} :",
            f"    abiClobberSafeBool {abi_ctor} (blockClobberMask certBlock_{ident}) = true := by",
            "  decide",
            "",
        ]
    )
