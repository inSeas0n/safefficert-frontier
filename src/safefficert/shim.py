"""Drop-in Law 5A1 SafeFFICert API & CI FFI Bridge Linter Gate."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
from typing import Any

from .channel1_audit import (
    BridgePairReport,
    KeyMendAuditReport,
    audit_bridge_pair,
    audit_constellation_readonly,
    audit_keymend_rust_readonly,
)
from .ffi_layout import (
    FFIContractReceipt,
    LayoutParityReport,
    certify_ffi_contract,
    verify_struct_parity,
)
from .ir import (
    ABIType,
    BorrowMode,
    FFIContract,
    FieldSpec,
    PartialBorrow,
    PartialBorrowQuery,
    R2C2Obligation,
    SchemaValidationError,
    SliceInterval64,
    TargetABI,
    X86Block,
    X86Instr,
    X86Opcode,
    validate_schema_keys,
)
from .partial_borrow import PartialBorrowReceipt, verify_partial_borrow_query
from .r2c2_refiner import R2C2RefinementReceipt, verify_r2c2_obligation
from .sail_x86_abi import X86VerificationReceipt, verify_x86_equivalence_and_abi


def _parse_abi_type(raw: Any) -> ABIType:
    if isinstance(raw, ABIType):
        return raw
    if isinstance(raw, str):
        if "[" in raw and raw.endswith("]"):
            base, rest = raw.split("[", 1)
            return ABIType.array(base.strip(), int(rest[:-1].strip()))
        return ABIType.scalar(raw.strip())
    raise SchemaValidationError(f"Unsupported ABI type specifier: {raw!r}")


def _parse_fields(raw_fields: Any, context: str) -> tuple[FieldSpec, ...]:
    if not isinstance(raw_fields, (list, tuple)):
        raise SchemaValidationError(f"{context} must be a sequence of field specs")
    out: list[FieldSpec] = []
    for idx, item in enumerate(raw_fields):
        if isinstance(item, FieldSpec):
            out.append(item)
        elif isinstance(item, Mapping):
            validate_schema_keys(
                item,
                allowed_keys=("name", "type"),
                required_keys=("name", "type"),
                context=f"{context}[{idx}]",
            )
            out.append(FieldSpec(name=str(item["name"]), ty=_parse_abi_type(item["type"])))
        else:
            raise SchemaValidationError(f"Invalid field entry at {context}[{idx}]")
    return tuple(out)


def _parse_x86_instrs(raw_instrs: Any, context: str) -> tuple[X86Instr, ...]:
    if not isinstance(raw_instrs, (list, tuple)):
        raise SchemaValidationError(f"{context} must be a list of x86 instructions")
    out: list[X86Instr] = []
    for idx, item in enumerate(raw_instrs):
        if isinstance(item, X86Instr):
            out.append(item)
        elif isinstance(item, Mapping):
            validate_schema_keys(
                item,
                allowed_keys=("opcode", "dst", "src", "imm"),
                required_keys=("opcode", "dst"),
                context=f"{context}[{idx}]",
            )
            op_val = item["opcode"]
            opcode = (
                X86Opcode[op_val.upper()] if isinstance(op_val, str) else X86Opcode(int(op_val))
            )
            out.append(
                X86Instr(
                    opcode=opcode,
                    dst=int(item["dst"]),
                    src=int(item.get("src", 0)),
                    imm=int(item.get("imm", 0)),
                )
            )
        else:
            raise SchemaValidationError(f"Invalid instruction at {context}[{idx}]")
    return tuple(out)


def certify_ffi_layout(
    payload: Mapping[str, Any],
    *,
    fail_closed: bool = True,
) -> LayoutParityReport:
    """Law 5A1 entry point: verify C <-> Rust/Python struct layout parity."""
    validate_schema_keys(
        payload,
        allowed_keys=("c_fields", "target_fields", "c_packed", "target_packed"),
        required_keys=("c_fields", "target_fields"),
        context="certify_ffi_layout",
    )
    c_fields = _parse_fields(payload["c_fields"], "c_fields")
    t_fields = _parse_fields(payload["target_fields"], "target_fields")
    return verify_struct_parity(
        c_fields,
        t_fields,
        c_packed=bool(payload.get("c_packed", False)),
        target_packed=bool(payload.get("target_packed", False)),
        fail_closed=fail_closed,
    )


def certify_ffi_wrapper_contract(
    payload: Mapping[str, Any],
    *,
    fail_closed: bool = True,
) -> FFIContractReceipt:
    """Law 5A1 entry point: certify complete SF1 contract (layout + niches + 64-bit slices)."""
    validate_schema_keys(
        payload,
        allowed_keys=(
            "name",
            "c_fields",
            "target_fields",
            "c_packed",
            "target_packed",
            "niche_samples",
            "slice_pairs",
        ),
        required_keys=("name", "c_fields", "target_fields"),
        context="certify_ffi_wrapper_contract",
    )
    niches: list[tuple[ABIType, int]] = []
    for idx, n_item in enumerate(payload.get("niche_samples", ())):
        validate_schema_keys(
            n_item,
            allowed_keys=("type", "raw"),
            required_keys=("type", "raw"),
            context=f"niche_samples[{idx}]",
        )
        niches.append((_parse_abi_type(n_item["type"]), int(n_item["raw"])))

    slices: list[tuple[SliceInterval64, SliceInterval64]] = []
    for idx, s_item in enumerate(payload.get("slice_pairs", ())):
        validate_schema_keys(
            s_item,
            allowed_keys=("base1", "len1", "base2", "len2"),
            required_keys=("base1", "len1", "base2", "len2"),
            context=f"slice_pairs[{idx}]",
        )
        slices.append(
            (
                SliceInterval64(int(s_item["base1"]), int(s_item["len1"])),
                SliceInterval64(int(s_item["base2"]), int(s_item["len2"])),
            )
        )

    contract = FFIContract(
        name=str(payload["name"]),
        c_fields=_parse_fields(payload["c_fields"], "c_fields"),
        target_fields=_parse_fields(payload["target_fields"], "target_fields"),
        c_packed=bool(payload.get("c_packed", False)),
        target_packed=bool(payload.get("target_packed", False)),
        niche_samples=tuple(niches),
        slice_pairs=tuple(slices),
    )
    return certify_ffi_contract(contract, fail_closed=fail_closed)


def verify_c_to_rust_refinement(
    payload: Mapping[str, Any],
    *,
    fail_closed: bool = True,
) -> R2C2RefinementReceipt:
    """Law 5A1 entry point: verify SF2 R2C2 C-to-Rust LLVM-IR refinement in pure QF_BV."""
    validate_schema_keys(
        payload,
        allowed_keys=("name", "op", "guarded", "extra_assumptions", "timeout_ms"),
        required_keys=("name", "op"),
        context="verify_c_to_rust_refinement",
    )
    ob = R2C2Obligation(
        name=str(payload["name"]),
        op=str(payload["op"]),
        guarded=bool(payload.get("guarded", True)),
        extra_assumptions=tuple(str(x) for x in payload.get("extra_assumptions", ())),
    )
    return verify_r2c2_obligation(
        ob,
        timeout_ms=int(payload.get("timeout_ms", 10_000)),
        fail_closed=fail_closed,
    )


def check_partial_borrows(
    payload: Mapping[str, Any],
    *,
    fail_closed: bool = True,
) -> PartialBorrowReceipt:
    """Law 5A1 entry point: verify SF3 view-typed partial borrows and callee view containment."""
    validate_schema_keys(
        payload,
        allowed_keys=("name", "m1", "v1", "m2", "v2", "callee_access_mask"),
        required_keys=("name", "m1", "v1", "m2", "v2", "callee_access_mask"),
        context="check_partial_borrows",
    )
    q = PartialBorrowQuery(
        name=str(payload["name"]),
        b1=PartialBorrow(BorrowMode(str(payload["m1"])), int(payload["v1"])),
        b2=PartialBorrow(BorrowMode(str(payload["m2"])), int(payload["v2"])),
        callee_access_mask=int(payload["callee_access_mask"]),
    )
    return verify_partial_borrow_query(q, fail_closed=fail_closed)


def verify_x86_block_and_abi(
    payload: Mapping[str, Any],
    *,
    fail_closed: bool = True,
) -> X86VerificationReceipt:
    """Law 5A1 entry point: verify SF4 sail-x86 block equivalence & Win64/SysV ABI preservation."""
    validate_schema_keys(
        payload,
        allowed_keys=(
            "name",
            "abi",
            "instrs",
            "opt_instrs",
            "rsp_entry",
            "live_out_regs",
            "live_out_flags",
            "timeout_ms",
        ),
        required_keys=("name", "abi", "instrs"),
        context="verify_x86_block_and_abi",
    )
    abi = TargetABI(str(payload["abi"]))
    live_regs = tuple(int(r) for r in payload.get("live_out_regs", (2,)))
    live_flags = tuple(str(f) for f in payload.get("live_out_flags", ("cf", "zf", "sf", "of")))
    orig = X86Block(
        name=str(payload["name"]),
        instrs=_parse_x86_instrs(payload["instrs"], "instrs"),
        abi=abi,
        live_out_regs=live_regs,
        live_out_flags=live_flags,
    )
    opt: X86Block | None = None
    if payload.get("opt_instrs") is not None:
        opt = X86Block(
            name=f"{payload['name']}_opt",
            instrs=_parse_x86_instrs(payload["opt_instrs"], "opt_instrs"),
            abi=abi,
            live_out_regs=live_regs,
            live_out_flags=live_flags,
        )
    return verify_x86_equivalence_and_abi(
        orig,
        opt,
        rsp_entry=int(payload.get("rsp_entry", 0x00007FFFFFFFE000)),
        timeout_ms=int(payload.get("timeout_ms", 10_000)),
        fail_closed=fail_closed,
    )


def audit_channel1_constellation(
    constellation_root: Path | None = None,
    keymend_root: Path | None = None,
) -> tuple[tuple[BridgePairReport, ...], KeyMendAuditReport | None]:
    """Strictly read-only Channel-1 audit of Constellation bridges and optional KeyMend crate."""
    bridges = audit_constellation_readonly(constellation_root)
    km: KeyMendAuditReport | None = None
    if keymend_root is not None:
        km = audit_keymend_rust_readonly(keymend_root)
    return bridges, km


def ci_lint_ffi_bridge(
    header_path: Path,
    bridge_path: Path,
    *,
    repo_name: str = "custom",
    fail_closed: bool = True,
) -> BridgePairReport:
    """Drop-in CI linter gate verifying C header <-> Python ctypes bridge parity."""
    return audit_bridge_pair(
        repo_name,
        header_path,
        bridge_path,
        fail_closed=fail_closed,
    )
