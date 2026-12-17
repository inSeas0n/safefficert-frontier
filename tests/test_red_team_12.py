"""Cohort C: 12-Attack Adversarial Red-Team Matrix (ATK-01..ATK-12), all fail-closed."""

from __future__ import annotations

from pathlib import Path

import pytest

from safefficert import (
    ABIType,
    CertificateTamperError,
    FFIContract,
    FFISignature,
    FieldSpec,
    LayoutMismatchError,
    NicheViolationError,
    PartialBorrowError,
    R2C2RefinementError,
    SchemaValidationError,
    SliceAliasingError,
    SliceInterval64,
    X86ABIViolationError,
    certify_ffi_contract,
    certify_ffi_layout,
    check_partial_borrows,
    verify_c_to_rust_refinement,
    verify_signature_parity,
    verify_three_way_golden,
    verify_x86_block_and_abi,
)
from safefficert.native_bridge import default_repo_root


def test_atk01_packed_vs_natural_abi() -> None:
    with pytest.raises(LayoutMismatchError):
        certify_ffi_layout(
            {
                "c_fields": [{"name": "a", "type": "u8"}, {"name": "b", "type": "u64"}],
                "target_fields": [{"name": "a", "type": "u8"}, {"name": "b", "type": "u64"}],
                "c_packed": True,
                "target_packed": False,
            }
        )


def test_atk02_invalid_bool_niche_64() -> None:
    with pytest.raises(NicheViolationError):
        certify_ffi_contract(
            FFIContract(
                name="atk02",
                c_fields=(FieldSpec("b", ABIType.scalar("bool")),),
                target_fields=(FieldSpec("b", ABIType.scalar("bool")),),
                niche_samples=((ABIType.scalar("bool"), 0x40),),
            )
        )


def test_atk03_overlapping_mut_slices() -> None:
    with pytest.raises(SliceAliasingError):
        certify_ffi_contract(
            FFIContract(
                name="atk03",
                c_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                target_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                slice_pairs=((SliceInterval64(0x1000, 16), SliceInterval64(0x1008, 16)),),
            )
        )


def test_atk04_signed_unsigned_signature_mismatch() -> None:
    with pytest.raises(LayoutMismatchError):
        verify_signature_parity(
            FFISignature("f", (ABIType.scalar("i32"),), ABIType.scalar("i32")),
            FFISignature("f", (ABIType.scalar("u32"),), ABIType.scalar("i32")),
        )


def test_atk05_slice_u64_wraparound() -> None:
    with pytest.raises(SliceAliasingError):
        certify_ffi_contract(
            FFIContract(
                name="atk05",
                c_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                target_fields=(FieldSpec("p", ABIType.scalar("ptr")),),
                slice_pairs=(
                    (SliceInterval64(0xFFFFFFFFFFFFFFF8, 16), SliceInterval64(0x1000, 16)),
                ),
            )
        )


def test_atk06_r2c2_sext_vs_zext_sign_flip() -> None:
    with pytest.raises(R2C2RefinementError):
        verify_c_to_rust_refinement({"name": "atk06", "op": "sext_vs_zext", "guarded": False})


def test_atk07_r2c2_unguarded_nsw_overflow() -> None:
    with pytest.raises(R2C2RefinementError):
        verify_c_to_rust_refinement({"name": "atk07", "op": "add_nsw", "guarded": False})


def test_atk08_overlapping_partial_borrow_views() -> None:
    with pytest.raises(PartialBorrowError):
        check_partial_borrows(
            {
                "name": "atk08",
                "m1": "mut",
                "v1": 0x03,
                "m2": "shared",
                "v2": 0x06,
                "callee_access_mask": 0x03,
            }
        )


def test_atk09_callee_view_escape() -> None:
    with pytest.raises(PartialBorrowError):
        check_partial_borrows(
            {
                "name": "atk09",
                "m1": "mut",
                "v1": 0x8000,
                "m2": "mut",
                "v2": 0x7FFF,
                "callee_access_mask": 0xFFFF,
            }
        )


def test_atk10_x86_add1_vs_inc_cf_clobber() -> None:
    with pytest.raises(X86ABIViolationError):
        verify_x86_block_and_abi(
            {
                "name": "atk10",
                "abi": "win64",
                "instrs": [{"opcode": "INC", "dst": 0}],
                "opt_instrs": [{"opcode": "ADD_IMM", "dst": 0, "imm": 1}],
                "live_out_regs": [0],
                "live_out_flags": ["cf", "zf", "sf", "of"],
            }
        )


def test_atk11_win64_rsi_rdi_clobber_and_rsp_misalign() -> None:
    with pytest.raises(X86ABIViolationError):
        verify_x86_block_and_abi(
            {
                "name": "atk11",
                "abi": "win64",
                "instrs": [
                    {"opcode": "MOV_IMM", "dst": 6, "imm": 1},
                    {"opcode": "MOV_IMM", "dst": 7, "imm": 2},
                ],
                "rsp_entry": 0x00007FFFFFFFE008,
            }
        )


def test_atk12_fail_closed_meta_gates(tmp_path: Path) -> None:
    # 12a: Z3 timeout / non-positive timeout
    with pytest.raises(R2C2RefinementError):
        verify_c_to_rust_refinement(
            {"name": "atk12a", "op": "add_nsw", "guarded": True, "timeout_ms": 0}
        )

    # 12b: Vacuous / contradictory hypothesis
    with pytest.raises(R2C2RefinementError):
        verify_c_to_rust_refinement(
            {
                "name": "atk12b",
                "op": "add_nsw",
                "guarded": True,
                "extra_assumptions": ["contradiction"],
            }
        )

    # 12c: Unknown schema key
    with pytest.raises(SchemaValidationError):
        certify_ffi_layout(
            {
                "c_fields": [{"name": "x", "type": "u64"}],
                "target_fields": [{"name": "x", "type": "u64"}],
                "evil_extra_key": 1,
            }
        )

    # 12d: Tampered golden_vectors.json SHA-256
    root = default_repo_root()
    g_copy = tmp_path / "golden_vectors.json"
    s_copy = tmp_path / "golden_vectors.json.sha256"
    orig = (root / "artifacts" / "golden_vectors.json").read_bytes()
    g_copy.write_bytes(orig.replace(b'"size": 16', b'"size": 17', 1))
    s_copy.write_text(
        (root / "artifacts" / "golden_vectors.json.sha256").read_text(encoding="utf-8"),
        encoding="utf-8",
    )
    with pytest.raises(CertificateTamperError):
        verify_three_way_golden(g_copy, s_copy, fail_closed=True)
