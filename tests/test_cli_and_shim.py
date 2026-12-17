"""Tests for SafeFFICert CLI commands and Law 5A1 drop-in shim API."""

from __future__ import annotations

import json

from safefficert import certify_ffi_wrapper_contract
from safefficert.cli import main as cli_main


def test_cli_passing_commands(capsys: object) -> None:
    assert cli_main(["info"]) == 0
    assert cli_main(["verify-golden", "--json"]) == 0
    spec_json = json.dumps(
        {
            "c_fields": [{"name": "a", "type": "u8"}, {"name": "b", "type": "u64"}],
            "target_fields": [{"name": "a", "type": "u8"}, {"name": "b", "type": "u64"}],
        }
    )
    assert cli_main(["check-layout", "--spec", spec_json]) == 0
    assert cli_main(["check-r2c2", "--op", "add_nsw"]) == 0
    assert (
        cli_main(
            [
                "check-borrow",
                "--m1",
                "mut",
                "--v1",
                "0x0F",
                "--m2",
                "mut",
                "--v2",
                "0xF0",
                "--access",
                "0x05",
            ]
        )
        == 0
    )
    assert cli_main(["check-x86", "--abi", "win64", "--clobber", "0x0007"]) == 0


def test_cli_fail_closed_exit_codes() -> None:
    assert cli_main(["check-r2c2", "--op", "add_nsw", "--unguarded"]) == 1
    assert (
        cli_main(
            [
                "check-borrow",
                "--m1",
                "mut",
                "--v1",
                "0x03",
                "--m2",
                "shared",
                "--v2",
                "0x06",
                "--access",
                "0x03",
            ]
        )
        == 1
    )
    assert cli_main(["check-x86", "--abi", "win64", "--clobber", "0x00C0"]) == 1


def test_shim_wrapper_contract_pass() -> None:
    rec = certify_ffi_wrapper_contract(
        {
            "name": "ok_contract",
            "c_fields": [{"name": "k", "type": "u64"}, {"name": "arr", "type": "u8[8]"}],
            "target_fields": [{"name": "k", "type": "u64"}, {"name": "arr", "type": "u8[8]"}],
            "niche_samples": [{"type": "bool", "raw": 1}],
            "slice_pairs": [{"base1": 4096, "len1": 16, "base2": 4112, "len2": 16}],
        }
    )
    assert rec.passed is True
    assert rec.layout_report.c_layout.size == 16
