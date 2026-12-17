"""Tests for pure separated QF_LIA + QF_BV Z3 symbolic verification suite."""

from __future__ import annotations

import importlib.util
import sys

from safefficert.native_bridge import default_repo_root


def test_z3_symbolic_suite_24_of_24() -> None:
    script = default_repo_root() / "proofs" / "symbolic" / "verify_safefficert_z3.py"
    assert script.is_file()
    spec = importlib.util.spec_from_file_location("verify_safefficert_z3", script)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)

    report = mod.verify_all()
    assert report["bv2int_used"] is False
    assert report["unknown_count"] == 0
    assert report["total_checks"] == 24
    assert report["passed_checks"] == 24
    for chk in report["checks"]:
        assert chk["passed"] is True, f"Z3 check failed: {chk}"
        assert chk["logic"] in ("QF_LIA", "QF_BV")
        assert chk["actual"] != "unknown"
