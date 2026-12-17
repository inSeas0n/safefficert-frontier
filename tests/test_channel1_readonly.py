"""Tests for strictly read-only Channel-1 C<->ctypes and Rust unsafe auditor."""

from __future__ import annotations

from pathlib import Path

import pytest

from safefficert import (
    LayoutMismatchError,
    audit_keymend_rust_readonly,
    ci_lint_ffi_bridge,
)
from safefficert.native_bridge import default_repo_root


def test_self_bridge_ci_lint_passes() -> None:
    root = default_repo_root()
    rep = ci_lint_ffi_bridge(
        root / "csrc" / "safefficert_avx512.h",
        root / "src" / "safefficert" / "native_bridge.py",
        repo_name="safefficert-frontier",
        fail_closed=True,
    )
    assert rep.passed is True
    assert rep.structs_checked == 2
    assert rep.functions_checked == 15
    assert rep.static_asserts_checked == 2
    assert rep.mismatches == ()


def test_synthetic_bridge_passing_and_failing_cases(tmp_path: Path) -> None:
    hdr = tmp_path / "demo.h"
    hdr.write_text(
        """
#define DEMO_MAX 4
typedef struct DemoItem {
    uint32_t id;
    uint32_t flags;
} DemoItem;
typedef struct DemoWrap {
    int32_t count;
    DemoItem items[DEMO_MAX];
    uint64_t checksum;
} DemoWrap;
static_assert(sizeof(DemoItem) == 8, "8B");
static_assert(sizeof(DemoWrap) == 48, "48B");
extern "C" {
DEMO_API int32_t demo_run(const DemoWrap* w, int64_t a, int64_t b);
DEMO_API int32_t demo_run_alias(const DemoWrap* w, int64_t a, int64_t b);
}
""",
        encoding="utf-8",
    )
    py_ok = tmp_path / "bridge_ok.py"
    py_ok.write_text(
        """
import ctypes
DEMO_MAX = 4
class DemoItem(ctypes.Structure):
    _fields_ = [("id", ctypes.c_uint32), ("flags", ctypes.c_uint32)]
class DemoWrap(ctypes.Structure):
    _fields_ = [
        ("count", ctypes.c_int32),
        ("items", DemoItem * DEMO_MAX),
        ("checksum", ctypes.c_uint64),
    ]
def bind(lib):
    lib.demo_run.argtypes = [ctypes.POINTER(DemoWrap)] + [ctypes.c_int64] * 2
    lib.demo_run.restype = ctypes.c_int32
    lib.demo_run_alias.argtypes = lib.demo_run.argtypes
    lib.demo_run_alias.restype = ctypes.c_int32
""",
        encoding="utf-8",
    )
    rep = ci_lint_ffi_bridge(hdr, py_ok, repo_name="demo_ok", fail_closed=True)
    assert rep.passed is True
    assert rep.structs_checked == 2
    assert rep.functions_checked == 2

    # Inject signedness + packed drift -> must fail closed
    py_bad = tmp_path / "bridge_bad.py"
    py_bad.write_text(
        """
import ctypes
DEMO_MAX = 4
class DemoItem(ctypes.Structure):
    _fields_ = [("id", ctypes.c_int32), ("flags", ctypes.c_uint32)]
class DemoWrap(ctypes.Structure):
    _pack_ = 1
    _fields_ = [
        ("count", ctypes.c_int32),
        ("items", DemoItem * DEMO_MAX),
        ("checksum", ctypes.c_uint64),
    ]
def bind(lib):
    lib.demo_run.argtypes = [ctypes.POINTER(DemoWrap), ctypes.c_uint64, ctypes.c_int64]
    lib.demo_run.restype = ctypes.c_int32
""",
        encoding="utf-8",
    )
    with pytest.raises(LayoutMismatchError):
        ci_lint_ffi_bridge(hdr, py_bad, repo_name="demo_bad", fail_closed=True)


def test_readonly_rust_audit_synthetic_crate(tmp_path: Path) -> None:
    src = tmp_path / "src"
    src.mkdir()
    rs = src / "win_ffi.rs"
    rs.write_text(
        """
use windows::Win32::UI::WindowsAndMessaging::SetWindowsHookExW;
unsafe extern "system" fn hook_cb() {}
// SAFETY: pointer validated non-null by caller
pub unsafe fn install() {
    unsafe { hook_cb(); }
}
""",
        encoding="utf-8",
    )
    rep = audit_keymend_rust_readonly(tmp_path)
    assert rep.files_scanned == 1
    assert rep.total_unsafe_lines == 3
    assert rep.total_unsafe_blocks == 1
    assert rep.total_unsafe_fns == 1
    assert rep.total_unsafe_externs == 1
    assert rep.total_safety_comments == 1
    assert rep.total_win32_ffi_imports >= 2
    assert rep.read_only_verified is True
