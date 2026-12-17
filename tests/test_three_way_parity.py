"""3-Way Lean <-> Python/Z3 <-> C++20/AVX-512 parity & randomized differential tests."""

from __future__ import annotations

import ctypes
import random

from safefficert import (
    SYSV_CALLEE_SAVED_MASK,
    WIN64_CALLEE_SAVED_MASK,
    NativeSafeFFIBridge,
    SfcX86Instr,
    SfcX86State,
    verify_three_way_golden,
)


def test_golden_vectors_three_way_parity() -> None:
    bridge = NativeSafeFFIBridge()
    assert bridge.abi_version() == 1
    assert ctypes.sizeof(SfcX86Instr) == 24
    assert ctypes.sizeof(SfcX86State) == 136

    rep = verify_three_way_golden(bridge=bridge, fail_closed=True)
    assert rep.passed is True
    assert rep.total_vectors == 35
    assert rep.mismatches == ()
    assert rep.sha256_expected == rep.sha256_python == rep.sha256_cpp


def test_randomized_avx512_vs_scalar_vs_python_differential() -> None:
    bridge = NativeSafeFFIBridge()
    rng = random.Random(20260417)
    n = 4099  # intentionally non-multiple of 8 to exercise AVX-512 tail path

    # 1. ABI layouts
    co = [rng.randrange(0, 512, 4) for _ in range(n)]
    cs = [rng.choice((1, 2, 4, 8, 16)) for _ in range(n)]
    ca = [rng.choice((1, 2, 4, 8)) for _ in range(n)]
    cg = [rng.randrange(2) for _ in range(n)]
    ro = [v + (1 if i % 17 == 0 else 0) for i, v in enumerate(co)]
    rs = list(cs)
    ra = list(ca)
    rg = [v ^ (1 if i % 29 == 0 else 0) for i, v in enumerate(cg)]
    ok_avx, m_avx = bridge.verify_abi_layouts_batch(co, cs, ca, cg, ro, rs, ra, rg, use_avx512=True)
    ok_sca, m_sca = bridge.verify_abi_layouts_batch(
        co, cs, ca, cg, ro, rs, ra, rg, use_avx512=False
    )
    assert ok_avx == ok_sca and m_avx == m_sca

    # 2. 64-bit slices
    b1 = [0xFFFFFFFFFFFFFFF8 if i % 97 == 0 else 0x10000 + i * 32 for i in range(n)]
    l1 = [16] * n
    b2 = [0x10000 + i * 32 + (8 if i % 19 == 0 else 16) for i in range(n)]
    l2 = [16] * n
    s_avx, f_avx = bridge.scan_slice_overlaps_batch(b1, l1, b2, l2, use_avx512=True)
    s_sca, f_sca = bridge.scan_slice_overlaps_batch(b1, l1, b2, l2, use_avx512=False)
    assert s_avx == s_sca and f_avx == f_sca

    # 3. Partial borrows
    m1 = [rng.randrange(2) for _ in range(n)]
    v1 = [rng.getrandbits(64) for _ in range(n)]
    m2 = [rng.randrange(2) for _ in range(n)]
    v2 = [rng.getrandbits(64) if i % 3 == 0 else (~v1[i]) & ((1 << 64) - 1) for i in range(n)]
    acc = [v1[i] & 0xFFFF if i % 5 != 0 else v1[i] | 1 for i in range(n)]
    pb_avx, pbf_avx = bridge.check_partial_borrows_batch(m1, v1, m2, v2, acc, use_avx512=True)
    pb_sca, pbf_sca = bridge.check_partial_borrows_batch(m1, v1, m2, v2, acc, use_avx512=False)
    assert pb_avx == pb_sca and pbf_avx == pbf_sca

    # 4. x86 umin + Win64/SysV ABI + 16 B RSP
    rax = [rng.getrandbits(64) for _ in range(n)]
    rcx = [rng.getrandbits(64) for _ in range(n)]
    rsp = [0x7FFFFFFFE000 if i % 13 != 0 else 0x7FFFFFFFE008 for i in range(n)]
    cm = [rng.choice((0x0007, 0x00C0, 0x0008, 0x8000)) for _ in range(n)]
    w64 = [rng.randrange(2) for _ in range(n)]
    u_avx, a_avx, af_avx = bridge.eval_x86_blocks_and_abi_batch(
        rax, rcx, rsp, cm, w64, use_avx512=True
    )
    u_sca, a_sca, af_sca = bridge.eval_x86_blocks_and_abi_batch(
        rax, rcx, rsp, cm, w64, use_avx512=False
    )
    assert u_avx == u_sca and a_avx == a_sca and af_avx == af_sca
    for i in range(n):
        assert u_avx[i] == min(rax[i], rcx[i])
        cs_mask = WIN64_CALLEE_SAVED_MASK if w64[i] else SYSV_CALLEE_SAVED_MASK
        expected = 1 if ((cm[i] & cs_mask) == 0 and (rsp[i] & 0xF) == 0) else 0
        assert a_avx[i] == expected
