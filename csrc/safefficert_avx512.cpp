#ifndef SAFEFFICERT_BUILD_DLL
#  define SAFEFFICERT_BUILD_DLL
#endif
#include "safefficert_avx512.h"

#include <cstring>

#if defined(_MSC_VER)
#  pragma float_control(precise, on)
#  pragma fp_contract(off)
#  include <intrin.h>
#  if defined(__AVX512F__)
#    include <immintrin.h>
#  endif
#elif defined(__clang__)
#  pragma STDC FP_CONTRACT OFF
#  if defined(__AVX512F__)
#    include <immintrin.h>
#  endif
#else
#  if defined(__AVX512F__)
#    include <immintrin.h>
#  endif
#endif

namespace {

inline uint64_t align_up_u64(uint64_t offset, uint64_t align) noexcept {
    if (align == 0ULL) {
        return offset;
    }
    return ((offset + align - 1ULL) / align) * align;
}

inline uint8_t msb64(uint64_t x) noexcept {
    return static_cast<uint8_t>((x >> 63U) & 1ULL);
}

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U,
};

inline void sha256_compress(uint32_t h[8], const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24U) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16U) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8U)  |
               (static_cast<uint32_t>(block[i * 4 + 3]));
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t w15 = w[i - 15];
        const uint32_t w2  = w[i - 2];
        const uint32_t s0  = rotr32(w15, 7U) ^ rotr32(w15, 18U) ^ (w15 >> 3U);
        const uint32_t s1  = rotr32(w2, 17U) ^ rotr32(w2, 19U) ^ (w2 >> 10U);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; ++i) {
        const uint32_t s1    = rotr32(e, 6U) ^ rotr32(e, 11U) ^ rotr32(e, 25U);
        const uint32_t ch    = (e & f) ^ ((~e) & g);
        const uint32_t temp1 = hh + s1 + ch + kSha256K[i] + w[i];
        const uint32_t s0    = rotr32(a, 2U) ^ rotr32(a, 13U) ^ rotr32(a, 22U);
        const uint32_t maj   = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t temp2 = s0 + maj;
        hh = g;
        g  = f;
        f  = e;
        e  = d + temp1;
        d  = c;
        c  = b;
        b  = a;
        a  = temp1 + temp2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

#if defined(__AVX512F__)
constexpr uint8_t kPop4[16] = {
    0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4
};

inline int popcount_u8(uint8_t m) noexcept {
    return static_cast<int>(kPop4[m & 0xFU] + kPop4[m >> 4U]);
}

constexpr uint64_t make_mask8_word(uint8_t m) noexcept {
    uint64_t w = 0ULL;
    for (int lane = 0; lane < 8; ++lane) {
        w |= static_cast<uint64_t>((m >> lane) & 1U) << (lane * 8);
    }
    return w;
}

struct Mask8Lut {
    uint64_t entries[256];
    constexpr Mask8Lut() noexcept : entries{} {
        for (int i = 0; i < 256; ++i) {
            entries[i] = make_mask8_word(static_cast<uint8_t>(i));
        }
    }
};

constexpr Mask8Lut kMask8ToBytes{};

inline void store_mask8_bytes(uint8_t* dst, uint8_t m) noexcept {
    const uint64_t w = kMask8ToBytes.entries[m];
    std::memcpy(dst, &w, 8U);
}
#endif

}  // namespace

extern "C" {

SFC_API uint32_t sfc_abi_version(void) {
    return SAFEFFICERT_ABI_VERSION;
}

SFC_API int32_t sfc_has_avx512f(void) {
#if defined(_MSC_VER)
    int info[4] = {0, 0, 0, 0};
    __cpuidex(info, 0, 0);
    if (info[0] < 7) {
        return 0;
    }
    int info1[4] = {0, 0, 0, 0};
    __cpuidex(info1, 1, 0);
    // Check OSXSAVE (ECX bit 27)
    if ((info1[2] & (1 << 27)) == 0) {
        return 0;
    }
    const unsigned long long xcr0 = _xgetbv(0);
    // Check XMM(1), YMM(2), opmask(5), ZMM_Hi256(6), Hi16_ZMM(7) -> 0xE6
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) {
        return 0;
    }
    int info7[4] = {0, 0, 0, 0};
    __cpuidex(info7, 7, 0);
    return ((info7[1] & (1 << 16)) != 0) ? 1 : 0;
#elif defined(__AVX512F__)
    return __builtin_cpu_supports("avx512f") ? 1 : 0;
#else
    return 0;
#endif
}

SFC_API size_t sfc_sizeof_x86_instr(void) {
    return sizeof(SfcX86Instr);
}

SFC_API size_t sfc_sizeof_x86_state(void) {
    return sizeof(SfcX86State);
}

SFC_API int32_t sfc_compute_struct_layout(
    const uint32_t* field_sizes,
    const uint32_t* field_aligns,
    uint32_t        n_fields,
    int32_t         packed,
    uint64_t*       out_offsets,
    uint64_t*       out_size,
    uint64_t*       out_align
) {
    if (out_size == nullptr || out_align == nullptr) {
        return -1;
    }
    if (n_fields > 0U && (field_sizes == nullptr || field_aligns == nullptr || out_offsets == nullptr)) {
        return -1;
    }
    uint64_t cur_off = 0ULL;
    uint64_t max_align = 1ULL;
    for (uint32_t i = 0U; i < n_fields; ++i) {
        const uint64_t sz = static_cast<uint64_t>(field_sizes[i]);
        const uint64_t al = (packed != 0) ? 1ULL : static_cast<uint64_t>(field_aligns[i]);
        if (al == 0ULL) {
            return -2;
        }
        const uint64_t off = (packed != 0) ? cur_off : align_up_u64(cur_off, al);
        out_offsets[i] = off;
        cur_off = off + sz;
        if (al > max_align) {
            max_align = al;
        }
    }
    *out_align = (packed != 0) ? 1ULL : max_align;
    *out_size  = (packed != 0) ? cur_off : align_up_u64(cur_off, max_align);
    return 0;
}

SFC_API int32_t sfc_verify_abi_layouts_scalar(
    const uint64_t* c_offs,
    const uint64_t* c_sizes,
    const uint64_t* c_aligns,
    const uint8_t*  c_signed,
    const uint64_t* r_offs,
    const uint64_t* r_sizes,
    const uint64_t* r_aligns,
    const uint8_t*  r_signed,
    size_t          n_records,
    uint8_t*        out_ok,
    uint64_t*       out_mismatch_count
) {
    if (out_mismatch_count == nullptr) {
        return -1;
    }
    if (n_records > 0U &&
        (c_offs == nullptr || c_sizes == nullptr || c_aligns == nullptr || c_signed == nullptr ||
         r_offs == nullptr || r_sizes == nullptr || r_aligns == nullptr || r_signed == nullptr)) {
        return -1;
    }
    uint64_t mismatches = 0ULL;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (size_t i = 0U; i < n_records; ++i) {
        const uint8_t ok =
            (c_offs[i] == r_offs[i] &&
             c_sizes[i] == r_sizes[i] &&
             c_aligns[i] == r_aligns[i] &&
             (c_signed[i] != 0U) == (r_signed[i] != 0U)) ? 1U : 0U;
        if (out_ok != nullptr) {
            out_ok[i] = ok;
        }
        mismatches += static_cast<uint64_t>(1U - ok);
    }
    *out_mismatch_count = mismatches;
    return (mismatches == 0ULL) ? 1 : 0;
}

SFC_API int32_t sfc_verify_abi_layouts_avx512(
    const uint64_t* c_offs,
    const uint64_t* c_sizes,
    const uint64_t* c_aligns,
    const uint8_t*  c_signed,
    const uint64_t* r_offs,
    const uint64_t* r_sizes,
    const uint64_t* r_aligns,
    const uint8_t*  r_signed,
    size_t          n_records,
    uint8_t*        out_ok,
    uint64_t*       out_mismatch_count
) {
    if (out_mismatch_count == nullptr) {
        return -1;
    }
    if (n_records > 0U &&
        (c_offs == nullptr || c_sizes == nullptr || c_aligns == nullptr || c_signed == nullptr ||
         r_offs == nullptr || r_sizes == nullptr || r_aligns == nullptr || r_signed == nullptr)) {
        return -1;
    }
#if defined(__AVX512F__)
    if (sfc_has_avx512f() != 0) {
        const __m512i zero = _mm512_setzero_si512();
        uint64_t mismatches = 0ULL;
        size_t i = 0U;
        for (; i + 8U <= n_records; i += 8U) {
            const __m512i co = _mm512_loadu_si512(c_offs + i);
            const __m512i ro = _mm512_loadu_si512(r_offs + i);
            const __m512i cs = _mm512_loadu_si512(c_sizes + i);
            const __m512i rs = _mm512_loadu_si512(r_sizes + i);
            const __m512i ca = _mm512_loadu_si512(c_aligns + i);
            const __m512i ra = _mm512_loadu_si512(r_aligns + i);
            __mmask8 m = _mm512_cmpeq_epu64_mask(co, ro);
            m = static_cast<__mmask8>(m & _mm512_cmpeq_epu64_mask(cs, rs));
            m = static_cast<__mmask8>(m & _mm512_cmpeq_epu64_mask(ca, ra));
            const __m128i cg_b = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(c_signed + i));
            const __m128i rg_b = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(r_signed + i));
            const __mmask8 cg_nz = _mm512_cmpneq_epu64_mask(_mm512_cvtepu8_epi64(cg_b), zero);
            const __mmask8 rg_nz = _mm512_cmpneq_epu64_mask(_mm512_cvtepu8_epi64(rg_b), zero);
            const uint8_t sign_ok = static_cast<uint8_t>(~(cg_nz ^ rg_nz));
            const uint8_t ok_mask = static_cast<uint8_t>(m & sign_ok);
            const uint8_t fail_mask = static_cast<uint8_t>(~ok_mask);
            mismatches += static_cast<uint64_t>(popcount_u8(fail_mask));
            if (out_ok != nullptr) {
                store_mask8_bytes(out_ok + i, ok_mask);
            }
        }
        for (; i < n_records; ++i) {
            const uint8_t ok =
                (c_offs[i] == r_offs[i] &&
                 c_sizes[i] == r_sizes[i] &&
                 c_aligns[i] == r_aligns[i] &&
                 (c_signed[i] != 0U) == (r_signed[i] != 0U)) ? 1U : 0U;
            if (out_ok != nullptr) {
                out_ok[i] = ok;
            }
            mismatches += static_cast<uint64_t>(1U - ok);
        }
        *out_mismatch_count = mismatches;
        return (mismatches == 0ULL) ? 1 : 0;
    }
#endif
    return sfc_verify_abi_layouts_scalar(
        c_offs, c_sizes, c_aligns, c_signed,
        r_offs, r_sizes, r_aligns, r_signed,
        n_records, out_ok, out_mismatch_count
    );
}

SFC_API int32_t sfc_scan_slice_overlaps_scalar(
    const uint64_t* base1,
    const uint64_t* len1,
    const uint64_t* base2,
    const uint64_t* len2,
    size_t          n_pairs,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
) {
    if (out_fail_count == nullptr) {
        return -1;
    }
    if (n_pairs > 0U &&
        (base1 == nullptr || len1 == nullptr || base2 == nullptr || len2 == nullptr)) {
        return -1;
    }
    uint64_t fails = 0ULL;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (size_t i = 0U; i < n_pairs; ++i) {
        const uint64_t b1 = base1[i];
        const uint64_t e1 = b1 + len1[i];
        const uint64_t b2 = base2[i];
        const uint64_t e2 = b2 + len2[i];
        const bool nw1  = (b1 <= e1);
        const bool nw2  = (b2 <= e2);
        const bool disj = (e1 <= b2) || (e2 <= b1);
        const uint8_t ok = (nw1 && nw2 && disj) ? 1U : 0U;
        if (out_safe != nullptr) {
            out_safe[i] = ok;
        }
        fails += static_cast<uint64_t>(1U - ok);
    }
    *out_fail_count = fails;
    return (fails == 0ULL) ? 1 : 0;
}

SFC_API int32_t sfc_scan_slice_overlaps_avx512(
    const uint64_t* base1,
    const uint64_t* len1,
    const uint64_t* base2,
    const uint64_t* len2,
    size_t          n_pairs,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
) {
    if (out_fail_count == nullptr) {
        return -1;
    }
    if (n_pairs > 0U &&
        (base1 == nullptr || len1 == nullptr || base2 == nullptr || len2 == nullptr)) {
        return -1;
    }
#if defined(__AVX512F__)
    if (sfc_has_avx512f() != 0) {
        uint64_t fails = 0ULL;
        size_t i = 0U;
        for (; i + 8U <= n_pairs; i += 8U) {
            const __m512i b1 = _mm512_loadu_si512(base1 + i);
            const __m512i l1 = _mm512_loadu_si512(len1 + i);
            const __m512i b2 = _mm512_loadu_si512(base2 + i);
            const __m512i l2 = _mm512_loadu_si512(len2 + i);
            const __m512i e1 = _mm512_add_epi64(b1, l1);
            const __m512i e2 = _mm512_add_epi64(b2, l2);
            const __mmask8 nw1  = _mm512_cmple_epu64_mask(b1, e1);
            const __mmask8 nw2  = _mm512_cmple_epu64_mask(b2, e2);
            const __mmask8 d12  = _mm512_cmple_epu64_mask(e1, b2);
            const __mmask8 d21  = _mm512_cmple_epu64_mask(e2, b1);
            const uint8_t ok_mask = static_cast<uint8_t>(nw1 & nw2 & (d12 | d21));
            const uint8_t fail_mask = static_cast<uint8_t>(~ok_mask);
            fails += static_cast<uint64_t>(popcount_u8(fail_mask));
            if (out_safe != nullptr) {
                store_mask8_bytes(out_safe + i, ok_mask);
            }
        }
        for (; i < n_pairs; ++i) {
            const uint64_t b1 = base1[i];
            const uint64_t e1 = b1 + len1[i];
            const uint64_t b2 = base2[i];
            const uint64_t e2 = b2 + len2[i];
            const uint8_t ok = (b1 <= e1 && b2 <= e2 && (e1 <= b2 || e2 <= b1)) ? 1U : 0U;
            if (out_safe != nullptr) {
                out_safe[i] = ok;
            }
            fails += static_cast<uint64_t>(1U - ok);
        }
        *out_fail_count = fails;
        return (fails == 0ULL) ? 1 : 0;
    }
#endif
    return sfc_scan_slice_overlaps_scalar(
        base1, len1, base2, len2, n_pairs, out_safe, out_fail_count
    );
}

SFC_API int32_t sfc_check_partial_borrows_scalar(
    const uint8_t*  m1_mut,
    const uint64_t* v1,
    const uint8_t*  m2_mut,
    const uint64_t* v2,
    const uint64_t* access,
    size_t          n_queries,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
) {
    if (out_fail_count == nullptr) {
        return -1;
    }
    if (n_queries > 0U &&
        (m1_mut == nullptr || v1 == nullptr || m2_mut == nullptr || v2 == nullptr || access == nullptr)) {
        return -1;
    }
    uint64_t fails = 0ULL;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (size_t i = 0U; i < n_queries; ++i) {
        const bool any_mut = (m1_mut[i] != 0U) || (m2_mut[i] != 0U);
        const bool compat  = (!any_mut) || ((v1[i] & v2[i]) == 0ULL);
        const bool sub_ok  = ((access[i] & (~v1[i])) == 0ULL);
        const uint8_t ok = (compat && sub_ok) ? 1U : 0U;
        if (out_safe != nullptr) {
            out_safe[i] = ok;
        }
        fails += static_cast<uint64_t>(1U - ok);
    }
    *out_fail_count = fails;
    return (fails == 0ULL) ? 1 : 0;
}

SFC_API int32_t sfc_check_partial_borrows_avx512(
    const uint8_t*  m1_mut,
    const uint64_t* v1,
    const uint8_t*  m2_mut,
    const uint64_t* v2,
    const uint64_t* access,
    size_t          n_queries,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
) {
    if (out_fail_count == nullptr) {
        return -1;
    }
    if (n_queries > 0U &&
        (m1_mut == nullptr || v1 == nullptr || m2_mut == nullptr || v2 == nullptr || access == nullptr)) {
        return -1;
    }
#if defined(__AVX512F__)
    if (sfc_has_avx512f() != 0) {
        const __m512i zero = _mm512_setzero_si512();
        uint64_t fails = 0ULL;
        size_t i = 0U;
        for (; i + 8U <= n_queries; i += 8U) {
            const __m512i mv1  = _mm512_loadu_si512(v1 + i);
            const __m512i mv2  = _mm512_loadu_si512(v2 + i);
            const __m512i macc = _mm512_loadu_si512(access + i);
            const __m512i ov   = _mm512_and_si512(mv1, mv2);
            // _mm512_andnot_si512(a, b) computes (~a) & b = (~v1) & access
            const __m512i esc  = _mm512_andnot_si512(mv1, macc);
            const __mmask8 disj_mask = _mm512_cmpeq_epu64_mask(ov, zero);
            const __mmask8 sub_mask  = _mm512_cmpeq_epu64_mask(esc, zero);
            const __m128i m1_b = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(m1_mut + i));
            const __m128i m2_b = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(m2_mut + i));
            const __m512i any_m = _mm512_cvtepu8_epi64(_mm_or_si128(m1_b, m2_b));
            const uint8_t mut_mask = static_cast<uint8_t>(_mm512_cmpneq_epu64_mask(any_m, zero));
            const uint8_t compat_mask = static_cast<uint8_t>((~mut_mask) | disj_mask);
            const uint8_t ok_mask = static_cast<uint8_t>(compat_mask & sub_mask);
            const uint8_t fail_mask = static_cast<uint8_t>(~ok_mask);
            fails += static_cast<uint64_t>(popcount_u8(fail_mask));
            if (out_safe != nullptr) {
                store_mask8_bytes(out_safe + i, ok_mask);
            }
        }
        for (; i < n_queries; ++i) {
            const bool any_mut = (m1_mut[i] != 0U) || (m2_mut[i] != 0U);
            const bool compat  = (!any_mut) || ((v1[i] & v2[i]) == 0ULL);
            const bool sub_ok  = ((access[i] & (~v1[i])) == 0ULL);
            const uint8_t ok = (compat && sub_ok) ? 1U : 0U;
            if (out_safe != nullptr) {
                out_safe[i] = ok;
            }
            fails += static_cast<uint64_t>(1U - ok);
        }
        *out_fail_count = fails;
        return (fails == 0ULL) ? 1 : 0;
    }
#endif
    return sfc_check_partial_borrows_scalar(
        m1_mut, v1, m2_mut, v2, access, n_queries, out_safe, out_fail_count
    );
}

SFC_API int32_t sfc_eval_x86_block(
    const SfcX86State* init_state,
    const SfcX86Instr* instrs,
    size_t             n_instrs,
    SfcX86State*       out_state,
    uint16_t*          out_clobber_mask
) {
    if (init_state == nullptr || out_state == nullptr || out_clobber_mask == nullptr) {
        return -1;
    }
    if (n_instrs > 0U && instrs == nullptr) {
        return -1;
    }
    SfcX86State st = *init_state;
    uint16_t cmask = 0U;

    for (size_t i = 0U; i < n_instrs; ++i) {
        const SfcX86Instr ins = instrs[i];
        if (ins.dst >= 16U || ins.src >= 16U) {
            return -2;
        }
        switch (ins.opcode) {
            case SFC_OP_MOV:
                st.regs[ins.dst] = st.regs[ins.src];
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            case SFC_OP_MOV_IMM:
                st.regs[ins.dst] = ins.imm;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            case SFC_OP_ADD: {
                const uint64_t a = st.regs[ins.dst];
                const uint64_t b = st.regs[ins.src];
                const uint64_t r = a + b;
                st.regs[ins.dst] = r;
                st.cf = (r < a) ? 1U : 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = ((msb64(a) == msb64(b)) && (msb64(r) != msb64(a))) ? 1U : 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_ADD_IMM: {
                const uint64_t a = st.regs[ins.dst];
                const uint64_t b = ins.imm;
                const uint64_t r = a + b;
                st.regs[ins.dst] = r;
                st.cf = (r < a) ? 1U : 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = ((msb64(a) == msb64(b)) && (msb64(r) != msb64(a))) ? 1U : 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_INC: {
                const uint64_t a = st.regs[ins.dst];
                const uint64_t r = a + 1ULL;
                st.regs[ins.dst] = r;
                /* x86-64 INC preserves CF! */
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = ((msb64(a) == 0U) && (msb64(r) == 1U)) ? 1U : 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_SUB: {
                const uint64_t a = st.regs[ins.dst];
                const uint64_t b = st.regs[ins.src];
                const uint64_t r = a - b;
                st.regs[ins.dst] = r;
                st.cf = (a < b) ? 1U : 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = ((msb64(a) != msb64(b)) && (msb64(r) != msb64(a))) ? 1U : 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_SUB_IMM: {
                const uint64_t a = st.regs[ins.dst];
                const uint64_t b = ins.imm;
                const uint64_t r = a - b;
                st.regs[ins.dst] = r;
                st.cf = (a < b) ? 1U : 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = ((msb64(a) != msb64(b)) && (msb64(r) != msb64(a))) ? 1U : 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_CMP: {
                const uint64_t a = st.regs[ins.dst];
                const uint64_t b = st.regs[ins.src];
                const uint64_t r = a - b;
                st.cf = (a < b) ? 1U : 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = ((msb64(a) != msb64(b)) && (msb64(r) != msb64(a))) ? 1U : 0U;
                break;
            }
            case SFC_OP_CMOVB:
                if (st.cf != 0U) {
                    st.regs[ins.dst] = st.regs[ins.src];
                }
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            case SFC_OP_CMOVA:
                if (st.cf == 0U && st.zf == 0U) {
                    st.regs[ins.dst] = st.regs[ins.src];
                }
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            case SFC_OP_CMOVL:
                if (st.sf != st.of) {
                    st.regs[ins.dst] = st.regs[ins.src];
                }
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            case SFC_OP_CMOVG:
                if (st.zf == 0U && st.sf == st.of) {
                    st.regs[ins.dst] = st.regs[ins.src];
                }
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            case SFC_OP_XOR: {
                const uint64_t r = st.regs[ins.dst] ^ st.regs[ins.src];
                st.regs[ins.dst] = r;
                st.cf = 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_AND: {
                const uint64_t r = st.regs[ins.dst] & st.regs[ins.src];
                st.regs[ins.dst] = r;
                st.cf = 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            case SFC_OP_OR: {
                const uint64_t r = st.regs[ins.dst] | st.regs[ins.src];
                st.regs[ins.dst] = r;
                st.cf = 0U;
                st.zf = (r == 0ULL) ? 1U : 0U;
                st.sf = msb64(r);
                st.of = 0U;
                cmask = static_cast<uint16_t>(cmask | (1U << ins.dst));
                break;
            }
            default:
                return -3;
        }
    }
    *out_state = st;
    *out_clobber_mask = cmask;
    return 0;
}

SFC_API int32_t sfc_eval_x86_blocks_and_abi_scalar(
    const uint64_t* rax_in,
    const uint64_t* rcx_in,
    const uint64_t* rsp_in,
    const uint16_t* clobber_masks,
    const uint8_t*  is_win64,
    size_t          n_blocks,
    uint64_t*       out_umin,
    uint8_t*        out_abi_ok,
    uint64_t*       out_fail_count
) {
    if (out_fail_count == nullptr) {
        return -1;
    }
    if (n_blocks > 0U &&
        (rax_in == nullptr || rcx_in == nullptr || rsp_in == nullptr ||
         clobber_masks == nullptr || is_win64 == nullptr)) {
        return -1;
    }
    uint64_t fails = 0ULL;
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (size_t i = 0U; i < n_blocks; ++i) {
        const uint64_t umin_val = (rax_in[i] < rcx_in[i]) ? rax_in[i] : rcx_in[i];
        if (out_umin != nullptr) {
            out_umin[i] = umin_val;
        }
        const uint16_t cs_mask = (is_win64[i] != 0U)
            ? static_cast<uint16_t>(SFC_WIN64_CALLEE_SAVED_MASK)
            : static_cast<uint16_t>(SFC_SYSV_CALLEE_SAVED_MASK);
        const bool reg_ok = ((clobber_masks[i] & cs_mask) == 0U);
        const bool rsp_ok = ((rsp_in[i] & 0xFULL) == 0ULL);
        const uint8_t ok  = (reg_ok && rsp_ok) ? 1U : 0U;
        if (out_abi_ok != nullptr) {
            out_abi_ok[i] = ok;
        }
        fails += static_cast<uint64_t>(1U - ok);
    }
    *out_fail_count = fails;
    return (fails == 0ULL) ? 1 : 0;
}

SFC_API int32_t sfc_eval_x86_blocks_and_abi_avx512(
    const uint64_t* rax_in,
    const uint64_t* rcx_in,
    const uint64_t* rsp_in,
    const uint16_t* clobber_masks,
    const uint8_t*  is_win64,
    size_t          n_blocks,
    uint64_t*       out_umin,
    uint8_t*        out_abi_ok,
    uint64_t*       out_fail_count
) {
    if (out_fail_count == nullptr) {
        return -1;
    }
    if (n_blocks > 0U &&
        (rax_in == nullptr || rcx_in == nullptr || rsp_in == nullptr ||
         clobber_masks == nullptr || is_win64 == nullptr)) {
        return -1;
    }
#if defined(__AVX512F__)
    if (sfc_has_avx512f() != 0) {
        const __m512i zero = _mm512_setzero_si512();
        const __m512i mask16 = _mm512_set1_epi64(0xFULL);
        const __m512i v_sysv_cs = _mm512_set1_epi64(static_cast<long long>(SFC_SYSV_CALLEE_SAVED_MASK));
        const __m512i v_win64_cs = _mm512_set1_epi64(static_cast<long long>(SFC_WIN64_CALLEE_SAVED_MASK));
        uint64_t fails = 0ULL;
        size_t i = 0U;
        for (; i + 8U <= n_blocks; i += 8U) {
            const __m512i vrax = _mm512_loadu_si512(rax_in + i);
            const __m512i vrcx = _mm512_loadu_si512(rcx_in + i);
            const __m512i vrsp = _mm512_loadu_si512(rsp_in + i);
            const __mmask8 lt_mask = _mm512_cmplt_epu64_mask(vrax, vrcx);
            const __m512i vumin = _mm512_mask_mov_epi64(vrcx, lt_mask, vrax);
            if (out_umin != nullptr) {
                _mm512_storeu_si512(out_umin + i, vumin);
            }
            const __m512i rsp_low = _mm512_and_si512(vrsp, mask16);
            const __mmask8 rsp_ok_mask = _mm512_cmpeq_epu64_mask(rsp_low, zero);
            const __m128i clob_w = _mm_loadu_si128(reinterpret_cast<const __m128i*>(clobber_masks + i));
            const __m512i v_clob = _mm512_cvtepu16_epi64(clob_w);
            const __m128i w64_b  = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(is_win64 + i));
            const __mmask8 w64_m = _mm512_cmpneq_epu64_mask(_mm512_cvtepu8_epi64(w64_b), zero);
            const __m512i v_cs   = _mm512_mask_mov_epi64(v_sysv_cs, w64_m, v_win64_cs);
            const __mmask8 reg_ok_mask = _mm512_cmpeq_epu64_mask(_mm512_and_si512(v_clob, v_cs), zero);
            const uint8_t ok_mask = static_cast<uint8_t>(rsp_ok_mask & reg_ok_mask);
            const uint8_t fail_mask = static_cast<uint8_t>(~ok_mask);
            fails += static_cast<uint64_t>(popcount_u8(fail_mask));
            if (out_abi_ok != nullptr) {
                store_mask8_bytes(out_abi_ok + i, ok_mask);
            }
        }
        for (; i < n_blocks; ++i) {
            const uint64_t umin_val = (rax_in[i] < rcx_in[i]) ? rax_in[i] : rcx_in[i];
            if (out_umin != nullptr) {
                out_umin[i] = umin_val;
            }
            const uint16_t cs_mask = (is_win64[i] != 0U)
                ? static_cast<uint16_t>(SFC_WIN64_CALLEE_SAVED_MASK)
                : static_cast<uint16_t>(SFC_SYSV_CALLEE_SAVED_MASK);
            const uint8_t ok =
                (((clobber_masks[i] & cs_mask) == 0U) && ((rsp_in[i] & 0xFULL) == 0ULL)) ? 1U : 0U;
            if (out_abi_ok != nullptr) {
                out_abi_ok[i] = ok;
            }
            fails += static_cast<uint64_t>(1U - ok);
        }
        *out_fail_count = fails;
        return (fails == 0ULL) ? 1 : 0;
    }
#endif
    return sfc_eval_x86_blocks_and_abi_scalar(
        rax_in, rcx_in, rsp_in, clobber_masks, is_win64,
        n_blocks, out_umin, out_abi_ok, out_fail_count
    );
}

SFC_API void sfc_sha256_canonical(const uint8_t* data, size_t len, char out_hex[65]) {
    if (out_hex == nullptr) {
        return;
    }
    uint32_t h[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U,
    };
    size_t pos = 0U;
    while (pos + 64U <= len) {
        sha256_compress(h, data + pos);
        pos += 64U;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const size_t rem = len - pos;
    if (rem > 0U && data != nullptr) {
        std::memcpy(tail, data + pos, rem);
    }
    tail[rem] = 0x80U;
    const size_t pad_blocks = (rem < 56U) ? 1U : 2U;
    const size_t len_off = pad_blocks * 64U - 8U;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[len_off + static_cast<size_t>(i)] =
            static_cast<uint8_t>((bit_len >> (56U - static_cast<unsigned>(i) * 8U)) & 0xFFU);
    }
    sha256_compress(h, tail);
    if (pad_blocks == 2U) {
        sha256_compress(h, tail + 64U);
    }
    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int nib = 0; nib < 8; ++nib) {
            out_hex[i * 8 + nib] = kHex[(h[i] >> (28U - static_cast<unsigned>(nib) * 4U)) & 0xFU];
        }
    }
    out_hex[64] = '\0';
}

}  // extern "C"
