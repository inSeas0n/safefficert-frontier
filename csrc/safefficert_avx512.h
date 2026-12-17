#ifndef SAFEFFICERT_AVX512_H
#define SAFEFFICERT_AVX512_H

#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
#  ifdef SAFEFFICERT_BUILD_DLL
#    define SFC_API __declspec(dllexport)
#  else
#    define SFC_API __declspec(dllimport)
#  endif
#else
#  define SFC_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define SAFEFFICERT_ABI_VERSION 1U

/* Calling convention callee-saved GPR masks (ModR/M indices: RSI=6, RDI=7). */
#define SFC_SYSV_CALLEE_SAVED_MASK  0xF038U
#define SFC_WIN64_CALLEE_SAVED_MASK 0xF0F8U

/* Straight-line x86-64 opcodes matching Lean SafeFFICert.X86Instr 1:1. */
#define SFC_OP_MOV     0U
#define SFC_OP_MOV_IMM 1U
#define SFC_OP_ADD     2U
#define SFC_OP_ADD_IMM 3U
#define SFC_OP_INC     4U
#define SFC_OP_SUB     5U
#define SFC_OP_SUB_IMM 6U
#define SFC_OP_CMP     7U
#define SFC_OP_CMOVB   8U
#define SFC_OP_CMOVA   9U
#define SFC_OP_CMOVL   10U
#define SFC_OP_CMOVG   11U
#define SFC_OP_XOR     12U
#define SFC_OP_AND     13U
#define SFC_OP_OR      14U

typedef struct SfcX86Instr {
    uint32_t opcode;
    uint32_t dst;
    uint32_t src;
    uint32_t _pad;
    uint64_t imm;
} SfcX86Instr;

typedef struct SfcX86State {
    uint64_t regs[16];
    uint8_t  cf;
    uint8_t  zf;
    uint8_t  sf;
    uint8_t  of;
    uint8_t  _pad[4];
} SfcX86State;

#ifdef __cplusplus
static_assert(sizeof(SfcX86Instr) == 24, "SfcX86Instr must be exactly 24 bytes");
static_assert(sizeof(SfcX86State) == 136, "SfcX86State must be exactly 136 bytes");
#endif

/* Metadata & CPUID telemetry */
SFC_API uint32_t sfc_abi_version(void);
SFC_API int32_t  sfc_has_avx512f(void);
SFC_API size_t   sfc_sizeof_x86_instr(void);
SFC_API size_t   sfc_sizeof_x86_state(void);

/* SF1: Exact natural / packed C-ABI struct layout calculator */
SFC_API int32_t sfc_compute_struct_layout(
    const uint32_t* field_sizes,
    const uint32_t* field_aligns,
    uint32_t        n_fields,
    int32_t         packed,
    uint64_t*       out_offsets,
    uint64_t*       out_size,
    uint64_t*       out_align
);

/* SF1: Batch C <-> Rust/Python ABI field-parity verifier (AVX-512F + Scalar) */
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
);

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
);

/* SF1: Batch 64-bit unsigned no-wrap + disjoint slice-interval scanner (AVX-512F + Scalar) */
SFC_API int32_t sfc_scan_slice_overlaps_avx512(
    const uint64_t* base1,
    const uint64_t* len1,
    const uint64_t* base2,
    const uint64_t* len2,
    size_t          n_pairs,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
);

SFC_API int32_t sfc_scan_slice_overlaps_scalar(
    const uint64_t* base1,
    const uint64_t* len1,
    const uint64_t* base2,
    const uint64_t* len2,
    size_t          n_pairs,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
);

/* SF3: Batch view-typed partial-borrow & callee view-containment checker (AVX-512F + Scalar) */
SFC_API int32_t sfc_check_partial_borrows_avx512(
    const uint8_t*  m1_mut,
    const uint64_t* v1,
    const uint8_t*  m2_mut,
    const uint64_t* v2,
    const uint64_t* access,
    size_t          n_queries,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
);

SFC_API int32_t sfc_check_partial_borrows_scalar(
    const uint8_t*  m1_mut,
    const uint64_t* v1,
    const uint8_t*  m2_mut,
    const uint64_t* v2,
    const uint64_t* access,
    size_t          n_queries,
    uint8_t*        out_safe,
    uint64_t*       out_fail_count
);

/* SF4: Exact straight-line x86-64 block evaluator & clobber mask computation */
SFC_API int32_t sfc_eval_x86_block(
    const SfcX86State* init_state,
    const SfcX86Instr* instrs,
    size_t             n_instrs,
    SfcX86State*       out_state,
    uint16_t*          out_clobber_mask
);

/* SF4: Batch branchless umin + Win64/SysV ABI + 16 B stack alignment verifier (AVX-512F + Scalar) */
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
);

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
);

/* Deterministic FIPS 180-4 SHA-256 hex digest */
SFC_API void sfc_sha256_canonical(const uint8_t* data, size_t len, char out_hex[65]);

#ifdef __cplusplus
}
#endif

#endif /* SAFEFFICERT_AVX512_H */
