import SafeFFICert

/-!
# SafeFFICert — Complete 78-Theorem Axiom Audit (`VerifyAxioms.lean`)

Prints kernel axioms for every theorem across all 6 Pure-`Init` Lean 4.37.0 modules.
Expected invariant: every theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}`
(0 `Classical.choice` across the constructive `SF1`/layout/refinement/lifetime core;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
-/

-- Module 1: SafeFFICert.ABICoreIR (7)
#print axioms SafeFFICert.abiType_align_pos
#print axioms SafeFFICert.abiType_align_dvd_size
#print axioms SafeFFICert.witness_u8u64_natural_layout
#print axioms SafeFFICert.witness_vistaFacetAccum_layout
#print axioms SafeFFICert.witness_dgDerivedAtom_layout
#print axioms SafeFFICert.witness_disjoint_slices_inhabited
#print axioms SafeFFICert.witness_partial_borrow_inhabited

-- Module 2: SafeFFICert.WrapperSoundness (22)
#print axioms SafeFFICert.alignUp_pos
#print axioms SafeFFICert.alignUp_ge
#print axioms SafeFFICert.alignUp_lt
#print axioms SafeFFICert.alignUp_dvd
#print axioms SafeFFICert.alignUp_exact_of_dvd
#print axioms SafeFFICert.alignUp_exact_iff
#print axioms SafeFFICert.alignUp_idempotent
#print axioms SafeFFICert.alignUp_mono
#print axioms SafeFFICert.layoutFieldsAux_align_ge
#print axioms SafeFFICert.layoutStruct_align_pos
#print axioms SafeFFICert.layoutStruct_align_dvd_size
#print axioms SafeFFICert.layoutFieldsAux_geometry_eq
#print axioms SafeFFICert.sf1_layout_bijection
#print axioms SafeFFICert.sf1_bool_niche_iff
#print axioms SafeFFICert.sf1_slice64_nowrap_iff_bv
#print axioms SafeFFICert.sf1_slice64_disjointBool_iff
#print axioms SafeFFICert.sf1_slice64_disjoint_no_shared_addr
#print axioms SafeFFICert.sf1_wrapper_contract_sound
#print axioms SafeFFICert.bug1a_packed_vs_natural_refutation
#print axioms SafeFFICert.bug1b_invalid_bool_niche_refutation
#print axioms SafeFFICert.bug1b_overlapping_mut_slices_refutation
#print axioms SafeFFICert.bug1b_u64_wraparound_refutation

-- Module 3: SafeFFICert.R2C2Refinement (13)
#print axioms SafeFFICert.sf2_sext_toInt
#print axioms SafeFFICert.sf2_zext_toNat
#print axioms SafeFFICert.sf2_sext_eq_zext_iff_msb_false
#print axioms SafeFFICert.sf2_guarded_add_nsw_sound
#print axioms SafeFFICert.sf2_guarded_sub_nsw_sound
#print axioms SafeFFICert.sf2_guarded_uadd_nuw_sound
#print axioms SafeFFICert.sf2_guarded_shl_sound
#print axioms SafeFFICert.sf2_guarded_sdiv_no_ub
#print axioms SafeFFICert.sf2_behRefines_refl
#print axioms SafeFFICert.sf2_behRefines_trans
#print axioms SafeFFICert.sf2_absValRefines_trans
#print axioms SafeFFICert.bug2a_signed_unsigned_cast_refutation
#print axioms SafeFFICert.bug2b_unguarded_nsw_overflow_refutation

-- Module 4: SafeFFICert.PartialBorrows (14)
#print axioms SafeFFICert.sf3_borrowsCompatibleBool_iff
#print axioms SafeFFICert.sf3_viewSubsetBool_iff
#print axioms SafeFFICert.sf3_borrowsCompatible_symm
#print axioms SafeFFICert.sf3_shared_borrows_always_compatible
#print axioms SafeFFICert.sf3_mut_disjoint_no_shared_field
#print axioms SafeFFICert.sf3_viewSubset_iff_bit
#print axioms SafeFFICert.sf3_viewSubset_refl
#print axioms SafeFFICert.sf3_viewSubset_trans
#print axioms SafeFFICert.sf3_viewSubset_preserves_disjoint
#print axioms SafeFFICert.sf3_callee_view_containment_sound
#print axioms SafeFFICert.sf3_lifetime_outlives_refl
#print axioms SafeFFICert.sf3_lifetime_outlives_trans
#print axioms SafeFFICert.bug3a_overlapping_mut_borrow_refutation
#print axioms SafeFFICert.bug3b_view_escape_sibling_collision_refutation

-- Module 5: SafeFFICert.SailX86ABI (14)
#print axioms SafeFFICert.sf4_evalX86Block_append
#print axioms SafeFFICert.sf4_cmp_cf_eq_ult
#print axioms SafeFFICert.sf4_branchless_umin_equiv
#print axioms SafeFFICert.sf4_branchless_umax_equiv
#print axioms SafeFFICert.sf4_branchless_select_equiv
#print axioms SafeFFICert.sf4_xor_self_zero_flags
#print axioms SafeFFICert.sf4_abiClobberSafeBool_iff
#print axioms SafeFFICert.sf4_win64_safe_implies_sysv_safe
#print axioms SafeFFICert.sf4_block_preserves_unwritten_regs
#print axioms SafeFFICert.sf4_abi_safe_preserves_callee_saved
#print axioms SafeFFICert.sf4_stack_align16_sub_add
#print axioms SafeFFICert.bug4a_add_vs_inc_cf_refutation
#print axioms SafeFFICert.bug4b_sysv_on_win64_rsi_rdi_clobber_refutation
#print axioms SafeFFICert.stack_misaligned_8b_refutation

-- Module 6: SafeFFICert.GoldenAndChallenge (8)
#print axioms SafeFFICert.golden_dgReceipt_layout
#print axioms SafeFFICert.golden_mixedAlign_layout
#print axioms SafeFFICert.golden_branchless_umin_clobber_win64_safe
#print axioms SafeFFICert.golden_branchless_umax_clobber_win64_safe
#print axioms SafeFFICert.golden_branchless_select_clobber_win64_safe
#print axioms SafeFFICert.golden_r2c2_safe_pos_add
#print axioms SafeFFICert.golden_partial_borrow_contained_safe
#print axioms SafeFFICert.golden_slice_adjacent_disjoint
