import SafeFFICert.ABICoreIR

/-!
# SafeFFICert.WrapperSoundness — Law `SF1` (`Crustify` FFI Layout & Safe Wrapper Soundness)

100% constructive Pure-`Init` proofs (`0 Classical.choice`, `0 Quot.sound`, axioms `<= {propext}`):
- `alignUp` exact lower/upper bounds, divisibility, idempotence, monotonicity, and fixed-point IFF.
- `layoutStruct` positive alignment, alignment divides total `sizeof`, and exact field-level ABI
  bijection across C ↔ Rust/Python `FieldSpec` declarations.
- `Bool` niche validity exact characterization (`{0, 1}`).
- 64-bit pointer-arithmetic no-wrap equivalence with `BitVec 64` unsigned addition (`b ≤ b + n`).
- Disjoint byte slices share zero addresses, and combined safe FFI wrapper contract soundness.
- Kernel-checked refutations of `BUG1a` (packed vs. natural `{u8, u64}` padding drift) and
  `BUG1b` (invalid `Bool` niche `64`, overlapping 16 B mutable slices, and 64-bit wraparound).
-/

namespace SafeFFICert

/-! ## `alignUp` Exact Properties (Zero `Classical.choice`) -/

theorem alignUp_pos (o a : Nat) (ha : 0 < a) :
    alignUp o a = ((o + a - 1) / a) * a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [hne]

theorem alignUp_ge (o a : Nat) (ha : 0 < a) :
    o ≤ alignUp o a := by
  rw [alignUp_pos o a ha]
  have hdiv := Nat.div_add_mod (o + a - 1) a
  have hmod : (o + a - 1) % a ≤ a - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (o + a - 1) ha)
  have hmul : a * ((o + a - 1) / a) = ((o + a - 1) / a) * a := Nat.mul_comm _ _
  have hsum : o + (a - 1) = ((o + a - 1) / a) * a + (o + a - 1) % a := by
    rw [← Nat.add_sub_assoc ha o, ← hmul, hdiv]
  have hle : o + (a - 1) ≤ ((o + a - 1) / a) * a + (a - 1) := by
    rw [hsum]
    exact Nat.add_le_add_left hmod (((o + a - 1) / a) * a)
  exact Nat.le_of_add_le_add_right hle

theorem alignUp_lt (o a : Nat) (ha : 0 < a) :
    alignUp o a < o + a := by
  rw [alignUp_pos o a ha]
  have hdiv := Nat.div_add_mod (o + a - 1) a
  have hmul : ((o + a - 1) / a) * a = a * ((o + a - 1) / a) := Nat.mul_comm _ _
  have hle : ((o + a - 1) / a) * a ≤ o + a - 1 := by
    calc ((o + a - 1) / a) * a
        = a * ((o + a - 1) / a) := hmul
      _ ≤ a * ((o + a - 1) / a) + (o + a - 1) % a := Nat.le_add_right _ _
      _ = o + a - 1 := hdiv
  exact Nat.lt_of_le_of_lt hle (Nat.sub_lt (Nat.add_pos_right o ha) (by decide : 0 < 1))

theorem alignUp_dvd (o a : Nat) (ha : 0 < a) :
    a ∣ alignUp o a := by
  rw [alignUp_pos o a ha]
  exact Nat.dvd_mul_left a ((o + a - 1) / a)

theorem alignUp_exact_of_dvd (o a : Nat) (ha : 0 < a) (hdvd : a ∣ o) :
    alignUp o a = o := by
  rcases hdvd with ⟨k, rfl⟩
  rw [alignUp_pos (a * k) a ha]
  have hsub : a * k + a - 1 = a * k + (a - 1) := Nat.add_sub_assoc ha (a * k)
  rw [hsub, Nat.mul_add_div ha]
  have hlt : (a - 1) / a = 0 := Nat.div_eq_of_lt (Nat.sub_lt ha (by decide : 0 < 1))
  rw [hlt, Nat.add_zero, Nat.mul_comm]

theorem alignUp_exact_iff (o a : Nat) (ha : 0 < a) :
    alignUp o a = o ↔ a ∣ o := by
  constructor
  · intro heq
    rw [← heq]
    exact alignUp_dvd o a ha
  · exact alignUp_exact_of_dvd o a ha

theorem alignUp_idempotent (o a : Nat) (ha : 0 < a) :
    alignUp (alignUp o a) a = alignUp o a :=
  alignUp_exact_of_dvd (alignUp o a) a ha (alignUp_dvd o a ha)

theorem alignUp_mono (o1 o2 a : Nat) (ha : 0 < a) (hle : o1 ≤ o2) :
    alignUp o1 a ≤ alignUp o2 a := by
  rw [alignUp_pos o1 a ha, alignUp_pos o2 a ha]
  have hle' : o1 + a - 1 ≤ o2 + a - 1 := Nat.sub_le_sub_right (Nat.add_le_add_right hle a) 1
  have hdiv : (o1 + a - 1) / a ≤ (o2 + a - 1) / a := Nat.div_le_div_right hle'
  exact Nat.mul_le_mul_right a hdiv

/-! ## `layoutStruct` Alignment, Divisibility & Cross-Boundary Bijection -/

theorem layoutFieldsAux_align_ge (curOff curMax : Nat) (fs : List FieldSpec) :
    curMax ≤ (layoutFieldsAux curOff curMax fs).2.2 := by
  induction fs generalizing curOff curMax with
  | nil => exact Nat.le_refl curMax
  | cons f rest ih =>
      simp only [layoutFieldsAux]
      exact Nat.le_trans (Nat.le_max_left curMax f.ty.byteAlign) (ih _ _)

theorem layoutStruct_align_pos (fs : List FieldSpec) :
    0 < (layoutStruct fs).align := by
  have h := layoutFieldsAux_align_ge 0 1 fs
  unfold layoutStruct
  rcases hEq : layoutFieldsAux 0 1 fs with ⟨_, _, m⟩
  rw [hEq] at h
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) h

theorem layoutStruct_align_dvd_size (fs : List FieldSpec) :
    (layoutStruct fs).align ∣ (layoutStruct fs).size := by
  have hpos := layoutStruct_align_pos fs
  unfold layoutStruct at hpos ⊢
  rcases hEq : layoutFieldsAux 0 1 fs with ⟨_, e, m⟩
  rw [hEq] at hpos
  exact alignUp_dvd e m hpos

/-- Field-level ABI compatibility between a C field and a Rust/Python field. -/
def fieldABIMatch (cField rField : FieldSpec) : Prop :=
  cField.ty.byteSize = rField.ty.byteSize ∧
  cField.ty.byteAlign = rField.ty.byteAlign ∧
  cField.ty.isSigned = rField.ty.isSigned

/-- Pairwise ABI compatibility across two field lists. -/
inductive FieldsABIMatch : List FieldSpec → List FieldSpec → Prop where
  | nil : FieldsABIMatch [] []
  | cons {fc fr : FieldSpec} {rc rr : List FieldSpec} :
      fieldABIMatch fc fr → FieldsABIMatch rc rr → FieldsABIMatch (fc :: rc) (fr :: rr)

/-- Projection of a placed field to its ABI-relevant geometry `(offset, size, align)`. -/
def PlacedField.geometry (pf : PlacedField) : Nat × Nat × Nat :=
  (pf.offset, pf.size, pf.align)

theorem layoutFieldsAux_geometry_eq (curOff curMax : Nat)
    {cFields rFields : List FieldSpec} (h : FieldsABIMatch cFields rFields) :
    ((layoutFieldsAux curOff curMax cFields).1.map PlacedField.geometry =
      (layoutFieldsAux curOff curMax rFields).1.map PlacedField.geometry) ∧
    (layoutFieldsAux curOff curMax cFields).2 =
      (layoutFieldsAux curOff curMax rFields).2 := by
  induction h generalizing curOff curMax with
  | nil => exact ⟨rfl, rfl⟩
  | cons hhead _ ih =>
      rcases hhead with ⟨hsz, hal, _⟩
      simp only [layoutFieldsAux, List.map_cons, PlacedField.geometry]
      rw [hsz, hal]
      rcases ih (alignUp curOff _ + _) (max curMax _) with ⟨hgeom, hpair⟩
      exact ⟨congrArg (List.cons _) hgeom, hpair⟩

/-- `SF1` Layout Bijection: ABI-matching C and Rust/Python structs have identical offsets,
field sizes/alignments, total `sizeof`, and total `alignof`. -/
theorem sf1_layout_bijection {cFields rFields : List FieldSpec}
    (h : FieldsABIMatch cFields rFields) :
    ((layoutStruct cFields).fields.map PlacedField.geometry =
      (layoutStruct rFields).fields.map PlacedField.geometry) ∧
    (layoutStruct cFields).size = (layoutStruct rFields).size ∧
    (layoutStruct cFields).align = (layoutStruct rFields).align := by
  unfold layoutStruct
  rcases layoutFieldsAux_geometry_eq 0 1 h with ⟨hgeom, hpair⟩
  have hend : (layoutFieldsAux 0 1 cFields).2.1 = (layoutFieldsAux 0 1 rFields).2.1 :=
    congrArg Prod.fst hpair
  have halign : (layoutFieldsAux 0 1 cFields).2.2 = (layoutFieldsAux 0 1 rFields).2.2 :=
    congrArg Prod.snd hpair
  dsimp only
  refine ⟨hgeom, ?_, halign⟩
  rw [hend, halign]

/-! ## `Bool` Niche Validity & 64-bit No-Wrap Disjoint Slice Provenance -/

theorem sf1_bool_niche_iff (raw : Nat) :
    ABIType.bool.nicheValid raw = true ↔ raw = 0 ∨ raw = 1 := by
  unfold ABIType.nicheValid
  simp

theorem sf1_slice64_nowrap_iff_bv (b n : BitVec 64) :
    b.toNat + n.toNat < u64Limit ↔ BitVec.ule b (b + n) = true := by
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hn : n.toNat < 2 ^ 64 := n.isLt
  have hadd : (b + n).toNat = (b.toNat + n.toNat) % 2 ^ 64 := BitVec.toNat_add b n
  have hule : BitVec.ule b (b + n) = decide (b.toNat ≤ (b + n).toNat) := rfl
  rw [hule, decide_eq_true_eq, hadd]
  unfold u64Limit
  have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hpow] at hb hn ⊢
  constructor
  · intro hlt
    rw [Nat.mod_eq_of_lt hlt]
    exact Nat.le_add_right b.toNat n.toNat
  · intro hle
    match Nat.lt_or_ge (b.toNat + n.toNat) 18446744073709551616 with
    | Or.inl hlt => exact hlt
    | Or.inr hge =>
        exfalso
        have h1 : b.toNat + n.toNat - 18446744073709551616 < b.toNat := by
          have hlt2 : b.toNat + n.toNat < 18446744073709551616 + b.toNat := by
            rw [Nat.add_comm 18446744073709551616 b.toNat]
            exact Nat.add_lt_add_left hn b.toNat
          exact Nat.sub_lt_left_of_lt_add hge hlt2
        have h1L : b.toNat + n.toNat - 18446744073709551616 < 18446744073709551616 :=
          Nat.lt_trans h1 hb
        have h2 : (b.toNat + n.toNat - 18446744073709551616) + 18446744073709551616 =
            b.toNat + n.toNat := Nat.sub_add_cancel hge
        have hmod : (b.toNat + n.toNat) % 18446744073709551616 =
            b.toNat + n.toNat - 18446744073709551616 := by
          calc (b.toNat + n.toNat) % 18446744073709551616
              = ((b.toNat + n.toNat - 18446744073709551616) + 18446744073709551616) %
                  18446744073709551616 := by rw [h2]
            _ = (b.toNat + n.toNat - 18446744073709551616) % 18446744073709551616 :=
                  Nat.add_mod_right _ _
            _ = b.toNat + n.toNat - 18446744073709551616 := Nat.mod_eq_of_lt h1L
        rw [hmod] at hle
        exact Nat.not_lt_of_ge hle h1

theorem sf1_slice64_disjointBool_iff (s1 s2 : SliceInterval64) :
    s1.disjointBool s2 = true ↔ s1.disjoint s2 := by
  unfold SliceInterval64.disjointBool SliceInterval64.disjoint
  simp

theorem sf1_slice64_disjoint_no_shared_addr (s1 s2 : SliceInterval64)
    (hdisj : s1.disjoint s2) (addr : Nat) :
    ¬ (s1.contains addr ∧ s2.contains addr) := by
  rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  rcases hdisj with h12 | h21
  · exact Nat.not_lt_of_ge (Nat.le_trans h12 h2a) h1b
  · exact Nat.not_lt_of_ge (Nat.le_trans h21 h1a) h2b

/-- Combined `SF1` Safe FFI Wrapper Soundness Contract. -/
theorem sf1_wrapper_contract_sound
    {cFields rFields : List FieldSpec}
    (hLayout : FieldsABIMatch cFields rFields)
    (rawBool : Nat) (hNiche : ABIType.bool.nicheValid rawBool = true)
    (s1 s2 : SliceInterval64)
    (hNoWrap1 : s1.noWrapBool = true)
    (hNoWrap2 : s2.noWrapBool = true)
    (hDisj : s1.disjointBool s2 = true) :
    ((layoutStruct cFields).size = (layoutStruct rFields).size ∧
     (layoutStruct cFields).align = (layoutStruct rFields).align) ∧
    (rawBool = 0 ∨ rawBool = 1) ∧
    (s1.noWrap ∧ s2.noWrap ∧ ∀ addr, ¬ (s1.contains addr ∧ s2.contains addr)) := by
  rcases sf1_layout_bijection hLayout with ⟨_, hsz, hal⟩
  have hbool := (sf1_bool_niche_iff rawBool).mp hNiche
  have hnw1 : s1.noWrap := by
    unfold SliceInterval64.noWrapBool at hNoWrap1
    unfold SliceInterval64.noWrap
    exact of_decide_eq_true hNoWrap1
  have hnw2 : s2.noWrap := by
    unfold SliceInterval64.noWrapBool at hNoWrap2
    unfold SliceInterval64.noWrap
    exact of_decide_eq_true hNoWrap2
  have hd : s1.disjoint s2 := (sf1_slice64_disjointBool_iff s1 s2).mp hDisj
  exact ⟨⟨hsz, hal⟩, hbool, ⟨hnw1, hnw2, sf1_slice64_disjoint_no_shared_addr s1 s2 hd⟩⟩

/-! ## Kernel-Checked Refutations (`BUG1a` & `BUG1b`) -/

/-- `BUG1a` Refutation: packed `{u8, u64}` (`size=9, val_off=1`) diverges from natural C-ABI
(`size=16, val_off=8`). -/
theorem bug1a_packed_vs_natural_refutation :
    (layoutStruct structU8U64).size = 16 ∧
    (layoutStructPacked structU8U64).size = 9 ∧
    (layoutStruct structU8U64).size ≠ (layoutStructPacked structU8U64).size ∧
    ((layoutStruct structU8U64).fields.map PlacedField.offset) ≠
      ((layoutStructPacked structU8U64).fields.map PlacedField.offset) := by
  decide

/-- `BUG1b` Refutation (Niche): raw foreign byte `64` violates Rust `Bool` niche `{0, 1}`. -/
theorem bug1b_invalid_bool_niche_refutation :
    ABIType.bool.nicheValid 64 = false := by
  decide

/-- `BUG1b` Refutation (Aliasing): overlapping 16 B slices `[0x1000, 0x1010)` and `[0x1008, 0x1018)`
collide at concrete byte `0x1008`. -/
theorem bug1b_overlapping_mut_slices_refutation :
    let s1 : SliceInterval64 := { base := 0x1000, len := 16 }
    let s2 : SliceInterval64 := { base := 0x1008, len := 16 }
    s1.contains 0x1008 ∧ s2.contains 0x1008 ∧ ¬ s1.disjoint s2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  intro h
  rcases h with h1 | h2
  · exact Nat.not_le_of_gt (by decide : 0x1008 < 0x1000 + 16) h1
  · exact Nat.not_le_of_gt (by decide : 0x1000 < 0x1008 + 16) h2

/-- `BUG1b` / `ATK-05` Refutation (64-bit pointer arithmetic wraparound). -/
theorem bug1b_u64_wraparound_refutation :
    let s : SliceInterval64 := { base := 0xFFFFFFFFFFFFFFF8, len := 16 }
    ¬ s.noWrap ∧ BitVec.ule (0xFFFFFFFFFFFFFFF8#64) (0xFFFFFFFFFFFFFFF8#64 + 16#64) = false := by
  refine ⟨?_, by decide⟩
  intro h
  unfold SliceInterval64.noWrap u64Limit at h
  exact Nat.not_lt_of_ge (by decide : 18446744073709551616 ≤ 0xFFFFFFFFFFFFFFF8 + 16) h

end SafeFFICert
