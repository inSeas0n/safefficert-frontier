import SafeFFICert.ABICoreIR

/-!
# SafeFFICert.R2C2Refinement — Law `SF2` (`R2C2` LLVM-IR Abstract-Value Refinement)

Proves:
- Exact abstract-value embeddings `sext32To64` (signed `int32_t`) and `zext32To64` (unsigned `u32`).
- `sext32To64 x = zext32To64 x ↔ x.msb = false`.
- Guarded `nsw` signed addition and subtraction refinement:
  under `INT32_MIN ≤ a.toInt ± b.toInt ≤ INT32_MAX`, `sext32To64 (a ± b) = sext32To64 a ± sext32To64 b`.
- Guarded `nuw` unsigned addition refinement:
  under `a.toNat + b.toNat < 2^32`, `zext32To64 (a + b) = zext32To64 a + zext32To64 b`.
- Guarded shift-count (`sh < 32`) and signed-division (`b ≠ 0 ∧ ¬(a = INT32_MIN ∧ b = -1)`) soundness.
- Reflexivity and transitivity of `R2C2` behavioral refinement chains (`Beh_R ⊆ Beh_C`).
- Kernel-checked counterexamples for `BUG2a` (`0x80000000` sign/unsigned flip) and `BUG2b`
  (`INT32_MAX + 1` and `2147483647 + 1608515583` unguarded `nsw` overflow).
-/

namespace SafeFFICert

/-- Signed 32-to-64-bit abstract-value embedding (`sext i32 to i64`). -/
def sext32To64 (x : BitVec 32) : BitVec 64 :=
  x.signExtend 64

/-- Unsigned 32-to-64-bit abstract-value embedding (`zext i32 to i64`). -/
def zext32To64 (x : BitVec 32) : BitVec 64 :=
  x.zeroExtend 64

/-- Exact `INT32_MIN` (`-2^31`). -/
def int32Min : Int := -2147483648

/-- Exact `INT32_MAX` (`2^31 - 1`). -/
def int32Max : Int := 2147483647

/-- Precondition guard excluding signed 32-bit addition overflow (`nsw`). -/
def addNoSignedWrap (a b : BitVec 32) : Prop :=
  int32Min ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ int32Max

/-- Precondition guard excluding signed 32-bit subtraction overflow (`nsw`). -/
def subNoSignedWrap (a b : BitVec 32) : Prop :=
  int32Min ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt ≤ int32Max

/-- Precondition guard excluding unsigned 32-bit addition wrap (`nuw`). -/
def addNoUnsignedWrap (a b : BitVec 32) : Prop :=
  a.toNat + b.toNat < 4294967296

/-- Precondition guard excluding shift-count UB (`0 ≤ sh < 32`). -/
def shiftCountInBounds (sh : BitVec 32) : Prop :=
  sh.toNat < 32

/-- Precondition guard excluding signed 32-bit division UB (`b = 0` or `INT32_MIN / -1`). -/
def sdivNoUB (a b : BitVec 32) : Prop :=
  b ≠ 0#32 ∧ ¬ (a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32)

/-- `R2C2` behavioral refinement: every target Rust behavior is permitted by source C (`Beh_R ⊆ Beh_C`). -/
def BehRefines {α β : Type} (behR behC : α → β → Prop) : Prop :=
  ∀ x y, behR x y → behC x y

/-- Abstract-value relation lifted across `R2C2` translation steps. -/
def AbsValRefines {α β γ : Type} (R : β → γ → Prop) (fC : α → Option β) (fR : α → Option γ) : Prop :=
  ∀ x vR, fR x = some vR → ∃ vC, fC x = some vC ∧ R vC vR

/-! ## `SF2` Core Refinement Theorems -/

theorem sf2_sext_toInt (x : BitVec 32) :
    (sext32To64 x).toInt = x.toInt := by
  unfold sext32To64
  rw [BitVec.toInt_signExtend]
  have hmin : min 64 32 = 32 := rfl
  rw [hmin]
  have h1 : -((2 : Int) ^ 31) ≤ x.toInt := x.le_toInt
  have h2 : x.toInt < (2 : Int) ^ 31 := x.toInt_lt
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem sf2_zext_toNat (x : BitVec 32) :
    (zext32To64 x).toNat = x.toNat := by
  unfold zext32To64 BitVec.zeroExtend
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

theorem sf2_sext_eq_zext_iff_msb_false (x : BitVec 32) :
    sext32To64 x = zext32To64 x ↔ x.msb = false := by
  constructor
  · intro heq
    have hmsb64 : (sext32To64 x).msb = (zext32To64 x).msb := congrArg BitVec.msb heq
    have h1 : (sext32To64 x).msb = x.msb := by
      unfold sext32To64
      rw [BitVec.msb_signExtend]
      rfl
    have h2 : (zext32To64 x).msb = false := by
      rw [BitVec.msb_eq_decide, sf2_zext_toNat]
      have hlt : x.toNat < 2 ^ 63 := Nat.lt_trans x.isLt (by decide)
      exact decide_eq_false (Nat.not_le_of_gt hlt)
    rw [h1, h2] at hmsb64
    exact hmsb64
  · intro hmsb
    unfold sext32To64 zext32To64 BitVec.zeroExtend
    exact BitVec.signExtend_eq_setWidth_of_msb_false hmsb

private theorem bv32_toInt_add_of_nsw (a b : BitVec 32) (h : addNoSignedWrap a b) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  rcases h with ⟨hlo, hhi⟩
  unfold int32Min at hlo
  unfold int32Max at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_toInt_sub_of_nsw (a b : BitVec 32) (h : subNoSignedWrap a b) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  rcases h with ⟨hlo, hhi⟩
  unfold int32Min at hlo
  unfold int32Max at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_toInt_add_of_range (x y : BitVec 64)
    (hlo : int32Min ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt ≤ int32Max) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  unfold int32Min at hlo
  unfold int32Max at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_toInt_sub_of_range (x y : BitVec 64)
    (hlo : int32Min ≤ x.toInt - y.toInt) (hhi : x.toInt - y.toInt ≤ int32Max) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  unfold int32Min at hlo
  unfold int32Max at hhi
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `SF2` Guarded `nsw` Addition Refinement: no-overflow guard implies exact 64-bit `SignExt` parity. -/
theorem sf2_guarded_add_nsw_sound (a b : BitVec 32) (h : addNoSignedWrap a b) :
    sext32To64 (a + b) = sext32To64 a + sext32To64 b := by
  apply BitVec.eq_of_toInt_eq
  rw [sf2_sext_toInt (a + b), bv32_toInt_add_of_nsw a b h]
  have hlo : int32Min ≤ (sext32To64 a).toInt + (sext32To64 b).toInt := by
    rw [sf2_sext_toInt, sf2_sext_toInt]; exact h.1
  have hhi : (sext32To64 a).toInt + (sext32To64 b).toInt ≤ int32Max := by
    rw [sf2_sext_toInt, sf2_sext_toInt]; exact h.2
  rw [bv64_toInt_add_of_range (sext32To64 a) (sext32To64 b) hlo hhi,
      sf2_sext_toInt, sf2_sext_toInt]

/-- `SF2` Guarded `nsw` Subtraction Refinement. -/
theorem sf2_guarded_sub_nsw_sound (a b : BitVec 32) (h : subNoSignedWrap a b) :
    sext32To64 (a - b) = sext32To64 a - sext32To64 b := by
  apply BitVec.eq_of_toInt_eq
  rw [sf2_sext_toInt (a - b), bv32_toInt_sub_of_nsw a b h]
  have hlo : int32Min ≤ (sext32To64 a).toInt - (sext32To64 b).toInt := by
    rw [sf2_sext_toInt, sf2_sext_toInt]; exact h.1
  have hhi : (sext32To64 a).toInt - (sext32To64 b).toInt ≤ int32Max := by
    rw [sf2_sext_toInt, sf2_sext_toInt]; exact h.2
  rw [bv64_toInt_sub_of_range (sext32To64 a) (sext32To64 b) hlo hhi,
      sf2_sext_toInt, sf2_sext_toInt]

/-- `SF2` Guarded `nuw` Unsigned Addition Refinement. -/
theorem sf2_guarded_uadd_nuw_sound (a b : BitVec 32) (h : addNoUnsignedWrap a b) :
    zext32To64 (a + b) = zext32To64 a + zext32To64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [sf2_zext_toNat (a + b), BitVec.toNat_add, BitVec.toNat_add,
      sf2_zext_toNat a, sf2_zext_toNat b]
  unfold addNoUnsignedWrap at h
  have h32 : a.toNat + b.toNat < 2 ^ 32 := h
  have h64 : a.toNat + b.toNat < 2 ^ 64 := Nat.lt_trans h32 (by decide)
  rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]

/-- `SF2` Guarded Left-Shift Refinement: shift count `< 32` prevents C UB and preserves mask parity. -/
theorem sf2_guarded_shl_sound (a sh : BitVec 32) (h : shiftCountInBounds sh) :
    (a <<< sh.toNat) = (a <<< (sh.toNat % 32)) := by
  unfold shiftCountInBounds at h
  rw [Nat.mod_eq_of_lt h]

/-- `SF2` Guarded Signed Division Soundness: excludes divisor `0` and `INT32_MIN / -1` overflow. -/
theorem sf2_guarded_sdiv_no_ub (a b : BitVec 32) (h : sdivNoUB a b) :
    b.toInt ≠ 0 ∧ int32Min ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt ≤ int32Max := by
  rcases h with ⟨hb0, hmin_neg1⟩
  have hbInt : b.toInt ≠ 0 := by
    intro hz
    apply hb0
    apply BitVec.eq_of_toInt_eq
    simpa using hz
  have haLo : (-2147483648 : Int) ≤ a.toInt := by
    have h1 := a.le_toInt; omega
  have haHi : a.toInt ≤ (2147483647 : Int) := by
    have h2 := a.toInt_lt; omega
  have hnotBoth : ¬ (a.toInt = -2147483648 ∧ b.toInt = -1) := by
    rintro ⟨ha, hb⟩
    apply hmin_neg1
    constructor
    · apply BitVec.eq_of_toInt_eq; exact ha
    · apply BitVec.eq_of_toInt_eq; exact hb
  refine ⟨hbInt, ?_, ?_⟩
  · unfold int32Min
    have hnat : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by
      rw [Int.natAbs_tdiv]
      exact Nat.div_le_self a.toInt.natAbs b.toInt.natAbs
    omega
  · unfold int32Max
    by_cases hb1 : b.toInt = -1
    · have haNe : a.toInt ≠ -2147483648 := fun ha => hnotBoth ⟨ha, hb1⟩
      rw [hb1, Int.tdiv_neg, Int.tdiv_one]
      omega
    · by_cases hpos : 0 < b.toInt
      · by_cases hb_one : b.toInt = 1
        · rw [hb_one, Int.tdiv_one]; omega
        · have hge2 : b.toInt.natAbs ≥ 2 := by omega
          have hnat : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs / 2 := by
            rw [Int.natAbs_tdiv]
            exact Nat.div_le_div_left hge2 (by decide)
          omega
      · have hge2 : b.toInt.natAbs ≥ 2 := by omega
        have hnat : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs / 2 := by
          rw [Int.natAbs_tdiv]
          exact Nat.div_le_div_left hge2 (by decide)
        omega

/-- `SF2` Reflexivity of `R2C2` behavioral refinement. -/
theorem sf2_behRefines_refl {α β : Type} (beh : α → β → Prop) :
    BehRefines beh beh :=
  fun _ _ h => h

/-- `SF2` Transitive Composition of `R2C2` refinement chains (`Beh_3 ⊆ Beh_2 ⊆ Beh_1`). -/
theorem sf2_behRefines_trans {α β : Type} {b1 b2 b3 : α → β → Prop}
    (h12 : BehRefines b1 b2) (h23 : BehRefines b2 b3) :
    BehRefines b1 b3 :=
  fun x y h => h23 x y (h12 x y h)

/-- `SF2` Transitive composition of abstract-value refinement steps. -/
theorem sf2_absValRefines_trans {α β γ δ : Type}
    {R1 : β → γ → Prop} {R2 : γ → δ → Prop}
    {f1 : α → Option β} {f2 : α → Option γ} {f3 : α → Option δ}
    (h12 : AbsValRefines R1 f1 f2) (h23 : AbsValRefines R2 f2 f3) :
    AbsValRefines (fun b d => ∃ c, R1 b c ∧ R2 c d) f1 f3 := by
  intro x v3 h3
  rcases h23 x v3 h3 with ⟨v2, h2, hr2⟩
  rcases h12 x v2 h2 with ⟨v1, h1, hr1⟩
  exact ⟨v1, h1, ⟨v2, hr1, hr2⟩⟩

/-! ## Kernel-Checked Counterexamples (`BUG2a` & `BUG2b`) -/

/-- `BUG2a` Counterexample: `x = 0x80000000` flips `sext32To64` vs. `zext32To64`. -/
theorem bug2a_signed_unsigned_cast_refutation :
    sext32To64 0x80000000#32 ≠ zext32To64 0x80000000#32 := by
  decide

/-- `BUG2b` Counterexample: unguarded `INT32_MAX + 1` wraps in 32-bit and breaks `SignExt` refinement. -/
theorem bug2b_unguarded_nsw_overflow_refutation :
    sext32To64 (0x7FFFFFFF#32 + 1#32) ≠ sext32To64 0x7FFFFFFF#32 + sext32To64 1#32 ∧
    sext32To64 (2147483647#32 + 1608515583#32) ≠
      sext32To64 2147483647#32 + sext32To64 1608515583#32 := by
  decide

end SafeFFICert
