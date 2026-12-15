import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalFour
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalGeometric
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalTaylor

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInverse
open Filter MeasureTheory
open LocalUniformity (archimedeanTwist conjugate)
open LocalUniformity.EquivalentCriteriaSpec
open scoped BigOperators Topology

namespace OrdinaryV89.LocalFour

private theorem induced_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero (Nat.lcm 2 q)] (n : ℕ) :
    LocalUniformity.characterSequence (χ.changeLevel (Nat.dvd_lcm_right 2 q)) n =
      if 2 ∣ n then 0 else LocalUniformity.characterSequence χ n := by
  have hunit : IsUnit (n : ZMod (Nat.lcm 2 q)) ↔ ¬ 2 ∣ n ∧ IsUnit (n : ZMod q) := by
    simp only [ZMod.isUnit_iff_coprime]
    have htwo : n.Coprime 2 ↔ ¬ 2 ∣ n := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    constructor
    · intro h
      exact ⟨htwo.mp (h.coprime_dvd_right (Nat.dvd_lcm_left 2 q)),
        h.coprime_dvd_right (Nat.dvd_lcm_right 2 q)⟩
    · rintro ⟨hn, hq⟩
      exact ((Nat.coprime_mul_iff_right).2 ⟨htwo.mpr hn, hq⟩).coprime_dvd_right
        (Nat.lcm_dvd (Nat.dvd_mul_right 2 q) (Nat.dvd_mul_left q 2))
  by_cases hn : 2 ∣ n
  · rw [ite_eq_left hn]
    exact MulChar.map_nonunit _ (fun hu => (hunit.mp hu).1 hn)
  rw [ite_eq_right hn]
  by_cases hq : IsUnit (n : ZMod q)
  · have hc := Nat.isCoprime_iff_coprime.mpr
      ((ZMod.isUnit_iff_coprime n (Nat.lcm 2 q)).mp (hunit.mpr ⟨hn, hq⟩))
    simpa [LocalUniformity.characterSequence] using χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_right 2 q) hc
  · exact (MulChar.map_nonunit _ (fun hu => hq (hunit.mp hu).2)).trans
      (MulChar.map_nonunit _ hq).symm

private theorem induced_twist_magnitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero (Nat.lcm 2 q)] (τ : ℝ) (f : ArithmeticSequence) (X : ℝ) :
    twistMagnitude (χ.changeLevel (Nat.dvd_lcm_right 2 q)) τ f X =
      ‖(∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ¬ 2 ∣ n),
        f n * conjugate (LocalUniformity.characterSequence χ n) * archimedeanTwist (-τ) n) / (X : ℂ)‖ := by
  unfold twistMagnitude LocalUniformity.LongProductSpec.dyadicMean
  rw [Finset.sum_filter]
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [induced_character]
  by_cases h : 2 ∣ n <;> simp [h, conjugate]

/-- The large fixed-test average would give a twist in one fixed modulus and
height range, contradicting uniform vanishing in that range. -/
theorem fixedTests_conditional.{u,v}
    (originalTwist : LocalInverseSpec.originalTwistStatement.{u,v}) :
    LocalFourSpec.fixedTestsStatement.{u,v} := by
  intro j _ f X H had primitiveOnly hcomplete hvan k hk N M d B F hF
  obtain ⟨hf, hmul, hX, hH, hwindow⟩ := had
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hwindow] with m hm
    have hden := mul_pos (hm.1.trans_le hm.2) hm.1
    exact ha.trans_le (div_nonneg
      (integral_nonneg (fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _))) hden.le)
  · intro η hη
    obtain ⟨X₀, H₀, Q, D, C, c, _, _, hQ, _, hC, hc, htwist⟩ :=
      originalTwist B F hF η hη
    have hQ' : (1 : ℝ) ≤ ((2 * Q : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * Q by omega)
    filter_upwards [hwindow, (tendsto_atTop.1 hX) X₀, (tendsto_atTop.1 hH) H₀,
      hvan (2 * Q : ℕ) (max 1 C) hQ' (le_max_left _ _) c hc]
      with m hm hmX hmH hsmall
    by_contra! hlarge
    have hx := hm.1.trans_le hm.2
    obtain ⟨ξ, τ, hξ, _, hτ, hodd, hall⟩ :=
      htwist (X m) (H m) (f m) hmX hmH hm.2 (hf m) (hmul m)
        (by simpa only [mul_assoc] using (le_div_iff₀ (mul_pos hx hm.1)).mp hlarge)
    have hq : (ξ.level : ℕ) ≤ Q := ξ.primitive.symm.trans_le hξ
    have hr : 1 ≤ X m / H m := (le_div_iff₀ hm.1).2 (by simpa using hm.2)
    have ht : |τ| ≤ max 1 C * (X m / H m) ^ j :=
      hτ.trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hr (by omega)) (by positivity) (hC.le.trans (le_max_right _ _)))
    cases primitiveOnly with
    | false =>
        let q := (ξ.level : ℕ)
        have hqpos : 0 < q := ξ.level.pos
        let : NeZero (Nat.lcm 2 q) :=
          ⟨(Nat.lcm_pos (by decide) hqpos).ne'⟩
        have hbound : Nat.lcm 2 q ≤ 2 * Q :=
          (Nat.lcm_le_mul (by decide) hqpos).trans (Nat.mul_le_mul_left 2 hq)
        have hs := hsmall (Nat.lcm 2 q) (by exact_mod_cast hbound)
          (ξ.character.changeLevel (Nat.dvd_lcm_right 2 q)) (by simp) τ ht
        rw [induced_twist_magnitude] at hs
        exact (not_lt_of_ge hodd) hs
    | true =>
        have hbound : (ξ.level : ℝ) ≤ ((2 * Q : ℕ) : ℝ) := by
          exact_mod_cast (show (ξ.level : ℕ) ≤ 2 * Q by omega)
        exact (not_lt_of_ge (hall (hcomplete rfl m)))
          (hsmall (ξ.level : ℕ) hbound ξ.character (fun _ => ξ.primitive) τ ht)

theorem equivalentCriteria_conditional
    (originalTwist : LocalInverseSpec.originalTwistStatement.{0,0}) :
    LocalFourSpec.equivalentCriteriaStatement := by
  intro j hj f X H hf hm hX hH hwindow
  have had : Admissible f X H :=
    ⟨hf, fun m => (OrdinaryV89.multiplicative_dichotomy (f m)).mpr (hm m),
      hX, hH, hwindow⟩
  have hg := LocalGeometric.meanGowersIffFixedNilTests j hj f X H hf hm hX hH hwindow
  have hnp := LocalGeometric.polynomialVanishingOfFixedNilTests j hj f X H hwindow
  have hpt := LocalTaylor.polynomial_to_twists j hj f X H hf hX hH
    (hwindow.mono fun _ h => h.2)
  have htn := fixedTests_conditional originalTwist j hj f X H had false (by simp)
  refine ⟨hg, ⟨fun h => hnp (hg.mp h), fun h => hg.mpr (htn (hpt h))⟩,
    ⟨fun h => hpt (hnp (hg.mp h)), fun h => hg.mpr (htn h)⟩, ?_⟩
  intro hcomplete
  have hcomplete' (m : ℕ) : LocalUniformity.CompletelyMultiplicative (f m) := by
    rcases hcomplete m with h | h
    · exact h.2
    · intro a b ha hb
      rw [h (a * b) (Nat.mul_pos ha hb), h a ha, zero_mul]
  constructor
  · intro hgowers Q C hQ hC ε hε
    filter_upwards [hpt (hnp (hg.mp hgowers)) Q C hQ hC ε hε] with m hsmall
    intro q _ hq χ _ τ hτ
    exact hsmall q hq χ (by simp) τ hτ
  · intro h
    exact hg.mpr (fixedTests_conditional originalTwist j hj f X H had true
      (fun _ => hcomplete') h)

end OrdinaryV89.LocalFour

universe v8_closure_b9ac1935b682fef7_u0 v8_closure_b9ac1935b682fef7_u1
theorem _root_.«OrdinaryV89».«LocalFour».«equivalentCriteria» : _root_.«OrdinaryV89».«LocalFourSpec».«equivalentCriteriaStatement» :=
  @_root_.«OrdinaryV89».«LocalFour».«equivalentCriteria_conditional» (@_root_.«OrdinaryV89».«LocalInverse».«originalTwist».{0, 0})
theorem _root_.«OrdinaryV89».«LocalFour».«fixedTests» : _root_.«OrdinaryV89».«LocalFourSpec».«fixedTestsStatement».{v8_closure_b9ac1935b682fef7_u0, v8_closure_b9ac1935b682fef7_u1} :=
  @_root_.«OrdinaryV89».«LocalFour».«fixedTests_conditional».{v8_closure_b9ac1935b682fef7_u0, v8_closure_b9ac1935b682fef7_u1} (@_root_.«OrdinaryV89».«LocalInverse».«originalTwist».{v8_closure_b9ac1935b682fef7_u0, v8_closure_b9ac1935b682fef7_u1})
