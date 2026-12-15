import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SharpPair
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CrudePair
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FixedBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SharpHeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeDistance
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CrudePair
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FixedBias
open Filter
open LocalUniformity (modelCutoff)
open LocalUniformity.ModelSpec (coefficient)

namespace OrdinaryV89.SharpPair

private theorem cutoff_le_eventually : ∀ᶠ X : ℝ in atTop, modelCutoff X ≤ X := by
  have hsmall := Real.tendsto_log_atTop.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).def (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with X hX hOne
  have hlog : Real.log (Real.log X) ^ 2 ≤ Real.log X := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hOne),
      abs_of_nonneg (sq_nonneg (Real.log (Real.log X)))] using hX
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (zero_lt_one.trans_le hOne))

theorem chosenPairBounds_conditional.{u, v}
    (crude : CrudePairSpec.crudePairStatement.{u, v})
    (fixedBias : FixedBiasSpec.modelBiasStatement.{u, v}) :
    SharpPairSpec.chosenPairBoundsStatement.{u, v} := by
  intro G k d M B F hF η hη
  have hj : 2 ≤ k + 1 := Nat.succ_le_succ hF.1
  obtain ⟨Acond, Aheight, Xcrude, Hcrude, _, _, hcrude⟩ := crude B F hF η hη
  obtain ⟨Krough, hKrough, hfixed⟩ := fixedBias η hη
  obtain ⟨Xbias, Hbias, hbias⟩ := hfixed B F hF
  obtain ⟨δ, Hcube, hδ, hcube⟩ :=
    RealCube.positiveFactorProduct B F hF (η / 4) (by positivity)
  obtain ⟨Xcube, hproduct⟩ := hcube Aheight Acond
  obtain ⟨Q, Ncond, hQ, hconductor⟩ :=
    CubeConductor.boundedConductorOfFactorProduct (k + 1) hj δ hδ
  obtain ⟨D, hD, Ndist, _, hdistance⟩ :=
    CubeDistance.weighted_small_prime_distance_bound (k + 1) (by omega) δ hδ
  obtain ⟨C, Hheight, hC, hHheight, hheight⟩ :=
    SharpHeight.heightOfFactorProduct (k + 1) hj δ hδ
  obtain ⟨Xcutoff, hcutoff⟩ := eventually_atTop.mp cutoff_le_eventually
  let Nmin := max Ncond Ndist
  let X₀ := max (max Xcrude Xbias) (max Xcube Xcutoff)
  let H₀ := max (max Hcrude Hbias) (max Hcube (max Hheight ((Nmin : ℝ) + 1)))
  have hH₀ : 0 < H₀ := by
    dsimp [H₀]
    exact (by norm_num : (0 : ℝ) < 2).trans_le
      (hHheight.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨max 1 X₀, H₀, Q, D + ((Q : ℝ) + 1) + Krough, C,
    zero_lt_one.trans_le (le_max_left _ _), hH₀, by omega, by positivity, hC, ?_⟩
  intro X H f a hX hH hHX hf hfm hchoice hb
  have hXpos : 0 < X := zero_lt_one.trans_le ((le_max_left _ _).trans hX)
  have hHpos : 0 < H := hH₀.trans_le hH
  have hXcuts : (Xcrude ≤ X ∧ Xbias ≤ X) ∧ (Xcube ≤ X ∧ Xcutoff ≤ X) := by
    simpa only [X₀, max_le_iff] using (le_max_right 1 X₀).trans hX
  have hHcuts : (Hcrude ≤ H ∧ Hbias ≤ H) ∧
      (Hcube ≤ H ∧ Hheight ≤ H ∧ (Nmin : ℝ) + 1 ≤ H) := by
    simpa only [H₀, max_le_iff] using hH
  obtain ⟨hpolyQ, hpolyτ⟩ :=
    hcrude X H f a hXcuts.1.1 hHcuts.1.1 ⟨hHpos, hHX⟩ hf hfm hchoice hb
  obtain ⟨hscalar, hrough, hmodel⟩ :=
    hbias X H f a hXcuts.1.2 hHcuts.1.2 ⟨hHpos, hHX⟩ hf hfm hchoice hb
  have hnz : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := by
    intro hzero
    simp [coefficient, hzero] at hscalar
    linarith
  have hmul : Multiplicative f :=
    ((OrdinaryV89.multiplicative_dichotomy f).mp hfm).resolve_right hnz
  have hqR : (a.xi.character.conductor : ℝ) ≤ modelCutoff X := by
    have hq := (hchoice.2 hnz).1.1
    have hR : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
    exact hq.trans (Real.sqrt_le_self_iff.mpr (Or.inr hR))
  have hbModel :
      η / 4 * X * H ≤ LocalUniformity.AtomSpec.localUniformity F
        (LocalUniformity.ModelSpec.model f X a) X H := by
    convert hmodel using 1
    ring
  obtain ⟨N, _, hclose, _, hmean⟩ :=
    hproduct f X H a hf hmul hXcuts.2.1 hHcuts.2.1 hHX hbModel hpolyQ hpolyτ
  have hNmin : Nmin ≤ N := by
    have h : (Nmin : ℝ) ≤ (N : ℝ) := by
      linarith [hHcuts.2.2.2, (abs_le.mp hclose).1]
    exact_mod_cast h
  let z : ℕ → ℂ := fun _ => 0
  have hz : ∀ p ∈ LocalUniformity.primesUpTo (modelCutoff X), ‖z p‖ ≤ 1 := by simp [z]
  have hprod := hmean z hz
  have hcond :=
    hconductor N ((le_max_left _ _).trans hNmin) f hf hmul X hXpos a hqR z hz hprod
  have hdist :=
    hdistance N f X a z ((le_max_right _ _).trans hNmin) hXpos hf hmul hprod
  exact ⟨hcond, CubeDistance.full_distance_bound f X (modelCutoff X) a Q D Krough
    (hcutoff X hXcuts.2.2) hcond hdist hrough,
    hheight f X H a N z hf hHcuts.2.2.1 hHX hclose hz hprod⟩

end OrdinaryV89.SharpPair

universe v8_closure_c9dc4fda3172cdbb_u0 v8_closure_c9dc4fda3172cdbb_u1
theorem _root_.«OrdinaryV89».«SharpPair».«chosenPairBounds» : _root_.«OrdinaryV89».«SharpPairSpec».«chosenPairBoundsStatement».{v8_closure_c9dc4fda3172cdbb_u0, v8_closure_c9dc4fda3172cdbb_u1} :=
  @_root_.«OrdinaryV89».«SharpPair».«chosenPairBounds_conditional».{v8_closure_c9dc4fda3172cdbb_u0, v8_closure_c9dc4fda3172cdbb_u1} (@_root_.«OrdinaryV89».«CrudePair».«crudePair».{v8_closure_c9dc4fda3172cdbb_u0, v8_closure_c9dc4fda3172cdbb_u1}) (@_root_.«OrdinaryV89».«FixedBias».«modelBias».{v8_closure_c9dc4fda3172cdbb_u0, v8_closure_c9dc4fda3172cdbb_u1})
