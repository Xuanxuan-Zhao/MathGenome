import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelLongTwist
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongProduct

open Filter
open scoped BigOperators

namespace OrdinaryV89.ModelLongTwist

open ModelLongTwistSpec
open LocalUniformity (modelCutoff primesUpTo)
open LocalUniformity.LongProductSpec (admissibleLevel dyadicMean eulerFactor twistedModel)

noncomputable section

private theorem admissible_level {f : ArithmeticSequence} {q Q : ℕ}
    (hQ : Q = Nat.lcm 2 q ∨ (Q = q ∧ CompletelyMultiplicative f)) :
    admissibleLevel f q Q :=
  hQ.imp id (fun ⟨h, hf⟩ => ⟨h, hf.2⟩)

theorem model_eq_model_sequence : modelSequenceStatement := by
  intro f X pair hf
  have hn : ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := by
    intro hz
    exact one_ne_zero (hf.1.symm.trans (hz 1 Nat.one_pos))
  simp only [LocalUniformity.ModelSpec.model, ite_eq_right hn]

theorem divisor_coefficients : divisorCoefficientsStatement := by
  intro R f hf _ q Q _ _ ξ τ h hQR
  exact LocalUniformity.LongProduct.modelDivisorCoefficients R f hf ξ τ h hQR

theorem model_mean : modelMeanStatement := by
  intro B ε hε
  filter_upwards [LocalUniformity.LongProduct.modelMean B ε hε] with X hX
  intro f hf hm q Q _ _ ξ hξ τ h hq hQ
  exact hX f hf hm.2 ξ hξ τ h hq (admissible_level hQ)

theorem odd_factor : oddFactorStatement := by
  obtain ⟨C, hC, hFactor⟩ := LocalUniformity.LongProduct.oddFactor
  refine ⟨C, hC, ?_⟩
  intro R f hf _ q Q _ _ ξ τ h p hp hR hp₃ hpQ
  exact hFactor R f hf ξ τ h p hp hR hp₃ hpQ

theorem level_factor : levelFactorStatement :=
  LocalUniformity.LongProduct.levelFactor

theorem two_factor : twoFactorStatement := by
  intro R f hf hfc q _ ξ τ hR
  exact LocalUniformity.LongProduct.twoFactor R f hf hfc.2 ξ τ hR

theorem model_lower_bound : modelLowerBoundStatement := by
  intro B D
  obtain ⟨c, hc, hProduct⟩ := LocalUniformity.LongProduct.productLower B D
  have hcHalf : 0 < c / 2 := half_pos hc
  refine ⟨c / 2, hcHalf, ?_⟩
  filter_upwards [hProduct, model_mean B (c / 2) hcHalf] with X hProduct hMean
  intro f hf hm q Q _ _ ξ hξ τ h hq hQ hDistance
  let a := twistedModel (modelCutoff X) f ξ τ h
  let P := ∏ p ∈ primesUpTo (modelCutoff X), eulerFactor a p
  let M := dyadicMean a X
  have hP : c ≤ ‖P‖ :=
    hProduct f hf hm.2 ξ hξ τ h hq (admissible_level hQ) hDistance
  have hM : ‖M - P‖ ≤ c / 2 :=
    hMean f hf hm ξ hξ τ h hq hQ
  have hTriangle : ‖P‖ ≤ ‖M - P‖ + ‖M‖ := by
    rw [← norm_neg (M - P), neg_sub]
    simpa only [sub_add_cancel] using norm_add_le (P - M) M
  change c / 2 ≤ ‖P‖ ∧ c / 2 ≤ ‖M‖
  constructor <;> linarith

end
end OrdinaryV89.ModelLongTwist
