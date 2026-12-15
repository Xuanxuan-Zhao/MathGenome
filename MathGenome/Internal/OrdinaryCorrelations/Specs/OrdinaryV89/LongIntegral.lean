import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ghal

namespace OrdinaryV89.LongIntegralSpec

open Set LocalUniformity
open GhalSpec LongConvolutionSpec CommonIntegralSpec

/-- The rough polynomial product bound with the width chosen in Part VI. -/
def polynomialProductStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
      ∀ f : ArithmeticSequence, LocalUniformity.OneBounded f → LocalUniformity.CompletelyMultiplicative f → f 1 = 1 →
        let y := splitPoint delta0 X w
        let c := integrationLine X
        let T := truncationHeight X
        ∀ u ∈ Icc 0 (shiftLimit y),
          (∫ t in -T..T, ‖roughPolynomial f X y (onLine (c - u) t) *
              roughPolynomial f X y (onLine (c + u) t)‖) ≤
            C * (X / y) ^ u * reciprocalShift X u

/-- The normalized common Perron integral with a continuous multiplier. -/
def sharedUpperStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
      ∀ f : ArithmeticSequence, LocalUniformity.OneBounded f → LocalUniformity.CompletelyMultiplicative f → f 1 = 1 →
        let y := splitPoint delta0 X w
        let η := shiftLimit y
        let T := truncationHeight X
        ∀ V : (ℝ × ℝ) × ℝ → ℂ,
          ContinuousOn V ((Icc 0 η ×ˢ Icc 0 η) ×ˢ Icc (-T) T) →
          ‖multiplierIntegral f X y V‖ ≤
            C * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
              X ^ (-α) * reciprocalShift X u *
                heightMaximum T (fun t =>
                  let s := onLine (integrationLine X + u) t
                  ‖EulerSpec.dirichletSeries f s * V ((α, u), t) / s‖))

end OrdinaryV89.LongIntegralSpec
