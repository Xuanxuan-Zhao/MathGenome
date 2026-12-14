import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongConvolution
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MaxKernel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Perron

namespace LocalUniformity.GstableSpec

open LongConvolutionSpec MaxKernelSpec PerronSpec

/-- The summatory function normalized at the common maximizing frequency. -/
noncomputable def normalizedSum (f : ArithmeticSequence) (z β : ℝ) : ℂ :=
  positivePower z (vertical (-1) (-β)) * (∑ n ∈ positiveUpTo z, f n)

/-- Stability at any maximizer on the original height interval. -/
def stabilityStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
        ∀ β : ℝ, Maximizes f (Real.log X) β →
          ∀ w : ℝ, 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
            ‖normalizedSum f X β - normalizedSum f (X / w) β‖ ≤
              C * scale (Real.log X) w ^ (1 / 4 : ℝ) * Real.log (Real.log X)

end LocalUniformity.GstableSpec
