import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set

namespace Specs.FourVolumeAnalysis.AN02

/-- Only orders zero through k+1 and values on the unit interval are constrained. -/
def curveTaylor : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (g : ℕ → ℝ → F),
    (∀ j ≤ k + 1, ContinuousOn (g j) (Icc 0 1)) →
    (∀ j ≤ k, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (g j) (g (j+1) t) t) →
    g 0 1 - (∑ j ∈ Finset.range (k+1), (j.factorial : ℝ)⁻¹ • g j 0) =
      (k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k • g (k+1) t)

end Specs.FourVolumeAnalysis.AN02
