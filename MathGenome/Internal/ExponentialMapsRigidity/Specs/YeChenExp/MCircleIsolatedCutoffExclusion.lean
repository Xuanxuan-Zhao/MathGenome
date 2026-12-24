import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter
open scoped Topology

namespace Specs.YeChenExp.MCircleIsolatedCutoffExclusion

/-- An isolated finite cutoff value cannot lie in the regular locus at the
same scales and ultrafilter. -/
def isolated_cutoff_value_not_regular_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → Scales.IsScale U r →
      ∀ (δ : ℝ), 0 < δ → ∀ (w : ℂ), w ∈ MSingularSet.cutoffSingularSet c U r δ →
        ¬ AccPt w (𝓟 (MSingularSet.cutoffSingularSet c U r δ)) →
        w ∉ MRegular.regularLocus U r μ

end Specs.YeChenExp.MCircleIsolatedCutoffExclusion
