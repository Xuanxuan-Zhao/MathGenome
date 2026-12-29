import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS

open Set Filter Topology
namespace JointExpansions.AN14.Painleve

/-- Only the incoming affine piece at each positive time is needed.
This includes polygons with arbitrary subdivision and stationary pieces. -/
def Spec.polygonContinuation : Prop :=
  ∀ (q : Equation) (p : Parameters) (γ : ℝ → ℂ) (y : ℂ → ℂ),
    RegularAt q p (γ 0) y →
    ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) (base q) →
    (∀ b ∈ Ioc (0 : ℝ) 1, ∃ c ∈ Ico (0 : ℝ) b, ∃ v : ℂ,
      ∀ t ∈ Icc c b, γ t = γ c + (t-c) • v) →
    ∃ Y : ℝ → ℂ → ℂ, MerChain (Icc 0 1) γ Y ∧ Y 0 =ᶠ[𝓝[≠] (γ 0)] y

end JointExpansions.AN14.Painleve
