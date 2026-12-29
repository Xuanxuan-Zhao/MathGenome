import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.AiryLocation

open Filter Set Real
open scoped Topology
namespace JointExpansions.AN14.Expected
open JointExpansions.AN15.Airy

def airyAngle : Prop :=
  ∃ w θ : ℝ → ℝ,
    (∀ s : ℝ, 0 < s → w (2 * s ^ (3/2 : ℝ) / 3) = s ^ (1/4 : ℝ) * AiReal (-s)) ∧
    ContinuousOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
    (∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ w t ∧
      (∃ R : ℝ, 0 < R ∧ w t = R * sin (θ t) ∧ deriv w t = R * cos (θ t)) ∧
      HasDerivAt θ (1 + 5 * sin (θ t)^2 / (36 * t^2)) t ∧
      0 < θ t ∧ θ t < 6*t) ∧
    0 ≤ π/4 ∧ π/4 ≤ 5/3 ∧
    Tendsto (fun t => θ t - t) atTop (𝓝 (π/4)) ∧
    ∀ t : ℝ, 0 < t → |θ t - t - π/4| ≤ 5 / (36 * t)

end JointExpansions.AN14.Expected
