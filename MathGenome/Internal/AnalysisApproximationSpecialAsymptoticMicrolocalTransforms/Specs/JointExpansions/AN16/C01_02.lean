import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LaplaceInterior

open MeasureTheory Set Filter
open scoped Topology

namespace JointExpansions.AN16.Expected

/-- AN16-C01-02. The vertical-line conclusion only needs convergence on that line.
On the real line the cocompact filter expresses |τ| tending to infinity. -/
def absoluteLaplaceConvergence : Prop :=
  laplaceInterior ∧
  ∀ (f : ℝ → ℂ) (c : ℝ), AEStronglyMeasurable f halfLine →
    Integrable (laplaceWeight c f) halfLine →
    Integrable ((Ioi 0).indicator (laplaceWeight c f)) ∧
    (∀ τ : ℝ, Integrable (fun t : ℝ => Complex.exp (-(c + Complex.I*τ)*t) * f t) halfLine ∧
      laplace f (c + Complex.I*τ) = fourier ((Ioi 0).indicator (laplaceWeight c f)) τ ∧
      ‖laplace f (c + Complex.I*τ)‖ ≤ (laplaceNorm c 1 f).toReal) ∧
    Tendsto (fun τ : ℝ => laplace f (c + Complex.I*τ)) (cocompact ℝ) (𝓝 0)

end JointExpansions.AN16.Expected
