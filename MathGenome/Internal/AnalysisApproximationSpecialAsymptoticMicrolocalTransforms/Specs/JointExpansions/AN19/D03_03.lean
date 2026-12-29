import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_02
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory Filter
open scoped Topology Real
namespace JointExpansions.AN19.Spectral

/-- The leading trace asymptotic in scaled-limit form, including smooth tests. -/
def Expected.smoothTrace : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L : ℝ) (hL : 0 < L)
    (V : E n → ℝ) (hc : Continuous V) (hp : periodicLift L V)
    (f : ℝ → ℂ), Continuous f → HasCompactSupport f →
    let μ := (cellMeasure (torus hn L 1 hL one_pos V hc hp)).prod (euclideanVolume n)
    let F := fun z : E n × E n => f (‖z.2‖ ^ 2 + V z.1)
    Integrable F μ ∧
    Tendsto (fun h : ℝ => if hh : 0 < h then
      (((2 * π * h)^n : ℝ) : ℂ) * spectralTrace (torus hn L h hL hh V hc hp) f
      else 0) (𝓝[>] 0) (𝓝 (∫ z, F z ∂μ))

end JointExpansions.AN19.Spectral
