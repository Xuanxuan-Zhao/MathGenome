import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_01

noncomputable section
open MeasureTheory Filter
open scoped Topology Real
namespace JointExpansions.AN19.Spectral

def Expected.weyl : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (L : ℝ) (hL : 0 < L)
    (V : E n → ℝ) (hc : Continuous V) (hp : periodicLift L V) (a : ℝ),
    let phase := ∫ x, (∫ ξ : E n, Set.indicator {ξ : E n | ‖ξ‖ ^ 2 + V x < a}
      (fun _ => (1 : ℝ)) ξ ∂euclideanVolume n) ∂cellMeasure (torus hn L 1 hL one_pos V hc hp)
    ∀ inclusive : Bool, Tendsto (fun h : ℝ =>
      if hh : 0 < h then
        let P := torus hn L h hL hh V hc hp
        (2 * π * h)^n * ((if inclusive then countThrough P a else countBelow P a : ℕ) : ℝ)
      else 0) (𝓝[>] 0) (𝓝 phase)

end JointExpansions.AN19.Spectral
