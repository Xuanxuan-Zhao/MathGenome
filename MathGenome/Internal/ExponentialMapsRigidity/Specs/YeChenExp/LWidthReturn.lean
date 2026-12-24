import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M144
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchData
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.LWidthReturn

open CPuzzleDef CWidthDef Limits Scales

/-- The return obtained from the uniform lower bound on effective widths in §19.
The uniform modulus comparison and positive lower bound are stated over all
initial times at once, including time zero. -/
def width_return_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (m : ℕ) (w : ℂ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    MMatchData.UniformUnitLebesgueSource μ x →
    let l := freeFilter U
    let y n i := lagPoint c (x n) (q n) i
    let W n i := relativeWidth c Γ (x n) (q n) m i
    let F j := rescaledIterate c r j
    (∀ᶠ n in l, 1 ≤ q n) →
    w ≠ 0 → Tendsto (fun n => y n 0 / (r n : ℂ)) l (𝓝 w) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ q n → κ * r n ≤ ‖y n i‖) →
    (∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ effectiveTimes c U r,
      (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) →
      ∃ L : EReal, (γ : EReal) ≤ L ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 L)) →
    ∃ (D : ℕ → ℕ) (s : ℝ), 0 < s ∧
      (∀ᶠ n in l, 1 ≤ D n ∧ D n ≤ q n) ∧
      Tendsto (fun n => y n (D n) / (r n : ℂ)) l (𝓝 w) ∧
      TendstoLocallyUniformlyOn (F D) id l (Metric.ball w s) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ j ≤ D n,
        |‖F (fun _ => j) n w‖ / (‖y n (D n - j)‖ / r n) - 1| < ε) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ᶠ n in l, ∀ j ≤ D n, η ≤ ‖F (fun _ => j) n w‖) ∧
      Tendsto (fun n => Exp.b c (D n) / ENNReal.ofReal (r n)) l (𝓝 0)

end Specs.YeChenExp.LWidthReturn
