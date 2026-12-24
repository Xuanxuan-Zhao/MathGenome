import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.L191

open CPuzzleDef CWidthDef Limits Scales

/-- The common inverse radius criterion at an arbitrary fixed base depth.
A shared positive lower bound for the extended real ultralimits expresses
positivity of the infimum over the eligible lag sequences. -/
def commonInverseRadius_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (m : ℕ) (w : ℂ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    (∀ n, Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1) →
    ((∃ z : ℂ, ∀ n, x n = z) ∨
      ∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ n s, 0 < s → s < δ → |Field.meanNormError μ (x n) s| < ε) →
    let l := freeFilter U
    let y n i := lagPoint c (x n) (q n) i
    let W n i := relativeWidth c Γ (x n) (q n) m i
    (∀ᶠ n in l, 1 ≤ q n) →
    w ≠ 0 → Tendsto (fun n => y n 0 / (r n : ℂ)) l (𝓝 w) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ q n → κ * r n ≤ ‖y n i‖) →
    let widthsBoundedBelow :=
      ∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ effectiveTimes c U r,
        (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) →
        ∃ L : EReal, (γ : EReal) ≤ L ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 L)
    (w ∉ MSingularSet.closedSingularSet c U r ↔ widthsBoundedBelow) ∧
    ((∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in l, γ ≤ W n (q n)) → widthsBoundedBelow) ∧
    (widthsBoundedBelow →
      ∃ (D : ℕ → ℕ) (s : ℝ), 0 < s ∧
        (∀ᶠ n in l, 1 ≤ D n ∧ D n ≤ q n) ∧
        Tendsto (fun n => y n (D n) / (r n : ℂ)) l (𝓝 w) ∧
        TendstoLocallyUniformlyOn (rescaledIterate c r D) id l (Metric.ball w s) ∧
        (∃ η : ℝ, 0 < η ∧ ∀ᶠ n in l, ∀ j ≤ D n,
          η ≤ ‖rescaledIterate c r (fun _ => j) n w‖) ∧
        Tendsto (fun n => Exp.b c (D n) / ENNReal.ofReal (r n)) l (𝓝 0))

end Specs.YeChenExp.L191
