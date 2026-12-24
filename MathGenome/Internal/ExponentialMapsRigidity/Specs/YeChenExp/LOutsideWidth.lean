import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LOutsideWidth

open Base CPuzzleDef CHeightDef CWidthDef Limits

/-- The forward implication of the common inverse radius criterion.
The disk and both positive constants are shared across lags. Eventuality is
taken separately for each effective lag sequence. -/
def outsideWidth_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (m : ℕ) (w : ℂ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → Scales.IsScale U r →
    (∀ n, Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1) →
    ((∃ z : ℂ, ∀ n, x n = z) ∨
      ∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
        ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
          ∀ n s, 0 < s → s < η → |Field.meanNormError μ (x n) s| < ε) →
    (∀ᶠ n in freeFilter U, 1 ≤ q n) →
    w ≠ 0 →
    let y := fun n => lagPoint c (x n) (q n)
    Tendsto (fun n => y n 0 / (r n : ℂ)) (freeFilter U) (𝓝 w) →
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ n in freeFilter U,
      ∀ i, 1 ≤ i → i ≤ q n → a * r n ≤ ‖y n i‖) →
    w ∉ MSingularSet.closedSingularSet c U r →
    ∃ δ k e : ℝ, 0 < δ ∧ 0 < k ∧ 0 < e ∧
      Disjoint (Metric.closedBall w δ) (MSingularSet.closedSingularSet c U r) ∧
      ∀ i ∈ Scales.effectiveTimes c U r,
        (∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ q n) →
        let W := fun n => relativeWidth c Γ (x n) (q n) m (i n)
        (∀ᶠ n in freeFilter U,
          let D := disk ((r n : ℂ) * w) (r n * δ)
          let Ui := lagPiece c Γ (x n) (q n) m (i n)
          y n 0 ∈ D ∧ 0 ∉ D ∧ (∀ j, 1 ≤ j → j ≤ i n → Exp.a c j ∉ D) ∧
          (∃ h : ℂ → ℂ, UnivalentOn D h ∧ MapsTo h D Ui ∧ h (y n 0) = y n (i n) ∧
            EqOn ((Exp.f c)^[i n] ∘ h) id D) ∧
          k * r n ≤ lagRadius c Γ (x n) (q n) m (i n) *
            ‖deriv ((Exp.f c)^[i n]) (y n (i n))‖) ∧
        ENNReal.ofReal e ≤ (U.1.map (fun n => ENNReal.ofReal (W n))).lim

end Specs.YeChenExp.LOutsideWidth
