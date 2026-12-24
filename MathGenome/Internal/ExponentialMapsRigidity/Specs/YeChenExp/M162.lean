import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MWidthTail

noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.M162

open Base CPuzzleDef CHeightDef Geometry Limits MRegime MWidthTail Scales

/-- An inverse branch of the specified iterate on its given domain, through the
prescribed source mark over the terminal mark. -/
def IsMarkedInverse (c : ℂ) (i : ℕ) (V : Set ℂ) (y₀ yᵢ : ℂ)
    (J : ℂ → ℂ) : Prop :=
  J y₀ = yᵢ ∧ UnivalentOn V J ∧ EqOn ((Exp.f c)^[i] ∘ J) id V

/-- Corollary 16.2, with the histories, scales, and eventual assertions all
taken along a common free ultrafilter. -/
def continuation_on_hyperbolic_balls_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r e : ℕ → ℝ) (x : ℕ → ℂ) (q m : ℕ → ℕ) (relative : Bool)
    (V : ℕ → Set ℂ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    let l := freeFilter U
    let y n := lagPoint c (x n) (q n)
    let u n := lagHeight c Γ (x n) (q n) (m n)
    let R n := conformalRadius (V n) (y n 0)
    (∀ᶠ n in l, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    ∀ (M κ C : ℝ), 0 ≤ M → 0 < κ → 0 < C →
    (∀ᶠ n in l, (∀ i ∈ Finset.Ico 1 (q n), u n i ≤ ENNReal.ofReal M) ∧
      (∀ i ∈ Finset.Ico 1 (q n), κ * r n ≤ ‖y n i‖)) →
    (∀ᶠ n in l, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧ y n 0 ∈ V n ∧
      V n ⊆ lagPiece c Γ (x n) (q n) (m n) 0) →
    (if relative then
      Tendsto (fun n => (u n 0).toReal) l atTop ∧
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
          ∀ᶠ n in l, e n = 1 ∧ 0 ∉ V n ∧
            a * ‖y n 0‖ ≤ R n ∧ R n ≤ b * ‖y n 0‖
    else
      ∀ᶠ n in l, u n 0 ≤ ENNReal.ofReal M ∧ e n = R n ∧ e n ≤ C) →
    (∀ i ∈ effectiveTimes c U r, (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in l, ∃ J, IsMarkedInverse c (i n) (V n) (y n 0) (y n (i n)) J) →
    (¬ ∃ D : ℕ → ℕ, IsWidthDropReturn U c Γ relative x q m e D) →
    ∀ K : ℝ, 0 < K →
      ∀ᶠ n in l, ∃ J, IsMarkedInverse c (q n)
        (hyperbolicBall (V n) (y n 0) (ENNReal.ofReal K)) (y n 0) (y n (q n)) J

end Specs.YeChenExp.M162
