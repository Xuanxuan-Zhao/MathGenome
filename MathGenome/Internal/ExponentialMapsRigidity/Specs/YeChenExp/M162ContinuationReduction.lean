import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M162

noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.M162ContinuationReduction

open CPuzzleDef CHeightDef Geometry Limits M162 MWidthTail Scales

/-- The bounded-width additive case of Corollary 16.2 with tail stability
and terminal marks whose real parts tend to negative infinity. -/
def EscapingAdditiveTail : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r e : ℕ → ℝ) (x : ℕ → ℂ) (q m : ℕ → ℕ) (V : ℕ → Set ℂ),
    Specs.YeChenExp.MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    let l := freeFilter U
    let y n := lagPoint c (x n) (q n)
    let u n := lagHeight c Γ (x n) (q n) (m n)
    let W n := terminalWidth false c Γ (x n) (q n) (m n)
    (∀ᶠ n in l, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    ∀ (M κ C : ℝ), 0 ≤ M → 0 < κ → 0 < C →
    (∀ᶠ n in l, (∀ i ∈ Finset.Ico 1 (q n), u n i ≤ ENNReal.ofReal M) ∧
      (∀ i ∈ Finset.Ico 1 (q n), κ * r n ≤ ‖y n i‖)) →
    (∀ᶠ n in l, IsOpen (V n) ∧ IsSimplyConnected (V n) ∧ y n 0 ∈ V n ∧
      V n ⊆ lagPiece c Γ (x n) (q n) (m n) 0) →
    (∀ᶠ n in l, u n 0 ≤ ENNReal.ofReal M ∧
      e n = conformalRadius (V n) (y n 0) ∧ e n ≤ C) →
    (∀ i ∈ effectiveTimes c U r, (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) →
      ∀ᶠ n in l, ∃ J, IsMarkedInverse c (i n) (V n) (y n 0) (y n (i n)) J) →
    (¬ ∃ D : ℕ → ℕ, IsWidthDropReturn U c Γ false x q m e D) →
    Tendsto (fun n => (y n 0).re) l atBot →
    Asymptotics.IsBigO l (fun n => W n (q n)) e →
    WidthTailStable U c Γ false x q m r →
    (∀ i : ℕ → ℕ, (∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ q n) → ∀ᶠ n in l, 0 < W n (i n)) →
    ∀ K : ℝ, 0 < K →
      ∀ᶠ n in l, ∃ J, IsMarkedInverse c (q n)
        (hyperbolicBall (V n) (y n 0) (ENNReal.ofReal K)) (y n 0) (y n (q n)) J

/-- The full continuation statement follows from the escaping additive case. -/
def continuation_from_escaping_additive_tail_type : Prop :=
  EscapingAdditiveTail → continuation_on_hyperbolic_balls_type

end Specs.YeChenExp.M162ContinuationReduction
