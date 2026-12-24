import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVanishingData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSpacing

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.MThirds

open CPuzzleDef CWidthDef CEnergyDef CSpacing

/-- The bounded-width interval, its common shift, and its three divergent
parts. The energy limits use the intervals with both ends trimmed, which
also gives divergence with either end trimmed and with no trimming. -/
def vanishing_width_thirds_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ ε w C : ℝ, 0 < ε ∧ 0 < w ∧ 0 < C ∧
      ∃ a b T l h : ℕ → ℕ,
        let F := Limits.freeFilter U
        let W := fun n => relativeWidth c Γ (x n) (q n) m
        let E := fun n => intervalEnergy c Γ (x n) (q n) m
        (∀ᶠ n in F,
          1 ≤ a n ∧ a n < l n ∧ l n ≤ h n ∧ h n < b n ∧ b n < q n ∧
          1 ≤ T n ∧ a n + T n ≤ b n ∧ W n (a n) ≤ 1 ∧
          w ≤ W n (a n + T n) ∧ W n (a n + T n) ≤ W n (T n) ∧
          greenReturnTime c Γ (m + a n) ε = (T n : ℕ∞) ∧
          ε / 2 ≤ (Geometry.green (centralPiece c Γ (m + b n)) 0 (Exp.a c (T n))).toReal ∧
          (∀ i j : ℕ, a n ≤ i → i ≤ j → j ≤ b n → j + 1 - i ≤ T n → E n i j ≤ C) ∧
          ∀ s : ℕ, a n + T n ≤ s → s ≤ b n → PuzzleActive c Γ (x n) (q n) m s →
            PuzzleActive c Γ (x n) (q n) m (s - T n) ∧
            lagPiece c Γ (x n) (q n) m s ⊆ lagPiece c Γ (x n) (q n) m (s - T n)) ∧
        Tendsto (fun n => E n (a n + T n) (l n - 1 - T n)) F atTop ∧
        Tendsto (fun n => E n (l n + T n) (h n - T n)) F atTop ∧
        Tendsto (fun n => E n (h n + 1 + T n) (b n - T n)) F atTop

end Specs.YeChenExp.MThirds
