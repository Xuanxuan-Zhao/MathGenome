import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThirds

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.MShiftProximity

open CPuzzleDef CWidthDef CEnergyDef CHeightDef CSpacing

/-- The common shift and energy intervals chosen in §15.2, with their
uniform bounds and the divergence of all three trimmed sums. -/
def ThirdsSelection (c : ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ε w C : ℝ) (a b T l h : ℕ → ℕ) : Prop :=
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

/-- §15.3, (15.7)–(15.8). The loss estimate uses an additive inequality
in the extended reals. When the upper height is finite, this gives
the difference estimate with ordinary real subtraction. -/
def vanishing_width_shift_proximity_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ ε w C κ : ℝ, 0 < ε ∧ 0 < w ∧ 0 < C ∧ 0 < κ ∧
      ∃ a b T l h sLast : ℕ → ℕ,
        ThirdsSelection c Γ U m x q ε w C a b T l h ∧
        let F := Limits.freeFilter U
        let P := fun n => lagPiece c Γ (x n) (q n) m
        let y := fun n => lagPoint c (x n) (q n)
        let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
        let g := fun n j => Geometry.green (P n j) (y n j) (y n (j + T n))
        (∀ᶠ n in F,
          a n + T n ≤ sLast n ∧ sLast n ≤ b n ∧ h n + T n < sLast n ∧
          PuzzleActive c Γ (x n) (q n) m (sLast n) ∧
          (∀ s, sLast n < s → s ≤ b n → ¬ PuzzleActive c Γ (x n) (q n) m s) ∧
          (∀ j ≤ sLast n - T n, y n (j + T n) ∈ P n j) ∧
          (∀ j < sLast n - T n, g n (j + 1) ≤ g n j) ∧
          ∀ j, a n ≤ j → j < sLast n - T n →
            PuzzleActive c Γ (x n) (q n) m (j + T n) →
            g n (j + 1) + ENNReal.ofReal (κ * u n (j + T n) ^ 2) ≤ g n j) ∧
        ∀ L : ℝ, ∀ᶠ n in F, ∀ j, l n ≤ j → j ≤ h n → ENNReal.ofReal L ≤ g n j

end Specs.YeChenExp.MShiftProximity
