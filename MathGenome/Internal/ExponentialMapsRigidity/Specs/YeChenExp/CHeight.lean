import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLossDef

open Set
open scoped ENNReal

namespace Specs.YeChenExp.CHeight

open CPuzzleDef CHeightDef

/-- At an inactive lag the Green kernel vanishes and the marked radius
is bounded by the distance to the omitted point, with the quarter constant. -/
def lagHeight_inactive_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i ≤ q →
    ¬ PuzzleActive c Γ x q m i →
    lagHeight c Γ x q m i = 0 ∧
      lagRadius c Γ x q m i ≤ 4 * ‖lagPoint c x q i‖

/-- The two Koebe growth estimates in coordinates centered at zero and at the mark. -/
def lagHeight_active_growth_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
    PuzzleActive c Γ x q m i → lagPoint c x q i ≠ 0 →
    let u := (lagHeight c Γ x q m i).toReal
    lagPiece c Γ x q m i = centralPiece c Γ (m + i) ∧
      ‖lagPoint c x q i‖ / centralRadius c Γ (m + i) ≤ 1 / (4 * CLossDef.X u) ∧
      Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 ≤ ‖lagPoint c x q i‖ / lagRadius c Γ x q m i

/-- Equation (7.2) at every nonzero mark with a defined central piece. -/
def lagHeight_le_sqrt_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i ≤ q →
    lagPoint c x q i ≠ 0 → PuzzlePieceDefined c Γ (m + i) 0 →
    (lagHeight c Γ x q m i).toReal ≤
      Real.sqrt (centralRadius c Γ (m + i) / ‖lagPoint c x q i‖)

/-- Equation (7.3). The constant depends only on the finite bound on the
extended Green height, so an infinite pole is excluded. -/
def lagRadius_le_of_height_le_type : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i ≤ q →
      lagHeight c Γ x q m i ≤ ENNReal.ofReal M →
      lagRadius c Γ x q m i ≤ C * ‖lagPoint c x q i‖

end Specs.YeChenExp.CHeight
