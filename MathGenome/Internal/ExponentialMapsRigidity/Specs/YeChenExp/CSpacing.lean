import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

namespace Specs.YeChenExp.CSpacing

open CPuzzleDef CEnergyDef
open scoped ENNReal

abbrev greenReturnTime_type := ℂ → Set ℂ → ℕ → ℝ → ℕ∞

/-- First positive time when the singular orbit reaches the given Green height
in the specified central piece, with infinity when there is no such time. -/
def greenReturnTime : greenReturnTime_type := fun c Γ n ε =>
  ⨅ t : {t : ℕ // 1 ≤ t ∧
    ε ≤ (Geometry.green (centralPiece c Γ n) 0 (Exp.a c t)).toReal}, (t.val : ℕ∞)

/-- Lemma 9.4. One threshold and one radius-drop bound work uniformly over
the intervals. A finite return gives the height and nesting conclusions
independently of the bound on the marked heights. -/
def central_visit_spacing_type : Prop :=
  ∃ ε j₀ : ℝ, 0 < ε ∧ 0 < j₀ ∧
    (∀ M₀ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m a ℓ : ℕ) (rStar : ℝ),
        EnergyInterval c Γ x q m a ℓ rStar →
        PuzzlePieceDefined c Γ (m + ℓ) 0 →
        centralLogRadiusDrop c Γ m a ℓ ≤ j₀ →
        intervalMaxHeight c Γ x q m a ℓ ≤ M₀ →
        ∀ b d : ℕ, a ≤ b → b ≤ d → d ≤ ℓ →
          ((d + 1 - b : ℕ) : ℕ∞) ≤ greenReturnTime c Γ (m + a) ε →
          intervalEnergy c Γ x q m b d ≤
            C * intervalMaxHeight c Γ x q m b d ^ (1 / 2 : ℝ)) ∧
    (∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m a ℓ : ℕ) (rStar : ℝ),
      EnergyInterval c Γ x q m a ℓ rStar →
      PuzzlePieceDefined c Γ (m + ℓ) 0 →
      centralLogRadiusDrop c Γ m a ℓ ≤ j₀ →
      ∀ T : ℕ, greenReturnTime c Γ (m + a) ε = (T : ℕ∞) →
        ε / 2 ≤ (Geometry.green (centralPiece c Γ (m + ℓ)) 0 (Exp.a c T)).toReal ∧
        ∀ s : ℕ, a + T ≤ s → s ≤ ℓ → PuzzleActive c Γ x q m s →
          PuzzleActive c Γ x q m (s - T) ∧ lagPiece c Γ x q m s ⊆
            lagPiece c Γ x q m (s - T))

end Specs.YeChenExp.CSpacing
