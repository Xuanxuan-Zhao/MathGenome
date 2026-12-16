import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace ShiftLimits.PhaseRulesSpec

def sqrtDeltaTriangle : Prop :=
  ∀ (N : ℕ) (u v w : Phase),
    Real.sqrt (Phase.delta N u w) ≤
      Real.sqrt (Phase.delta N u v) + Real.sqrt (Phase.delta N v w)

def sqrtDeltaMul : Prop :=
  ∀ (N : ℕ) (v₁ v₂ w₁ w₂ : Phase),
    Real.sqrt (Phase.delta N (v₁ * v₂) (w₁ * w₂)) ≤
      Real.sqrt (Phase.delta N v₁ w₁) + Real.sqrt (Phase.delta N v₂ w₂)

def deltaConj : Prop :=
  ∀ (N : ℕ) (v w : Phase), Phase.delta N v.conj w.conj = Phase.delta N v w

def normOneSubZpow : Prop :=
  ∀ (z : Circle) (a : ℤ),
    ‖(1 : ℂ) - (↑(z ^ a) : ℂ)‖ ≤ (a.natAbs : ℝ) * ‖(1 : ℂ) - (z : ℂ)‖

def rowConditionsZpow : Prop :=
  ∀ (N : ℕ → ℕ) (g : ℕ → Phase) (a : ℤ),
    Phase.RowConditions N g → Phase.RowConditions N (fun j ↦ g j ^ a)

def primeTermOffConductor : Prop :=
  ∀ (v : Phase) (χ : LocalUniformity.ModelCharacter) (t : ℝ) (p : ℕ),
    p.Prime → ¬ p ∣ χ.character.conductor →
    ‖(v p : ℂ) - (↑((Phase.characterStar χ * Phase.twist t) p) : ℂ)‖ ^ 2 / (p : ℝ) =
      2 * ((1 - ((v p : ℂ) * star (OrdinaryV89.characterTwist χ.character t p)).re) /
        (p : ℝ))

def primeTermOnConductor : Prop :=
  ∀ (v : Phase) (χ : LocalUniformity.ModelCharacter) (t : ℝ) (p : ℕ),
    p.Prime → p ∣ χ.character.conductor →
    ‖(v p : ℂ) - (↑((Phase.characterStar χ * Phase.twist t) p) : ℂ)‖ ^ 2 / (p : ℝ) ≤
      4 / (p : ℝ)

def deltaLePretentiousDistanceSq : Prop :=
  ∀ (N : ℕ) (v : Phase) (χ : LocalUniformity.ModelCharacter) (t X : ℝ),
    (N : ℝ) ≤ X →
    Phase.delta N v (Phase.characterStar χ * Phase.twist t) ≤
      4 * OrdinaryV89.pretentiousDistanceSq v.toArithmeticSequence
        (OrdinaryV89.characterTwist χ.character t) X

end ShiftLimits.PhaseRulesSpec
