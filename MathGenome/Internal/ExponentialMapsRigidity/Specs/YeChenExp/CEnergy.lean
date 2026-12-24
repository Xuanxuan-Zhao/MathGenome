import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.YeChenExp.CEnergy

open CEnergyDef CPuzzleDef

/-- Corollary 9.3 with both exponents. The threshold and constants are uniform in
the map and puzzle boundary. Only the initial central piece is required. -/
def energy_uniform_type : Prop :=
  ∀ (η M : ℝ), 0 < η → 1 ≤ M →
    ∃ ε C C' : ℝ, 0 < ε ∧ 0 < C ∧ 0 < C' ∧
      ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ),
        EnergyInterval c Γ x q m lo hi rStar →
        PuzzlePieceDefined c Γ (m + lo) 0 →
        ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
        centralRadius c Γ (m + lo) / rStar ≤ ε →
        intervalEnergy c Γ x q m lo hi ≤
          C * (centralRadius c Γ (m + lo) / rStar) ^ (1 / 400 : ℝ) ∧
        intervalEnergy c Γ x q m lo hi ≤
          C' * (centralRadius c Γ (m + lo) / rStar) ^ (1 / 64 : ℝ)

/-- The specialization of Corollary 9.3 to a fixed map and puzzle boundary. -/
def energy_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (η M : ℝ), 0 < η → 1 ≤ M →
    ∃ ε C C' : ℝ, 0 < ε ∧ 0 < C ∧ 0 < C' ∧
      ∀ (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ),
        EnergyInterval c Γ x q m lo hi rStar →
        PuzzlePieceDefined c Γ (m + lo) 0 →
        ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
        centralRadius c Γ (m + lo) / rStar ≤ ε →
        intervalEnergy c Γ x q m lo hi ≤
          C * (centralRadius c Γ (m + lo) / rStar) ^ (1 / 400 : ℝ) ∧
        intervalEnergy c Γ x q m lo hi ≤
          C' * (centralRadius c Γ (m + lo) / rStar) ^ (1 / 64 : ℝ)

end Specs.YeChenExp.CEnergy
