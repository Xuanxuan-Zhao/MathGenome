import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.YeChenExp.CEnergySmall

open CEnergyDef CPuzzleDef

/-- Theorem 9.2, including the stronger exponent proved in Appendix C.4.
The radius-drop threshold is absolute. The constants in both bounds
are uniform in the map and puzzle boundary. -/
def energy_small_type : Prop :=
  ∃ j₀ : ℝ, 0 < j₀ ∧
    ∀ (E₀ η M : ℝ), 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
        ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ),
          EnergyInterval c Γ x q m lo hi rStar →
          PuzzlePieceDefined c Γ (m + hi) 0 →
          ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
          intervalEnergy c Γ x q m lo hi ≤ E₀ →
          centralLogRadiusDrop c Γ m lo hi ≤ j₀ →
          intervalEnergy c Γ x q m lo hi ≤
            C * intervalSigma c Γ x q m lo hi rStar ^ (1 / 32 : ℝ) ∧
          intervalEnergy c Γ x q m lo hi ≤
            C' * intervalSigma c Γ x q m lo hi rStar ^ (1 / 200 : ℝ)

/-- The specialization of the energy estimates to a fixed map and puzzle boundary. -/
def energy_small_fixed_map_type : Prop :=
  ∃ j₀ : ℝ, 0 < j₀ ∧
    ∀ (c : ℂ) (Γ : Set ℂ) (E₀ η M : ℝ), 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
        ∀ (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ),
          EnergyInterval c Γ x q m lo hi rStar →
          PuzzlePieceDefined c Γ (m + hi) 0 →
          ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
          intervalEnergy c Γ x q m lo hi ≤ E₀ →
          centralLogRadiusDrop c Γ m lo hi ≤ j₀ →
          intervalEnergy c Γ x q m lo hi ≤
            C * intervalSigma c Γ x q m lo hi rStar ^ (1 / 32 : ℝ) ∧
          intervalEnergy c Γ x q m lo hi ≤
            C' * intervalSigma c Γ x q m lo hi rStar ^ (1 / 200 : ℝ)


end Specs.YeChenExp.CEnergySmall
