import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubePhase
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace LocalUniformity.RealCubeSpec

noncomputable section

open CubeDataSpec (CubeTuple cubes)
open CubePhaseSpec (phase oscillation realFactor)

def amplitudeType := ∀ {j : ℕ}, ℝ → ℝ → CubeTuple j → ℝ

/-- The size of the phase before differentiation in the dyadic variable. -/
def amplitude : amplitudeType := fun {j} X τ c =>
  |τ| * (∏ i : Fin j, |(c.2 i : ℝ)|) / X ^ j

def progressionAverageType := ∀ {j : ℕ}, ℝ → ℝ → CubeTuple j → ℕ → ℤ → ℂ

/-- The sum in the selected residue class, divided by the full dyadic length. -/
def progressionAverage : progressionAverageType := by
  classical
  exact fun X τ c D a =>
    (X : ℂ)⁻¹ * ∑ n ∈ ((ShortInterval.integers ⟨X, X⟩).filter
      fun n => n ≡ a [ZMOD (D : ℤ)]), oscillation τ c n

def zeroPhaseStatement : Prop :=
  ∀ {j : ℕ} {X τ : ℝ} {c : CubeTuple j},
    0 < X → amplitude X τ c = 0 → ∀ x : ℝ, phase τ c x = 0

/-- The sign is chosen once per derivative and cube, uniformly in the dyadic variable. -/
def derivativeBoundsStatement : Prop :=
  ∀ j m : ℕ, 2 ≤ j → 1 ≤ m →
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧
      ∀ (X τ : ℝ) (N : ℕ) (c : CubeTuple j),
        1 ≤ X → (N : ℝ) ≤ X + 1 → c ∈ cubes j N → 0 < amplitude X τ c →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ Set.Icc X (2 * X),
          L * (amplitude X τ c / X ^ m) ≤ s * iteratedDeriv m (phase τ c) x ∧
          s * iteratedDeriv m (phase τ c) x ≤ C * (amplitude X τ c / X ^ m)

def realFactorBoundStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ C : ℝ, 0 < C ∧
    ∀ (X τ : ℝ) (N : ℕ) (c : CubeTuple j),
      1 ≤ X → (N : ℝ) ≤ X + 1 → c ∈ cubes j N → 0 < amplitude X τ c →
      ‖realFactor X τ c‖ ≤ C * min 1 (amplitude X τ c)⁻¹

/-- The bound function is any prescribed uniform subpower majorant for the positive moduli. -/
def progressionBoundStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ A : ℝ, ∀ bound : ℝ → ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ X ≥ Y, bound X ≤ X ^ ε) →
    ∃ c₀ C X₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 1 ≤ X₀ ∧
      ∀ (X τ : ℝ) (N D : ℕ) (a : ℤ) (c : CubeTuple j),
        X₀ ≤ X → |τ| ≤ 3 * X ^ A → (N : ℝ) ≤ X + 1 →
        c ∈ cubes j N → 1 ≤ D → (D : ℝ) ≤ bound X →
        ‖progressionAverage X τ c D a - realFactor X τ c / (D : ℂ)‖ ≤ C * X ^ (-c₀)

end

end LocalUniformity.RealCubeSpec
