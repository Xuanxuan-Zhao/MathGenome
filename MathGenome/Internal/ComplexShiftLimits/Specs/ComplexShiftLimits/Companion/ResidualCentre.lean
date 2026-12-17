import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData
import Mathlib.Order.LiminfLimsup

open Filter Finset
open scoped Topology

namespace ComplexShiftLimits.Companion.ResidualCentreSpec

noncomputable section

/-- The integer starts in the annulus, with normalization by its length. -/
def annulusAverage (X : ℕ) {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (b : ℕ → E) : E :=
  LocalUniformity.finiteAverage (Ioc X (2 * X)) b

/-- The fixed-length model error, with the supremum over phases taken at each scale. -/
def modelError (select : AnalyticDataSpec.TieRule) (s m : ℕ) : ℝ :=
  limsup (fun X : ℕ ↦ ⨆ f : ShiftSpec.Phase,
    annulusAverage X (CubeWindowsSpec.aValue s m
      (AnalyticDataSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)))) atTop

/-- A single centre and error bound for all fixed multiples of the cutoff. -/
def residualCentreStatement : Prop :=
  ∀ (select : AnalyticDataSpec.TieRule), AnalyticDataSpec.IsTieRule select →
    ∀ s : ℕ, 2 ≤ s →
      ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
        let ε := fun m : ℕ ↦ C * (modelError select s m + (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹))
        Tendsto ε atTop (𝓝 0) ∧
        ∀ (N : ℕ → ℕ) (a : ℕ → ShiftSpec.Phase),
          ShiftLimits.Phase.RowConditions N a →
          (∀ α : ℝ, 0 < α →
            let X := fun j ↦ ⌊α * (N j : ℝ)⌋₊
            let A := fun j ↦ annulusAverage (X j) (a j).toArithmeticSequence
            (∀ m : ℕ, 1 ≤ m →
              limsup (fun j ↦ annulusAverage (X j)
                (CubeWindowsSpec.aValue s m (fun n ↦ (a j).toArithmeticSequence n - A j)))
                atTop ≤ ε m) ∧
            (∀ η : ℝ, 0 < η → ∀ l r : ℕ → ℕ,
              (∀ᶠ j in atTop, X j ≤ l j ∧ r j ≤ 2 * X j ∧
                η * (X j : ℝ) ≤ ((r j - l j : ℕ) : ℝ)) →
              let D := fun j ↦
                LocalUniformity.finiteAverage (Ioc (l j) (r j)) (a j).toArithmeticSequence - A j
              (∀ m : ℕ, 1 ≤ m → limsup (fun j ↦ ‖D j‖) atTop ≤ K * ε m / η) ∧
              Tendsto D atTop (𝓝 0)) ∧
            Tendsto (fun j ↦ A j - ShiftLimits.Phase.mean (N j) (a j).toArithmeticSequence)
              atTop (𝓝 0)) ∧
          ∀ m : ℕ, 1 ≤ m →
            (⨆ t : {t : ℝ // 0 < t}, limsup (fun j ↦
              LocalUniformity.finiteAverage (Icc 1 ⌊(t : ℝ) * (N j : ℝ)⌋₊)
                (CubeWindowsSpec.aValue s m (fun n ↦ (a j).toArithmeticSequence n -
                  ShiftLimits.Phase.mean (N j) (a j).toArithmeticSequence))) atTop) ≤ ε m

end

end ComplexShiftLimits.Companion.ResidualCentreSpec
