import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import Mathlib.Order.LiminfLimsup

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.EResidualCentreSpec

noncomputable section

/-- The ordinary average on the integer annulus `(X, 2X]`. -/
def annulusAverage {K : Type*} [DivisionSemiring K] (X : ℕ) (b : ℕ → K) : K :=
  CoreSpec.finiteAverage (Finset.Ioc X (2 * X)) b

/-- Take the supremum over completely multiplicative phases at each integer scale.
The same selector is used at every window length. -/
def modelError (select : EDataSpec.TieRule) (s m : ℕ) : ℝ :=
  limsup (fun X : ℕ =>
    ⨆ f : CoreSpec.CompletePhase, annulusAverage X (fun u =>
      ACubeDataSpec.aValue s m
        (EDataSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) (u : ℤ)))
    atTop

abbrev modelErrorType := type_of% modelError

/-- The integral over the annulus is the average over its integer window starts. -/
def integerWindowAverageStatement : Prop :=
  ∀ (s m X : ℕ) (b : ℕ → ℂ), 2 ≤ s → 1 ≤ m → 0 < X →
    EDataSpec.meanLocalGowers s b (X : ℝ) (m : ℝ) =
      annulusAverage X (fun u => ACubeDataSpec.aValue s m b (u : ℤ))

def modelErrorTendstoZeroStatement : Prop :=
  ∀ (select : EDataSpec.TieRule), EDataSpec.IsTieRule select →
    ∀ s : ℕ, 2 ≤ s → Tendsto (modelError select s) atTop (𝓝 0)

/-- The same error bound works for every row and every fixed positive multiple
of its cutoff. The supremum is taken after the limsup in the row index. -/
def residualCentreStatement : Prop :=
  ∀ (select : EDataSpec.TieRule), EDataSpec.IsTieRule select →
    ∀ s : ℕ, 2 ≤ s →
      ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
        let ε := fun m : ℕ => C * (modelError select s m + (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹))
        Tendsto ε atTop (𝓝 0) ∧
        ∀ (N : ℕ → ℕ) (a : ℕ → CoreSpec.CompletePhase),
          CoreSpec.IsCutoffSequence N →
          ShiftLimits.Phase.PrimeConvergence a →
          ShiftLimits.Phase.BoundedPrimeDistance N a →
          (∀ α : ℝ, 0 < α →
            let X := fun j => ⌊α * (N j : ℝ)⌋₊
            let A := fun j => annulusAverage (X j) (a j).toArithmeticSequence
            (∀ m : ℕ, 1 ≤ m →
              limsup (fun j => annulusAverage (X j) (fun u =>
                ACubeDataSpec.aValue s m (fun n => (a j n : ℂ) - A j) (u : ℤ)))
                atTop ≤ ε m) ∧
            (∀ η : ℝ, 0 < η → ∀ l r : ℕ → ℕ,
              (∀ᶠ j in atTop, X j ≤ l j ∧ r j ≤ 2 * X j ∧
                η * (X j : ℝ) ≤ ((r j - l j : ℕ) : ℝ)) →
              let D := fun j => CoreSpec.finiteAverage
                (Finset.Ioc (l j) (r j)) (a j).toArithmeticSequence - A j
              (∀ m : ℕ, 1 ≤ m → limsup (fun j => ‖D j‖) atTop ≤ K * ε m / η) ∧
              Tendsto D atTop (𝓝 0)) ∧
            Tendsto (fun j => A j - CoreSpec.prefixAverage (N j) (a j).toArithmeticSequence)
              atTop (𝓝 0)) ∧
          ∀ m : ℕ, 1 ≤ m →
            (⨆ t : {t : ℝ // 0 < t}, limsup (fun j =>
              CoreSpec.prefixAverage ⌊(t : ℝ) * (N j : ℝ)⌋₊ (fun u =>
                ACubeDataSpec.aValue s m (fun n => (a j n : ℂ) -
                  CoreSpec.prefixAverage (N j) (a j).toArithmeticSequence) (u : ℤ)))
              atTop) ≤ ε m

end

end ArithmeticShiftLaws.EResidualCentreSpec
