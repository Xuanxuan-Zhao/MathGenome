import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountingFunctions

open scoped BigOperators

namespace ArithmeticShiftLaws.OutsideSpanSpec

open CoreSpec CountingFunctionsSpec

/-- Finite complex linear combinations of scalar multiplicative functions on positive integers. -/
def InScalarMultiplicativeSpan (F : ℕ → ℂ) : Prop :=
  ∃ (t : ℕ) (c : Fin t → ℂ) (m : Fin t → ℕ → ℂ),
    (∀ j, IsMultiplicative (m j)) ∧
    EqOnPositive F (fun n => ∑ j, c j * m j n)

abbrev InScalarMultiplicativeSpanType := (ℕ → ℂ) → Prop

def lambdaK_primeBlocksStatement : Prop :=
  ∀ (k s : ℕ), 0 < k → ∀ Q : Fin s → Finset ℕ,
    (∀ i, IsPrimeSet (Q i)) → (∀ i, (Q i).card = k) →
    (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) →
    (∀ i, lambdaK k (∏ p ∈ Q i, p) ≠ 0) ∧
    (∀ S : Finset (Fin s), 2 ≤ S.card →
      lambdaK k (∏ i ∈ S, ∏ p ∈ Q i, p) = 0)

def lambdaK_not_mem_scalarMultiplicativeSpanStatement : Prop :=
  ∀ k : ℕ, 0 < k → ¬ InScalarMultiplicativeSpan (lambdaK k)

def log_not_mem_scalarMultiplicativeSpanStatement : Prop :=
  ¬ InScalarMultiplicativeSpan (fun n => (Real.log (n : ℝ) : ℂ))

end ArithmeticShiftLaws.OutsideSpanSpec
