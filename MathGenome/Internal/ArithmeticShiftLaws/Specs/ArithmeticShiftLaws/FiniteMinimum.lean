import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FitEquations
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailTable

open scoped BigOperators

namespace ArithmeticShiftLaws.FiniteMinimumSpec

open CoreSpec GermsSpec PrimeSpacesSpec FitSystemSpec FitEquationsSpec TailTableSpec

/-- The minimum is attained by a fit system for the canonical data, and lies
between the coprime rank and the dimension of the exceptional reconstruction. -/
def finiteMinimumStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F < ⊤ →
    ∀ (I : IntrinsicData F) (Q : Finset ℕ) (T : FitTable F Q),
      (Q : Set ℕ) = exceptionalPrimes F → IsTailTable F Q T →
      ∃ k : ℕ, (k : ℕ∞) = minimumDimension F ∧ coprimeRank F ≤ (k : ℕ∞) ∧
        (k : ℕ∞) ≤ tailRank F * (↑(∏ p ∈ Q, Module.finrank ℂ (PrimeSpace F p)) : ℕ∞) ∧
        IsLeast {m : ℕ | ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
          (_ : FiniteDimensional ℂ A),
          Nonempty (FitSystem F I Q T A) ∧ Module.finrank ℂ A = m} k

/-- The least solvable ambient dimension in the finite family of polynomial
systems is the minimum. The indices d and s encode dimensions d + 1 and s + 1
of the algebra and its common-unit subalgebra. -/
def finiteMinimumByEquationsStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F < ⊤ →
    ∀ (I : IntrinsicData F) (Q : Finset ℕ) (T : FitTable F Q),
      (Q : Set ℕ) = exceptionalPrimes F → IsTailTable F Q T →
      ∀ (β : Module.Basis (Fin (Module.finrank ℂ (RowDual F))) ℂ (RowDual F))
        (ε : ∀ p : Q, Module.Basis (Fin (Module.finrank ℂ (PrimeSpace F p.val))) ℂ
          (PrimeSpace F p.val)),
      ∃ k : ℕ, (k : ℕ∞) = minimumDimension F ∧
        IsLeast {m : ℕ | ∃ d ∈ Finset.range
            (Module.finrank ℂ (RowDual F) * ∏ p ∈ Q, Module.finrank ℂ (PrimeSpace F p)),
          m = d + 1 ∧ coprimeRank F ≤ (m : ℕ∞) ∧
          ∃ s ∈ Finset.range (d + 1), ∃ h : s ≤ d,
            ∃ z : FitVariable d s (Module.finrank ℂ (RowDual F)) Q
                (fun p => Module.finrank ℂ (PrimeSpace F p.val)) → ℂ,
              ∀ r, MvPolynomial.aeval z (fitEquation I T h β ε r) = 0} k

end ArithmeticShiftLaws.FiniteMinimumSpec
