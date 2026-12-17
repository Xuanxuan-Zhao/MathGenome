import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Germs
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeSpaces
import Mathlib.LinearAlgebra.Multilinear.Basic

namespace ArithmeticShiftLaws.TailTableSpec

open CoreSpec GermsSpec PrimeSpacesSpec

/-- Multilinearity in the exceptional prime coordinates, with values linear in the tail. -/
abbrev TailTable (F : ℕ → ℂ) (Q : Finset ℕ) :=
  MultilinearMap ℂ (fun p : Q => PrimeSpace F p.val) (RowDual F →ₗ[ℂ] ℂ)

/-- The values that determine the table on tuples of prime-power labels. -/
def IsTailTable (F : ℕ → ℂ) (Q : Finset ℕ) (T : TailTable F Q) : Prop :=
  ∀ (s : ℕ) (hs : 0 < s), SupportedOnPrimes s Q → ∀ w : RowDual F,
    T (fun p => primeSpaceLabel F p.val (primeExponent p.val s)) w = w (row F ⟨s, hs⟩)

abbrev TailTableType := type_of% TailTable
abbrev IsTailTableType := type_of% IsTailTable

def existsUnique_tailTableStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F < ⊤ →
    ∀ (Q : Finset ℕ), (Q : Set ℕ) = exceptionalPrimes F → ∃! T : TailTable F Q, IsTailTable F Q T

end ArithmeticShiftLaws.TailTableSpec
