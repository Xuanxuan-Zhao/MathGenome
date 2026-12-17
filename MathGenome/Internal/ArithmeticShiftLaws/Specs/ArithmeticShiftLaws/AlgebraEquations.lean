import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

namespace ArithmeticShiftLaws.AlgebraEquationsSpec

noncomputable section

/-- The parameter `d` describes dimension `d + 1`, with unit at index zero. -/
abbrev Coordinate (d : ℕ) := Fin (d + 1)

abbrev MultiplicationVariable (d : ℕ) :=
  Coordinate d × Coordinate d × Coordinate d

/-- Indices for commutativity, associativity, and the left unit law, respectively. -/
abbrev AlgebraEquationIndex (d : ℕ) :=
  MultiplicationVariable d ⊕
    (Coordinate d × Coordinate d × Coordinate d × Coordinate d) ⊕
    (Coordinate d × Coordinate d)

/-- Polynomial relations for a commutative associative multiplication with unit at index zero. -/
def algebraEquation (d : ℕ) :
    AlgebraEquationIndex d → MvPolynomial (MultiplicationVariable d) ℚ
  | .inl (i, j, k) => .X (i, j, k) - .X (j, i, k)
  | .inr (.inl (i, j, k, l)) =>
      (∑ a : Coordinate d, .X (i, j, a) * .X (a, k, l)) -
        ∑ a : Coordinate d, .X (j, k, a) * .X (i, a, l)
  | .inr (.inr (i, k)) => .X (0, i, k) - (if i = k then 1 else 0)

/-- The coordinates of the product of two basis vectors. -/
def basisMultiplication {d : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (b : Module.Basis (Coordinate d) ℂ A) (v : MultiplicationVariable d) : ℂ :=
  b.repr (b v.1 * b v.2.1) v.2.2

/-- Variables for the multiplication, linear form, and prime-power labels. -/
abbrev ObservationVariable (d : ℕ) :=
  MultiplicationVariable d ⊕ Coordinate d ⊕ (ℕ × ℕ × Coordinate d)

/-- Combine three blocks of coefficients into an assignment to the observation variables. -/
def observationAssignment {d : ℕ} (c : MultiplicationVariable d → ℂ)
    (l : Coordinate d → ℂ) (v : ℕ → ℕ → Coordinate d → ℂ) :
    ObservationVariable d → ℂ
  | .inl t => c t
  | .inr (.inl i) => l i
  | .inr (.inr (p, k, i)) => v p k i

/-- The scalar observation at a fixed integer, formed by multiplying its exact
prime-power labels in ascending prime order. The empty product starts at the unit. -/
def observationPolynomial (d n : ℕ) : MvPolynomial (ObservationVariable d) ℚ :=
  let prodCoords := (n.primeFactors.sort (· ≤ ·)).foldr
    (fun p w k => ∑ i : Coordinate d, ∑ j : Coordinate d,
      MvPolynomial.X (.inr (.inr (p, CoreSpec.primeExponent p n, i))) *
        w j * MvPolynomial.X (.inl (i, j, k)))
    (fun k => if k = (0 : Coordinate d) then 1 else 0)
  ∑ k : Coordinate d, MvPolynomial.X (.inr (.inl k)) * prodCoords k

def exists_unitBasisStatement : Prop :=
  ∀ (d : ℕ) {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A],
    Module.finrank ℂ A = d + 1 → ∃ b : Module.Basis (Coordinate d) ℂ A, b 0 = 1

def basisMultiplication_satisfiesStatement : Prop :=
  ∀ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (b : Module.Basis (Coordinate d) ℂ A), b 0 = 1 →
    ∀ e, MvPolynomial.aeval (basisMultiplication b) (algebraEquation d e) = 0

def realize_algebraEquationsStatement : Prop :=
  ∀ {d : ℕ} (c : MultiplicationVariable d → ℂ),
    (∀ e, MvPolynomial.aeval c (algebraEquation d e) = 0) →
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
      (b : Module.Basis (Coordinate d) ℂ A), b 0 = 1 ∧ basisMultiplication b = c

def observationPolynomial_evalStatement : Prop :=
  ∀ {d : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (b : Module.Basis (Coordinate d) ℂ A), b 0 = 1 →
    ∀ (L : A →ₗ[ℂ] ℂ) (label : ℕ → ℕ → A) (n : ℕ),
      MvPolynomial.aeval
        (observationAssignment (basisMultiplication b) (fun i => L (b i))
          (fun p k i => b.repr (label p k) i)) (observationPolynomial d n) =
        L (PrimePartsSpec.primePowerProduct ∅ label n)

def representationOn_iff_algebraEquationsStatement : Prop :=
  ∀ (d : ℕ) (S : Set ℕ) (F : ℕ → ℂ),
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A),
      Module.finrank ℂ A = d + 1 ∧
      ∃ (V : ℕ → A) (L : A →ₗ[ℂ] ℂ), CoreSpec.IsMultiplicative V ∧
        ∀ n ∈ S, 0 < n → F n = L (V n)) ↔
    (∃ (c : MultiplicationVariable d → ℂ) (l : Coordinate d → ℂ)
      (v : ℕ → ℕ → Coordinate d → ℂ),
      (∀ e, MvPolynomial.aeval c (algebraEquation d e) = 0) ∧
      ∀ n ∈ S, 0 < n →
        MvPolynomial.aeval (observationAssignment c l v) (observationPolynomial d n) = F n)

abbrev algebraEquationType := type_of% @algebraEquation
abbrev basisMultiplicationType := type_of% @basisMultiplication
abbrev observationAssignmentType := type_of% @observationAssignment
abbrev observationPolynomialType := type_of% @observationPolynomial

end

end ArithmeticShiftLaws.AlgebraEquationsSpec
