import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cocycle
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace IndexGeometry.TOP05.Lazard
open MvPowerSeries
universe u

abbrev Binary (A : Type u) [CommRing A] := MvPowerSeries (Fin 2) A

def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- The unit and symmetry axioms are expressed coefficientwise. -/
def IsLaw {A : Type u} [CommRing A] (F : Binary A) : Prop :=
  (∀ i, coeff (exponent i 0) F = if i = 1 then 1 else 0) ∧
  (∀ i j, coeff (exponent i j) F = coeff (exponent j i) F) ∧
  F.subst (S := A) ![F.subst (S := A) ![X (0 : Fin 3), X 1], X 2] =
    F.subst ![X (0 : Fin 3), F.subst ![X 1, X 2]]

def universalSeries : Binary Ring := map (Ideal.Quotient.mk relations) series

def universalType : Prop :=
  ∀ {A : Type u} [CommRing A] (F : Binary A),
    IsLaw F ↔ ∃! f : Ring →+* A, map f universalSeries = F

/-- X n has weight n+1. -/
abbrev Coordinates (A : Type*) [CommRing A] := MvPolynomial ℕ A

def products (i : ℕ) : Submodule ℤ Ring :=
  Submodule.span ℤ {z | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b = i ∧
    ∃ x ∈ weightPiece a, ∃ y ∈ weightPiece b, z = x*y}

def indecomposableType : Prop :=
  ∀ i : ℕ, 0 < i → ∃ g ∈ weightPiece i,
    ∀ x ∈ weightPiece i, ∃! n : ℤ, x - n • g ∈ products i

def logarithm : PowerSeries (Coordinates ℚ) :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | 1 => 1
    | k+2 => MvPolynomial.X k

def IsLogChart (f : Ring →+* Coordinates ℚ) : Prop :=
  Function.Injective f ∧
  (∀ p, ∃ n : ℕ, 0 < n ∧ ∃ x, f x = n • p) ∧
  (∀ i, ∀ x ∈ weightPiece i, (f x).IsWeightedHomogeneous Nat.succ i) ∧
  logarithm.subst (map f universalSeries) =
    logarithm.subst (X (0 : Fin 2)) + logarithm.subst (X (1 : Fin 2))

def rationalProducts : Ideal (Coordinates ℚ) :=
  (Ideal.span (Set.range MvPolynomial.X)) ^ 2

def polynomialType : Prop :=
  ∃ f : Ring →+* Coordinates ℚ, IsLogChart f ∧
    ∃ e : Coordinates ℤ ≃+* Ring,
      (∀ i x, x ∈ weightPiece i ↔ (e.symm x).IsWeightedHomogeneous Nat.succ i) ∧
      ∀ k : ℕ, f (e (MvPolynomial.X k)) -
        d (k+1) • MvPolynomial.X k ∈ rationalProducts

end IndexGeometry.TOP05.Lazard
