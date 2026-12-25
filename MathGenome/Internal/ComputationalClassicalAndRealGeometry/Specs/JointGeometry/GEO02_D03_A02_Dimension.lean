import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.FiniteType

namespace JointGeometry.Specs.GEO02_D03_A02_Dimension

universe u v

/-- The dimension formula for a prime in an affine domain over a field. -/
def affinePrimeDimensionType : Prop :=
  ∀ (K : Type u) (A : Type v) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (P : Ideal A) [P.IsPrime],
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A

/-- The height of a prime plus its quotient dimension counts the variables. -/
def polynomialPrimeDimensionType : Prop :=
  ∀ (K : Type u) (σ : Type v) [Field K] [Finite σ]
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime],
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ K ⧸ P) = Nat.card σ

/-- For nested primes, the height in the smaller prime's quotient is the
relative dimension, and adds to the smaller prime's height. -/
def relativePrimeDimensionType : Prop :=
  ∀ (K : Type u) (A : Type v) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A]
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (_ : P ≤ Q),
    ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) + ringKrullDim (A ⧸ Q) =
      ringKrullDim (A ⧸ P) ∧
    P.height + (Q.map (Ideal.Quotient.mk P)).height = Q.height

/-- In an equidimensional affine algebra the codimension of a nonempty
closed subset is its dimension subtracted from the ambient dimension.
Ideal height measures the minimum prime height on the closed subset. -/
def equidimensionalCodimensionType : Prop :=
  ∀ (K : Type u) (A : Type v) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) (d e : ℕ),
    I ≠ ⊤ →
    ringKrullDim A = d →
    (∀ P ∈ minimalPrimes A, ringKrullDim (A ⧸ P) = d) →
    ringKrullDim (A ⧸ I) = e →
    I.height = (d - e : ℕ)

end JointGeometry.Specs.GEO02_D03_A02_Dimension
