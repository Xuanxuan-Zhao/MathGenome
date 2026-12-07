import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineSets

namespace Specs.SchemeFoundations.StrongNullstellensatz

open Specs.SchemeFoundations.ClassicalAffineSets

universe u v

/-- The intersection of the maximal ideals containing `J` is its radical. -/
def RadicalEqSInfMaximal : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (J : Ideal A),
    J.radical = sInf { M : Ideal A | J ≤ M ∧ M.IsMaximal }

/-- The vanishing ideal of a polynomial zero locus is the radical of the given ideal. -/
def VanishingIdealZeroLocusEqRadical : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) (J : Ideal (MvPolynomial (Fin n) k)),
    MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k J) = J.radical

/-- Zero loci and vanishing ideals give inverse correspondences that reverse inclusion. -/
def ClosedSetCorrespondence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ),
    (∀ Z : AlgebraicSet k n,
      (MvPolynomial.vanishingIdeal k Z.carrier).IsRadical ∧
        AlgebraicSet.ofIdeal (MvPolynomial.vanishingIdeal k Z.carrier) = Z) ∧
    (∀ J : Ideal (MvPolynomial (Fin n) k), J.IsRadical →
      MvPolynomial.vanishingIdeal k (AlgebraicSet.ofIdeal J).carrier = J) ∧
    (∀ Z W : AlgebraicSet k n, Z.carrier ⊆ W.carrier ↔
      MvPolynomial.vanishingIdeal k W.carrier ≤ MvPolynomial.vanishingIdeal k Z.carrier) ∧
    (∀ I J : Ideal (MvPolynomial (Fin n) k), I.IsRadical → J.IsRadical →
      (I ≤ J ↔ (AlgebraicSet.ofIdeal J).carrier ⊆ (AlgebraicSet.ofIdeal I).carrier))

end Specs.SchemeFoundations.StrongNullstellensatz
