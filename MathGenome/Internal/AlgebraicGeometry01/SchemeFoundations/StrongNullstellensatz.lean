import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalAffineSets
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.StrongNullstellensatz

namespace SchemeFoundations.StrongNullstellensatz

open SchemeFoundations.ClassicalAffineSets

universe u v

/-- In a finite-type algebra over a field, the radical of any ideal is the
intersection of the maximal ideals containing it. -/
theorem radical_eq_sInf_maximal (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (J : Ideal A) :
    J.radical = sInf { M : Ideal A | J ≤ M ∧ M.IsMaximal } := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  exact Ideal.radical_eq_jacobson J

/-- Over an algebraically closed field, the vanishing ideal of a polynomial
zero locus recovers the radical of the defining ideal. -/
theorem vanishingIdeal_zeroLocus_eq_radical (k : Type u) [Field k] [IsAlgClosed k]
    (n : ℕ) (J : Ideal (MvPolynomial (Fin n) k)) :
    MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k J) = J.radical :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J

/-- The zero-locus and vanishing-ideal maps are inverse and reverse inclusions. -/
theorem closedSetCorrespondence :
    Specs.SchemeFoundations.StrongNullstellensatz.ClosedSetCorrespondence.{u} := by
  intro k _ _ n
  have ideal_inverse (J : Ideal (MvPolynomial (Fin n) k)) (hJ : J.IsRadical) :
      MvPolynomial.vanishingIdeal k (AlgebraicSet.ofIdeal J).carrier = J :=
    (vanishingIdeal_zeroLocus_eq_radical k n J).trans hJ.radical
  have set_inverse (Z : AlgebraicSet k n) :
      AlgebraicSet.ofIdeal (MvPolynomial.vanishingIdeal k Z.carrier) = Z := by
    have carrier_injective : Function.Injective (fun W : AlgebraicSet k n => W.carrier) := by
      rintro ⟨S, _⟩ ⟨T, _⟩ h
      cases h
      rfl
    apply carrier_injective
    change MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k Z.carrier) = Z.carrier
    obtain ⟨J, hJ⟩ := Z.isZeroLocus
    rw [← hJ]
    exact le_antisymm
      (MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus J))
      (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  refine ⟨?_, ideal_inverse, ?_, ?_⟩
  · intro Z
    refine ⟨?_, set_inverse Z⟩
    obtain ⟨J, hJ⟩ := Z.isZeroLocus
    rw [← hJ, vanishingIdeal_zeroLocus_eq_radical]
    exact Ideal.radical_isRadical J
  · intro Z W
    constructor
    · exact MvPolynomial.vanishingIdeal_anti_mono
    · intro h
      have hzero := MvPolynomial.zeroLocus_anti_mono (K := k) h
      change (AlgebraicSet.ofIdeal (MvPolynomial.vanishingIdeal k Z.carrier)).carrier ⊆
        (AlgebraicSet.ofIdeal (MvPolynomial.vanishingIdeal k W.carrier)).carrier at hzero
      simpa only [set_inverse] using hzero
  · intro I J _ hJ
    change I ≤ J ↔ MvPolynomial.zeroLocus k J ⊆ MvPolynomial.zeroLocus k I
    rw [MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal, vanishingIdeal_zeroLocus_eq_radical,
      hJ.radical]

end SchemeFoundations.StrongNullstellensatz
