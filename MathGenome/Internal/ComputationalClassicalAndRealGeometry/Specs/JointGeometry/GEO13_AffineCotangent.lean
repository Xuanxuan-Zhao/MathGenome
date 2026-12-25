import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.FiniteType

namespace Specs.JointGeometry.AffineCotangent

open RealAffine
noncomputable section

/-- The linear coefficients after translating the origin to the point. -/
def linearPart {n : ℕ} (x : Point n) (p : Poly n) : Point n :=
  fun i => MvPolynomial.eval x (MvPolynomial.pderiv i p)

abbrev linearPartType := ∀ {n : ℕ}, Point n → Poly n → Point n

/-- An evaluation map on a polynomial ring descends precisely at a zero of the relations. -/
def quotientPoint {n : ℕ} (I : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus I) :
    realPoints (Poly n ⧸ I) :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) (fun p hp => hx p hp)

abbrev quotientPointType :=
  ∀ {n : ℕ} (I : Ideal (Poly n)) (x : Point n), x ∈ zeroLocus I → realPoints (Poly n ⧸ I)

abbrev cotangentComparison : Prop :=
  ∀ {n : ℕ} (I : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus I),
    let L := localRingAt (quotientPoint I x hx)
    ∃ e : ((Point n) ⧸ jacobianRows I x) ≃ₗ[ℝ] IsLocalRing.CotangentSpace L,
      ∀ (p : Poly n), MvPolynomial.eval x p = 0 →
        ∃ z : IsLocalRing.maximalIdeal L,
          z.val = algebraMap (Poly n ⧸ I) L (Ideal.Quotient.mk I p) ∧
          e (Submodule.Quotient.mk (linearPart x p)) = IsLocalRing.toCotangentSpace L z

abbrev regularJacobianCriterion : Prop :=
  ∀ {n : ℕ} (I : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus I),
    IsRegularLocalRing (localRingAt (quotientPoint I x hx)) ↔
      (jacobianRank I x : WithBot ℕ∞) + localDimension (quotientPoint I x hx) = n

abbrev regularRealLocusCriterion : Prop :=
  ∀ {n : ℕ} {X : Set (Point n)} (x : X),
    IsRegularLocalRing (localRingAt (evalPoint x)) ↔ isNonsingularAt x

abbrev dimensionAtRealPoint : Prop :=
  ∀ (A : Type*) [CommRing A] [Algebra ℝ A] [Algebra.FiniteType ℝ A] [IsDomain A]
    (φ : realPoints A), localDimension φ = ringKrullDim A

/-- Each polynomial in the finite family is an expected-codimension Jacobian minor.
The family cuts out the singular locus inside the real zero set of the presentation. -/
abbrev singularLocusByMinors : Prop :=
  ∀ {n : ℕ} (I : Ideal (Poly n)) [IsDomain (Poly n ⧸ I)],
    ∃ c : ℕ, (c : WithBot ℕ∞) + ringKrullDim (Poly n ⧸ I) = n ∧
      ∃ s : Finset (Poly n),
        (∀ b ∈ s, ∃ (f : Fin c → I) (j : Fin c ↪ Fin n),
          b = Matrix.det (fun a k => MvPolynomial.pderiv (j k) (f a).val)) ∧
        ∀ (x : Point n) (hx : x ∈ zeroLocus I),
          (¬ IsRegularLocalRing (localRingAt (quotientPoint I x hx))) ↔ x ∈ zeroLocus s

/-- At a regular real point, polynomial relations with independent differentials
generate the localized defining ideal in the ambient polynomial local ring. -/
abbrev independentLocalEquations : Prop :=
  ∀ {n : ℕ} (I : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus I),
    IsRegularLocalRing (localRingAt (quotientPoint I x hx)) →
      let L := localRingAt (MvPolynomial.aeval x)
      ∃ (f : Fin (jacobianRank I x) → I),
        Ideal.map (algebraMap (Poly n) L) I =
          Ideal.span (Set.range fun a => algebraMap (Poly n) L (f a).val) ∧
        LinearIndependent ℝ (fun a => linearPart x (f a).val)

end
end Specs.JointGeometry.AffineCotangent
