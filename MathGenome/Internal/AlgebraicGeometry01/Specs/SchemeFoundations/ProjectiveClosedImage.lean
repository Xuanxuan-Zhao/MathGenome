import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.EmptyProjectiveSpectrum

/-! The affine closed-image argument in GEO-01, Theorem 6.10. -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Specs.SchemeFoundations.ProjectiveClosedImage

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- After the affine comparison, the image of the closed locus cut out by a
homogeneous ideal misses a prime exactly when a positive component of the
quotient ring vanishes after tensoring with its residue field. -/
def PointCriterionStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ)
    (e : RelativeProjectiveSpace.projectiveSpace (Spec A) n ≅
      RelativeProjectiveSpace.affineProj A n)
    (I : HomogeneousIdeal (RelativeProjectiveSpace.grading A n))
    (p : PrimeSpectrum A),
    p ∉ (RelativeProjectiveSpace.projectiveSpace (Spec A) n).hom ''
      (e.hom.left ⁻¹' ProjectiveSpectrum.zeroLocus (RelativeProjectiveSpace.grading A n)
        (I : Set (MvPolynomial (Fin (n + 1)) A))) ↔
      ∃ N > 0, Subsingleton (EmptyProjectiveSpectrum.quotientGrade I N
        ⊗[A] p.asIdeal.ResidueField)

/-- The projection of relative projective space over any affine scheme sends
closed sets to closed sets. -/
def ClosedMapStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ),
    IsClosedMap (RelativeProjectiveSpace.projectiveSpace (Spec A) n).hom

end Specs.SchemeFoundations.ProjectiveClosedImage
