import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ChowLemma

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u

namespace Specs.GeoVolumeTwo.ETAA04

/-- Projective domination over an arbitrary affine base, with the same
immersion closed when the given scheme is proper. -/
def domination : Prop :=
  ∀ (R : Type u) [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
    IsSeparated f → QuasiCompact f → LocallyOfFiniteType f →
    ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (n : ℕ)
      (i : Z ⟶ (projectiveSpace (Spec (CommRingCat.of R)) n).left),
      IsProper p ∧ Surjective p ∧ IsImmersion i ∧
      i ≫ (projectiveSpace (Spec (CommRingCat.of R)) n).hom = p ≫ f ∧
      (IsProper f → IsClosedImmersion i)

end Specs.GeoVolumeTwo.ETAA04
