import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.ChowModification

/-- Chow modification over an affine Noetherian base (GEO-01, COH05-CHOW). -/
def Statement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (X' : Scheme.{u}) (π : X' ⟶ X) (U : X.Opens) (N : ℕ)
      (i : X' ⟶ (RelativeProjectiveSpace.projectiveSpace (Spec A) N).left),
      IsProper π ∧ Surjective π ∧ Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧
        IsImmersion i ∧ i ≫ (RelativeProjectiveSpace.projectiveSpace (Spec A) N).hom = π ≫ f ∧
        (IsProper f → IsClosedImmersion i)

end Specs.SchemeFoundations.ChowModification
