import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowModification
import Mathlib.AlgebraicGeometry.FunctionField

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u

namespace Specs.GeoVolumeTwo.ChowLemma

def modification : Prop := Specs.SchemeFoundations.ChowModification.Statement.{u}

/-- The two generic stalks are the function fields. The isomorphism is
induced by the modification itself. -/
def integralModification : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (Z : Scheme.{u}) (hZ : IsIntegral Z) (π : Z ⟶ X) (U : X.Opens) (N : ℕ)
      (i : Z ⟶ (projectiveSpace (Spec A) N).left),
      IsProper π ∧ Surjective π ∧ Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧
      IsImmersion i ∧ i ≫ (projectiveSpace (Spec A) N).hom = π ≫ f ∧
      (IsProper f → IsClosedImmersion i) ∧
      π (genericPoint Z) = genericPoint X ∧ IsIso (π.stalkMap (genericPoint Z))

end Specs.GeoVolumeTwo.ChowLemma
