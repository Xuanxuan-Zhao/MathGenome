import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StackData
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Stacks
open scoped CategoryTheory.Obj
universe u
namespace Specs.GeoVolumeTwo.DesTorsors

/-- Smoothness gives local finite presentation, and affineness gives
quasi-compactness and quasi-separatedness. -/
def geometry : Prop :=
  ∀ {S : Scheme.{u}} {G : Over S} [GrpObj G] [Smooth G.hom] [IsAffineHom G.hom]
    (D : Bundle G), D.Principal →
    IsAffineHom D.π.left ∧ Smooth D.π.left ∧ Surjective D.π.left ∧
    (IsFinite G.hom → Etale G.hom → Etale D.π.left) ∧ D.TrivialOn D.π ∧
    ∀ {V : Over S} (p q : V ⟶ D.P), p ≫ D.π = q ≫ D.π →
      ∃! g : V ⟶ G, D.act p g = q

def descent : Prop :=
  ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] [IsSeparated X.hom],
    (quotientSystem G X).Fpqc ∧ (quotientSystem G X).Fppf

end Specs.GeoVolumeTwo.DesTorsors
