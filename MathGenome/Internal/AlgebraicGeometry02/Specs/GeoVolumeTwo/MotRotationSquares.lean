import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Rotation.Squares

def transpose (C : SSet.{u}) : Arr (Arr C) ⟶ Arr (Arr C) :=
  curry (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
    uncurry (uncurry (𝟙 (Arr (Arr C))))))

def Expected.rotations : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C → ∀ {z : Vertex C}, Zero z →
    (∃ R, CofiberRotation z R) ∧ (∃ F, FiberRotation z F)

def Expected.pasting : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C →
    ∀ t : Vertex (Mapping Δ[2] (Arr C)),
      let s := fun j => (edgeRestriction (Arr C) j).app _ t
      (Pushout (s 2) → Pushout (s 0) → Pushout (s 1)) ∧
      (Pullback (s 2) → Pullback (s 0) → Pullback (s 1))

def Expected.transposition : Prop :=
  ∀ {C : SSet.{u}} (s : Vertex (Arr (Arr C))),
    (Pushout s ↔ Pushout ((transpose C).app _ s)) ∧
    (Pullback s ↔ Pullback ((transpose C).app _ s))

end GeoVolumeTwo.Mot.Rotation.Squares
