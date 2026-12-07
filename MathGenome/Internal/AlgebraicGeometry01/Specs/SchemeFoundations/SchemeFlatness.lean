import Mathlib.AlgebraicGeometry.Morphisms.Flat

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace Specs.SchemeFoundations.SchemeFlatness

/-- Flatness tested on every compatible pair of affine opens. -/
def flatIffAffineMaps : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    Flat f ↔ ∀ (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1),
      RingHom.Flat (f.appLE U.1 V.1 e).hom

/-- Flatness tested on any compatible family of affine pairs covering the source. -/
def flatIffAffineCover : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (U : ι → Y.affineOpens) (V : ι → X.affineOpens) (e : ∀ i, (V i).1 ≤ f ⁻¹ᵁ (U i).1),
    (∀ x : X, ∃ i, x ∈ (V i).1) →
      (Flat f ↔ ∀ i, RingHom.Flat (f.appLE (U i).1 (V i).1 (e i)).hom)

/-- Flatness tested on the local ring map at every source point. -/
def flatIffStalkMaps : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    Flat f ↔ ∀ x : X, RingHom.Flat (f.stalkMap x).hom

/-- The composite of two flat scheme morphisms is flat. -/
def flatComp : Prop :=
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), Flat f → Flat g → Flat (f ≫ g)

/-- Pullback along any base morphism preserves flatness. -/
def flatBaseChange : Prop :=
  ∀ {X T S W : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : W ⟶ X} {q : W ⟶ T},
    IsPullback p q f g → Flat f → Flat q

end Specs.SchemeFoundations.SchemeFlatness
