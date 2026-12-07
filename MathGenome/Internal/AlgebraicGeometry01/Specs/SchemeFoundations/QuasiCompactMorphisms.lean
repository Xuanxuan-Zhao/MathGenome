import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u v

namespace Specs.SchemeFoundations.QuasiCompactMorphisms

/-- Quasi-compactness is equivalent to quasi-compactness of all affine-open preimages. -/
def quasiCompactIffAffineOpenPreimages : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    QuasiCompact f ↔ ∀ V : Y.Opens, IsAffineOpen V → IsCompact (f ⁻¹ᵁ V : Set X)

/-- The preimages can be tested on any affine open cover of the target. -/
def quasiCompactIffAffineCoverPreimages : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v} (V : ι → Y.Opens),
    (∀ i, IsAffineOpen (V i)) → (⨆ i, V i) = ⊤ →
      (QuasiCompact f ↔ ∀ i, IsCompact (f ⁻¹ᵁ V i : Set X))

/-- The preimage of a quasi-compact open under a quasi-compact morphism is quasi-compact. -/
def isCompactPreimage : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens),
    QuasiCompact f → IsCompact (V : Set Y) → IsCompact (f ⁻¹ᵁ V : Set X)

/-- Quasi-compact morphisms compose. -/
def quasiCompactComp : Prop :=
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    QuasiCompact f → QuasiCompact g → QuasiCompact (f ≫ g)

/-- In a pullback square over `S`, the projection to `T` is quasi-compact if `f` is. -/
def quasiCompactBaseChange : Prop :=
  ∀ {X S T P : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (p : P ⟶ X) (q : P ⟶ T),
    IsPullback p q f g → QuasiCompact f → QuasiCompact q

end Specs.SchemeFoundations.QuasiCompactMorphisms
