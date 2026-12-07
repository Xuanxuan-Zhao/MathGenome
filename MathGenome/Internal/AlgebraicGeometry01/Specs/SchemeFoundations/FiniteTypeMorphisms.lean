import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace Specs.SchemeFoundations.FiniteTypeMorphisms

/-- Finite type for a scheme morphism means locally of finite type and quasi-compact. -/
def isOfFiniteTypeValue {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  LocallyOfFiniteType f ∧ QuasiCompact f

def isOfFiniteTypeType : Type (u + 1) :=
  ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Prop

/-- At each source point there is a compatible pair of affine opens with a finite-type ring map. -/
def locallyOfFiniteTypeIffAffineNeighborhoodsType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), LocallyOfFiniteType f ↔
    ∀ x : X, ∃ (V : Y.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1)
      (e : U.1 ≤ f ⁻¹ᵁ V.1), (f.appLE V U e).hom.FiniteType

/-- The map from sections on the target affine to sections on the source affine is finite type. -/
def finiteTypeAppLEType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), LocallyOfFiniteType f →
    ∀ (V : Y.Opens) (U : X.Opens), IsAffineOpen V → IsAffineOpen U →
      ∀ e : U ≤ f ⁻¹ᵁ V, (f.appLE V U e).hom.FiniteType

/-- Local finite type can be checked by restricting over any affine open cover of the target. -/
def locallyOfFiniteTypeIffAffineCoverType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (V : ι → Y.affineOpens), (⨆ i, (V i).1) = ⊤ →
      (LocallyOfFiniteType f ↔ ∀ i, LocallyOfFiniteType (f ∣_ (V i).1))

def locallyOfFiniteTypeCompType : Prop :=
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    LocallyOfFiniteType f → LocallyOfFiniteType g → LocallyOfFiniteType (f ≫ g)

/-- The projection to the new base in any pullback square is locally of finite type. -/
def locallyOfFiniteTypeBaseChangeType : Prop :=
  ∀ {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T}, IsPullback p q f g →
      LocallyOfFiniteType f → LocallyOfFiniteType q

end Specs.SchemeFoundations.FiniteTypeMorphisms
