import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeComponentDimensions
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeDimensionAtPoint

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeComponentDimensions
open Specs.SchemeFoundations.SchemeDimensionAtPoint

namespace Specs.SchemeFoundations.DimensionAtPointComponents

universe u

/-- Open immersions preserve the dimension defined by open neighbourhoods. -/
def dimensionAtOpenImmersionType : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] (x : X),
    dimensionAtValue X x = dimensionAtValue Y (i x)

/-- On any affine neighbourhood, the point dimension is the finite maximum of the
dimensions of the reduced components through the point. A principal neighbourhood
attains it and avoids the other components. -/
def dimensionAtComponentsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (U : X.Opens) (_ : IsAffineOpen U) (x : U),
    ∃ (d : ℕ) (C : irreducibleComponents U.toScheme) (r : Γ(U.toScheme, ⊤)),
      x ∈ (C : Set U.toScheme) ∧
      dimensionAtValue X x.1 = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (componentIdeal U.toScheme C).subscheme = (d : WithBot ℕ∞) ∧
      (∀ D : irreducibleComponents U.toScheme, x ∈ (D : Set U.toScheme) →
        topologicalKrullDim (componentIdeal U.toScheme D).subscheme ≤ (d : WithBot ℕ∞)) ∧
      x ∈ U.toScheme.basicOpen r ∧
      topologicalKrullDim ↥(U.toScheme.basicOpen r) = (d : WithBot ℕ∞) ∧
      ∀ D : irreducibleComponents U.toScheme, x ∉ (D : Set U.toScheme) →
        Disjoint (↑(U.toScheme.basicOpen r) : Set U.toScheme) (D : Set U.toScheme)

end Specs.SchemeFoundations.DimensionAtPointComponents
