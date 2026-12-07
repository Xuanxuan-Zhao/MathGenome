import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeMorphisms
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u v

namespace Specs.SchemeFoundations.FinitenessLocalCriteria

open Specs.SchemeFoundations.FiniteTypeMorphisms (isOfFiniteTypeValue)

def finitenessCriteriaType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (LocallyOfFiniteType f ↔
      ∀ x : X, ∃ (V : Y.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1)
        (e : U.1 ≤ f ⁻¹ᵁ V.1), (f.appLE V U e).hom.FiniteType) ∧
    (LocallyOfFiniteType f →
      ∀ (V : Y.Opens) (U : X.Opens), IsAffineOpen V → IsAffineOpen U →
        ∀ e : U ≤ f ⁻¹ᵁ V, (f.appLE V U e).hom.FiniteType) ∧
    (QuasiCompact f ↔ ∀ V : Y.Opens, IsAffineOpen V → IsCompact (f ⁻¹ᵁ V : Set X)) ∧
    (QuasiCompact f → ∀ V : Y.Opens, IsCompact (V : Set Y) → IsCompact (f ⁻¹ᵁ V : Set X)) ∧
    (isOfFiniteTypeValue f ↔ LocallyOfFiniteType f ∧ QuasiCompact f) ∧
    (IsFinite f ↔ IsAffineHom f ∧ ∀ (V : Y.Opens), IsAffineOpen V →
      letI := (f.app V).hom.toAlgebra
      Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V))

def finitenessIffAffineCoverType : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (V : ι → Y.affineOpens), (⨆ i, (V i).1) = ⊤ →
    (LocallyOfFiniteType f ↔ ∀ i, LocallyOfFiniteType (f ∣_ (V i).1)) ∧
    (QuasiCompact f ↔ ∀ i, IsCompact (f ⁻¹ᵁ (V i).1 : Set X)) ∧
    (isOfFiniteTypeValue f ↔ ∀ i, isOfFiniteTypeValue (f ∣_ (V i).1)) ∧
    (IsFinite f ↔ ∀ i, IsAffineOpen (f ⁻¹ᵁ (V i).1) ∧
      letI := (f.app (V i).1).hom.toAlgebra
      Module.Finite Γ(Y, (V i).1) Γ(X, f ⁻¹ᵁ (V i).1))

def finitenessCompType : Prop :=
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    (LocallyOfFiniteType f → LocallyOfFiniteType g → LocallyOfFiniteType (f ≫ g)) ∧
    (QuasiCompact f → QuasiCompact g → QuasiCompact (f ≫ g)) ∧
    (isOfFiniteTypeValue f → isOfFiniteTypeValue g → isOfFiniteTypeValue (f ≫ g)) ∧
    (IsFinite f → IsFinite g → IsFinite (f ≫ g))

def finitenessBaseChangeType : Prop :=
  ∀ {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T}, IsPullback p q f g →
    (LocallyOfFiniteType f → LocallyOfFiniteType q) ∧
    (QuasiCompact f → QuasiCompact q) ∧
    (isOfFiniteTypeValue f → isOfFiniteTypeValue q) ∧
    (IsFinite f → IsFinite q)

end Specs.SchemeFoundations.FinitenessLocalCriteria
