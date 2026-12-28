import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

/-! Filteredness in FND08-C02-06. The bound counts arrows, including identities.
No nonemptiness hypothesis is imposed on the shape or family. -/

open CategoryTheory
namespace Specs.JointFoundations.FND08

universe w v u i j

def FilteredType := ∀ (I : Type u) [Category.{v} I], Prop

abbrev Filtered (I : Type u) [Category.{v} I] : Prop := IsFiltered I

def CardinalFilteredType :=
  ∀ (I : Type u) [Category.{v} I] (κ : Cardinal.{w}) [Fact κ.IsRegular], Prop

abbrev CardinalFiltered (I : Type u) [Category.{v} I] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop := IsCardinalFiltered I κ

attribute [local instance] Cardinal.fact_isRegular_aleph0

def cardinalFiltered_aleph0_iffType : Prop :=
  ∀ (I : Type u) [Category.{v} I], CardinalFiltered I Cardinal.aleph0.{w} ↔ Filtered I

def cardinalFiltered_coconeType : Prop :=
  ∀ {I : Type u} [Category.{v} I] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] {J : Type i} [Category.{j} J] (F : J ⥤ I),
    HasCardinalLT (Arrow J) κ → Nonempty (Cocones F)

def cardinalFiltered_commonTargetType : Prop :=
  ∀ {I : Type u} [Category.{v} I] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] {A : Type i} (X : A → I),
    HasCardinalLT A κ → ∃ t : I, Nonempty (∀ a, X a ⟶ t)

def cardinalFiltered_equalizeType : Prop :=
  ∀ {I : Type u} [Category.{v} I] {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] {A : Type i} {X : A → I} {t : I}
    (f g : ∀ a, X a ⟶ t), HasCardinalLT A κ →
    ∃ (s : I) (p : t ⟶ s), ∀ a, f a ≫ p = g a ≫ p

end Specs.JointFoundations.FND08
