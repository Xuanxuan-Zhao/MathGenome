import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories

/-! Shared FND-08 conventions. These abbreviations keep all Mathlib
projections, laws and instances available by definitional reduction. -/

open CategoryTheory Opposite
namespace JointFoundations.FND08

universe w v u v' u'

abbrev CategoryData (C : Type u) : Type (max u (v + 1)) :=
  Category.{v} C

abbrev Identity {C : Type u} [Category.{v} C] (X : C) : X ⟶ X :=
  𝟙 X

abbrev Compose {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z :=
  f ≫ g

abbrev OppositeCategory (C : Type u) : Type u :=
  Cᵒᵖ

abbrev OppositeArrow {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : op Y ⟶ op X :=
  f.op

abbrev Isomorphism {C : Type u} [Category.{v} C] (X Y : C) : Type v :=
  X ≅ Y

abbrev IsMono {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Mono f

abbrev IsEpi {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Epi f

abbrev Functors (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] : Type (max u v u' v') :=
  C ⥤ D

abbrev Transformations {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F G : C ⥤ D) : Type (max u v') :=
  F ⟶ G

abbrev IsFull {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  F.Full

abbrev IsFaithful {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  F.Faithful

abbrev IsEssSurj {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  F.EssSurj

abbrev QuasiInverse {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Type (max u v u' v') :=
  Σ G : D ⥤ C, (𝟭 C ≅ F ⋙ G) × (G ⋙ F ≅ 𝟭 D)

abbrev HasQuasiInverse {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  Nonempty (QuasiInverse F)

-- Keep the size universe w explicit even though the predicate returns Prop.
abbrev SmallAt :
    let _ := Type w
    ∀ (C : Type u) [Category.{v} C], Prop :=
  fun C [_inst : Category.{v} C] =>
    Small.{w} C ∧ Small.{w} (Σ X Y : C, X ⟶ Y)

abbrev LocallySmallAt :
    let _ := Type w
    ∀ (C : Type u) [Category.{v} C], Prop :=
  fun C [_inst : Category.{v} C] =>
    LocallySmall.{w} C

abbrev Presheaves (C : Type u) [Category.{v} C] : Type (max u v (w + 1)) :=
  Cᵒᵖ ⥤ Type w

abbrev EnlargeSets : Type w ⥤ Type (max w u) :=
  uliftFunctor.{u, w}

noncomputable abbrev ChooseFamily {I : Type u} {P : I → Type v} (h : ∀ i, Nonempty (P i)) : (i : I) → P i :=
  fun i => Classical.choice (h i)

variable {C : Type u} [Category.{v} C]

theorem opposite_compose {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    OppositeArrow (Compose f g) = Compose (OppositeArrow g) (OppositeArrow f) :=
  rfl

/-- Fixing endpoints embeds a hom set in the set of all arrows. -/
theorem SmallAt.locallySmall (h : SmallAt.{w} C) : LocallySmallAt.{w} C where
  hom_small X Y := by
    have := h.2
    exact small_of_injective (f := fun f : X ⟶ Y =>
      (⟨X, Y, f⟩ : Σ A B : C, A ⟶ B)) (by
        intro f g he
        cases he
        rfl)

end JointFoundations.FND08
