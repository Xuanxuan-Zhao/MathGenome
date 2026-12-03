import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

open CategoryTheory Opposite

universe u

namespace KTheoryFoundations.Topology

/-- A nondegenerate simplex, with its shape retained for face operators. -/
structure NondegenerateFace (X : SSet.{u}) where
  shape : SimplexCategory
  label : X.obj (op shape)
  nondegenerate : label ∈ X.nonDegenerate shape.len

namespace NondegenerateFace

/-- An incidence is an injective operator whose restriction is the source simplex. -/
@[ext]
structure Hom {X : SSet.{u}} (a b : NondegenerateFace X) : Type u where
  inclusion : a.shape ⟶ b.shape
  mono_inclusion : Mono inclusion
  label_eq : X.map inclusion.op b.label = a.label

instance {X : SSet.{u}} : Category.{u} (NondegenerateFace X) where
  Hom := Hom
  id a := ⟨𝟙 a.shape, inferInstance, by simp⟩
  comp f g :=
    ⟨f.inclusion ≫ g.inclusion,
      by
        let := f.mono_inclusion
        let := g.mono_inclusion
        infer_instance,
      by rw [op_comp, Functor.map_comp_apply, g.label_eq, f.label_eq]⟩
  id_comp f := Hom.ext (Category.id_comp f.inclusion)
  comp_id f := Hom.ext (Category.comp_id f.inclusion)
  assoc f g h := Hom.ext (Category.assoc f.inclusion g.inclusion h.inclusion)

/-- The simplex operator of an incidence. -/
abbrev inclusion {X : SSet.{u}} {a b : NondegenerateFace X} (f : a ⟶ b) :
    a.shape ⟶ b.shape :=
  Hom.inclusion f

lemma mono_inclusion {X : SSet.{u}} {a b : NondegenerateFace X} (f : a ⟶ b) :
    Mono f.inclusion :=
  Hom.mono_inclusion f

lemma label_eq {X : SSet.{u}} {a b : NondegenerateFace X} (f : a ⟶ b) :
    X.map f.inclusion.op b.label = a.label :=
  Hom.label_eq f

end NondegenerateFace

/-- A rank is nondecreasing on arrows, and every equal-rank arrow is an identity
transported along equality of its endpoints. -/
structure IsCategoryRank {C : Type u} [Category.{u} C] (rank : C → ℕ) : Prop where
  le_of_hom {a b : C} (f : a ⟶ b) : rank a ≤ rank b
  eqToHom_of_eq {a b : C} (f : a ⟶ b) (h : rank a = rank b) :
    ∃ e : a = b, f = eqToHom e

end KTheoryFoundations.Topology

namespace KTheoryFoundations.NondegenerateFacesSpec

open Topology

/-- The incidence category is ranked by simplex dimension. -/
def dimensionIsRank : Prop :=
  ∀ X : SSet.{u}, IsCategoryRank (fun a : NondegenerateFace X => a.shape.len)

/-- Injective restrictions of nondegenerate flags in a ranked category remain nondegenerate. -/
def nerveRestriction : Prop :=
  ∀ {C : Type u} [Category.{u} C] {rank : C → ℕ}, IsCategoryRank rank →
    ∀ {m n : SimplexCategory} (f : m ⟶ n) [Mono f] (x : (nerve C).obj (op n)),
      x ∈ (nerve C).nonDegenerate n.len →
        (nerve C).map f.op x ∈ (nerve C).nonDegenerate m.len

/-- The nerve of the nondegenerate face category of a ranked nerve is a poset nerve. -/
def nerveIsPosetNerve : Prop :=
  ∀ {C : Type u} [Category.{u} C] {rank : C → ℕ}, IsCategoryRank rank →
    ∃ (P : Type u) (order : PartialOrder P),
      letI : PartialOrder P := order
      Nonempty (nerve P ≅ nerve (NondegenerateFace (nerve C)))

end KTheoryFoundations.NondegenerateFacesSpec
