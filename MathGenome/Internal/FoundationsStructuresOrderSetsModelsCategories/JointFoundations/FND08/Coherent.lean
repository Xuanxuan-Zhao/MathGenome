import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Coherent

open CategoryTheory
noncomputable section
namespace JointFoundations.FND08
universe u v w
open Specs.JointFoundations.FND08.HC

abbrev SimplicialCategory (A : Type v) :=
  Specs.JointFoundations.FND08.SimplicialCategory.{u} A

abbrev SimplicialFunctor (A : Type v) [SimplicialCategory.{u} A]
    (B : Type w) [SimplicialCategory.{u} B] :=
  Specs.JointFoundations.FND08.SimplicialFunctor A B

abbrev LocallyKan (A : Type v) [SimplicialCategory.{u} A] :=
  Specs.JointFoundations.FND08.LocallyKan A

abbrev CoherentSimplex (n : SimplexCategory) := simplex.{u} n

abbrev CoherentAction {n m : SimplexCategory} (f : n ⟶ m) := action.{u} f

abbrev CoherentNerve (A : Type v) [SimplicialCategory.{u} A] :=
  Specs.JointFoundations.FND08.CoherentNerve A

abbrev CoherentNerveMap {A B : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B) := Specs.JointFoundations.FND08.CoherentNerveMap F

variable {n : SimplexCategory} {i j : V n}

/-- Membership on the open interval detects inclusion since both endpoints are forced. -/
lemma path_le_of_interior (x y : Paths.{u} i j)
    (h : ∀ r : Set.Ioo i j, r.val ∈ x.down.val → r.val ∈ y.down.val) : x ≤ y := by
  intro a ha
  obtain ⟨hi, hj⟩ := x.down.property.2.2 ha
  rcases hi.eq_or_lt with rfl | hi
  · exact y.down.property.1
  rcases hj.eq_or_lt with rfl | hj
  · exact y.down.property.2.1
  exact h ⟨a, hi, hj⟩ ha

def pathCube (h : i < j) : Paths.{u} i j ≃o (Set.Ioo i j → Prop) where
  toFun x r := r.val ∈ x.down.val
  invFun f := ⟨⟨{a | a = i ∨ a = j ∨ ∃ r : Set.Ioo i j, r.val = a ∧ f r},
    Or.inl rfl, Or.inr (Or.inl rfl), by
      rintro a (rfl | rfl | ⟨r, rfl, _⟩)
      · exact ⟨le_rfl, h.le⟩
      · exact ⟨h.le, le_rfl⟩
      · exact ⟨r.property.1.le, r.property.2.le⟩⟩⟩
  left_inv x := by
    apply le_antisymm
    · intro a ha
      rcases ha with rfl | rfl | ⟨r, rfl, hr⟩
      · exact x.down.property.1
      · exact x.down.property.2.1
      · exact hr
    · apply path_le_of_interior
      exact fun r hr => Or.inr (Or.inr ⟨r, rfl, hr⟩)
  right_inv f := by
    funext r
    apply propext
    constructor
    · rintro (he | he | ⟨s, he, hs⟩)
      · exact (r.property.1.ne' he).elim
      · exact (r.property.2.ne he).elim
      · exact (Subtype.ext he : s = r) ▸ hs
    · exact fun hr => Or.inr (Or.inr ⟨r, rfl, hr⟩)
  map_rel_iff' := by
    intro x y
    exact ⟨path_le_of_interior x y, fun h r ha => h ha⟩

theorem coherentCube : Specs.JointFoundations.FND08.CoherentCube.{u} := by
  intro n i j h
  refine ⟨?_, pathCube h, fun _ _ => Iff.rfl⟩
  rw [← Set.toFinset_card, Set.toFinset_Ioo, Fin.card_Ioo]

theorem coherentSingleton : Specs.JointFoundations.FND08.CoherentSingleton.{u} := by
  intro n i x
  apply ULift.ext
  apply Subtype.ext
  apply Set.Subset.antisymm
  · intro a ha
    obtain ⟨h, g⟩ := x.down.property.2.2 ha
    exact Set.mem_singleton_iff.mpr (le_antisymm g h)
  · exact Set.singleton_subset_iff.mpr x.down.property.1

theorem coherentEmpty : Specs.JointFoundations.FND08.CoherentEmpty.{u} := by
  intro n i j h d
  constructor
  intro F
  let x := F.obj 0
  exact h.not_ge (x.down.property.2.2 x.down.property.2.1).1

theorem coherentActionLaws : Specs.JointFoundations.FND08.CoherentActionLaws.{u} :=
  ⟨action_id, action_comp⟩

theorem coherentNerveLaws : Specs.JointFoundations.FND08.CoherentNerveLaws.{u,v} := by
  constructor
  · intro A S
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro X
    exact comp_id X
  · intro A B C S T U F G
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro X
    exact (Specs.JointFoundations.FND08.HC.assoc X F G).symm

end JointFoundations.FND08
