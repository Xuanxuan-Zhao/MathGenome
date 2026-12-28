import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Plus
import Mathlib.CategoryTheory.Sites.ConcreteSheafification

open CategoryTheory CategoryTheory.GrothendieckTopology CategoryTheory.Limits Opposite
namespace JointFoundations.FND08

universe w v u
noncomputable section

abbrev sitePlus {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : (Cᵒᵖ ⥤ Type (max u v w)) ⥤ Cᵒᵖ ⥤ Type (max u v w) :=
  J.plusFunctor _

abbrev sitePlusUnit {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : 𝟭 (Cᵒᵖ ⥤ Type (max u v w)) ⟶ sitePlus.{w} J :=
  J.toPlusNatTrans _

private theorem separatedOnArrows {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) (h : SiteSeparated J F)
    (X : C) (S : J.Cover X) (x y : F.obj (op X))
    (he : ∀ i : S.Arrow, F.map i.f.op x = F.map i.f.op y) : x = y := by
  apply h S.val S.property
  ext Y g
  exact congrArg ULift.up (he ⟨_, g.down.val, g.down.property⟩)

theorem plusMatching {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S : J.Cover X) :
    ∃ e : Matching S.val F ≃ Meq F S,
      ∀ a (i : S.Arrow), e a i = matchingValues S.val F a i.f i.hf :=
  by
  let toFamily : Matching S.val F → Meq F S := fun a =>
    ⟨fun i => matchingValues S.val F a i.f i.hf, fun r =>
      (matching_correspondence S.val F).1 a r.r.g₁ r.r.g₂ r.fst.hf r.snd.hf r.r.w⟩
  have bij : Function.Bijective toFamily := by
    constructor
    · intro a b he
      ext Y g
      exact congrArg (fun m : Meq F S => ULift.up (m ⟨_, g.down.val, g.down.property⟩)) he
    · intro m
      let y : Presieve.FamilyOfElements F S.val.arrows := fun Y g hg => m ⟨Y, g, hg⟩
      have hy : y.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ eq
        exact m.2 { fst := ⟨Y₁, f₁, h₁⟩, snd := ⟨Y₂, f₂, h₂⟩, r := ⟨Z, g₁, g₂, eq⟩ }
      obtain ⟨a, ha, _⟩ := (matching_correspondence S.val F).2 y hy
      refine ⟨a, Meq.ext _ _ fun i => ?_⟩
      exact congrArg (fun z : Presieve.FamilyOfElements F S.val.arrows => z i.f i.hf) ha
  exact ⟨Equiv.ofBijective toFamily bij, fun _ _ => rfl⟩

theorem plusColimit {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} :
    ((sitePlus J).obj F).obj (op X) = colimit (J.diagram F X) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem plusRefinement {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S T : J.Cover X) (h : T ⟶ S) (a : Meq F S) :
    Meq.equiv F T ((J.diagram F X).map h.op ((Meq.equiv F S).symm a)) = a.refine h :=
  by
  apply Meq.ext
  intro i
  rw [Meq.equiv_apply]
  dsimp [GrothendieckTopology.diagram]
  rw [← ConcreteCategory.comp_apply, Multiequalizer.lift_ι]
  erw [Meq.equiv_symm_eq_apply]
  rfl

theorem plusRepresentative {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (z : ((sitePlus J).obj F).obj (op X)) :
    ∃ (S : J.Cover X) (a : Meq F S), z = Plus.mk a :=
  Plus.exists_rep (J := J) (P := F) z

theorem plusEquality {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S T : J.Cover X) (a : Meq F S) (b : Meq F T) :
    Plus.mk a = Plus.mk b ↔
      ∃ (W : J.Cover X) (i : W ⟶ S) (j : W ⟶ T), a.refine i = b.refine j :=
  Plus.eq_mk_iff_exists a b

theorem plusPullback {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S : J.Cover X) (a : Meq F S) {Y : C} (g : Y ⟶ X) :
    ((sitePlus J).obj F).map g.op (Plus.mk a) = Plus.mk (a.pullback g) :=
  Plus.res_mk_eq_mk_pullback a g

theorem plusUnitSection {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (z : F.obj (op X)) :
    ((sitePlusUnit J).app F).app (op X) z = Plus.mk (Meq.mk (P := F) (⊤ : J.Cover X) z) :=
  Plus.toPlus_eq_mk (J := J) (P := F) z

theorem plusLocal {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S : J.Cover X) (a : Meq F S) (i : S.Arrow) :
    ((sitePlus J).obj F).map i.f.op (Plus.mk a) = ((sitePlusUnit J).app F).app (op i.Y) (a i) :=
  (Plus.toPlus_apply S a i).symm

theorem plusSeparated {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) :
    SiteSeparated J ((sitePlus J).obj F) :=
  by
  intro X S hS x y he
  apply Plus.sep F (⟨S, hS⟩ : J.Cover X) x y
  intro i
  exact congrArg (fun a : Matching S ((sitePlus J).obj F) =>
    matchingValues S _ a i.f i.hf) he

theorem plusUnitInjective {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) (h : SiteSeparated J F) (X : C) :
    Function.Injective (((sitePlusUnit J).app F).app (op X)) :=
  Plus.inj_of_sep F (separatedOnArrows J F h) X

theorem plusSheaf {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) (h : SiteSeparated J F) :
    SiteSheaf J ((sitePlus J).obj F) :=
  (siteSheaf_iff J _).mpr (Plus.isSheaf_of_sep F (separatedOnArrows J F h))

end
end JointFoundations.FND08
