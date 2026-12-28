import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Sites
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_01
import Mathlib.CategoryTheory.Subfunctor.Basic

open CategoryTheory CategoryTheory.Limits Opposite
namespace JointFoundations.FND08

universe w v u t

theorem sieveSubpresheaves :
  ∀ {C : Type u} [Category.{v} C] (X : C),
    ∃ e : Sieve X ≃ Subfunctor (yoneda.obj X),
      ∀ (S : Sieve X) {Y : C} (f : Y ⟶ X), f ∈ (e S).obj (op Y) ↔ S f := by
  intro C _ X
  refine ⟨{
    toFun := fun S => {
      obj := fun Y => {f | S (Y := Y.unop) f}
      map := fun h _ hf => S.downward_closed hf h.unop }
    invFun := fun R => {
      arrows := fun Y f => f ∈ R.obj (op Y)
      downward_closed := fun hf g => R.map g.op hf }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }, fun _ _ _ => Iff.rfl⟩

theorem coverEnlargement :
  ∀ {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C)
    (S T : Sieve X), S ≤ T → Covers J S → Covers J T := by
  intro C _ X J S T
  exact J.superset_covering

theorem coverFiniteIntersection :
  ∀ {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C)
    {I : Type t} (s : Finset I) (S : I → Sieve X),
    (∀ i ∈ s, Covers J (S i)) → Covers J (s.inf S) := by
  classical
  intro C _ X J I s S
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact fun _ => J.top_mem X
  | @insert i s hi ih =>
    intro h
    rw [Finset.inf_insert]
    exact J.intersection_covering (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem maximalRestriction :
  ∀ {C : Type u} [Category.{v} C] (X : C) (F : Cᵒᵖ ⥤ Type w),
    Function.Bijective (siteRestriction (⊤ : Sieve X) F) := by
  intro C _ X F
  let ev := fun a : Matching (⊤ : Sieve X) F =>
    matchingValues _ F a (𝟙 X) (by trivial)
  have left : Function.LeftInverse ev (siteRestriction (⊤ : Sieve X) F) := by
    intro x
    change F.map (𝟙 X).op x = x
    simp
  refine ⟨left.injective, fun a => ⟨ev a, ?_⟩⟩
  ext Y g
  obtain ⟨⟨g, hg⟩⟩ := g
  apply congrArg ULift.up
  have h := ((matching_correspondence _ F).1 a).to_sieveCompatible (𝟙 X) g (by trivial)
  simp only [Category.comp_id] at h
  exact h.symm

theorem matchingOverlaps :
  ∀ {C : Type u} [Category.{v} C] {X : C} (F : Cᵒᵖ ⥤ Type w)
    {I : Type t} (U : I → C) (f : ∀ i, U i ⟶ X)
    [_p : ∀ i j, HasPullback (f i) (f j)],
    ∃ e : Matching (Sieve.ofArrows U f) F ≃
      {x : ∀ i, F.obj (op (U i)) // ∀ i j,
        F.map (pullback.fst (f i) (f j)).op (x i) =
        F.map (pullback.snd (f i) (f j)).op (x j)},
      ∀ a i, (e a).val i = matchingValues _ F a (f i) (Sieve.ofArrows_mk U f i) := by
  intro C _ X F I U f p
  let S := Sieve.ofArrows U f
  let R := Presieve.ofArrows U f
  let D := {x : ∀ i, F.obj (op (U i)) // ∀ i j,
    F.map (pullback.fst (f i) (f j)).op (x i) =
    F.map (pullback.snd (f i) (f j)).op (x j)}
  let eval : Matching S F → D := fun a =>
    ⟨fun i => matchingValues S F a (f i) (Sieve.ofArrows_mk U f i),
      fun i j => (matching_correspondence S F).1 a _ _
        (Sieve.ofArrows_mk U f i) (Sieve.ofArrows_mk U f j) pullback.condition⟩
  refine ⟨Equiv.ofBijective eval ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro a b hab
    have ha := (matching_correspondence S F).1 a
    have hb := (matching_correspondence S F).1 b
    have eq : matchingValues S F a = matchingValues S F b := by
      apply Presieve.restrict_inj (R := R) ha hb
      funext Y g hg
      cases hg with
      | mk i => exact congrArg (fun x : D => x.val i) hab
    exact ((matching_correspondence S F).2 _ hb).unique eq rfl
  · intro x
    have hx : Presieve.Arrows.Compatible F f x.val := by
      intro i j Z gi gj comm
      rw [← pullback.lift_fst _ _ comm, op_comp, Functor.map_comp, types_comp_apply,
        x.property i j, ← types_comp_apply, ← Functor.map_comp, ← op_comp, pullback.lift_snd]
    have hy := hx.familyOfElements_compatible
    obtain ⟨a, ha, _⟩ := (matching_correspondence S F).2 _ hy.sieveExtend
    refine ⟨a, Subtype.ext ?_⟩
    funext i
    change matchingValues S F a (f i) (Sieve.ofArrows_mk U f i) = x.val i
    rw [ha]
    exact (congrArg (fun y : Presieve.FamilyOfElements F R => y _ (.mk i))
      (Presieve.restrict_extend hy)).trans (hx.familyOfElements_ofArrows_mk i)

end JointFoundations.FND08
