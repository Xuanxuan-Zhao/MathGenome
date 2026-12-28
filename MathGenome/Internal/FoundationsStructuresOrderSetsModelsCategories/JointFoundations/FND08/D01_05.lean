import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EquivalenceNecessary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import Batteries.Tactic.OpenPrivate

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
open Specs.JointFoundations.FND08
noncomputable section
universe u
namespace JointFoundations.FND08
namespace Detection
open FactorProof Necessary
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {A X Y B : SSet.{u}} [Quasicategory A] [Quasicategory X]
  [Quasicategory Y] [Quasicategory B]

lemma whisker (a : A ⟶ X) {f g : X ⟶ Y} (e : NaturalEquivalence f g) (b : Y ⟶ B) :
    NaturalEquivalence (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  obtain ⟨H,h₀,h₁,h⟩ := e
  refine ⟨a ▷ Δ[1] ≫ H ≫ b, natural _ _ _ ?_ ?_ ?_⟩
  · rw [ι₀_comp_assoc,← Category.assoc SSet.ι₀,h₀]
  · rw [ι₁_comp_assoc,← Category.assoc SSet.ι₁,h₁]
  · intro x
    change ok (path _ x)
    rw [path_pre]
    obtain ⟨d,hd,i⟩ := h (a.app _ x)
    unfold path
    rw [← Category.assoc]
    exact ok_map _ ⟨_,_,d,hd,i⟩ b

open private ends pairEnds ends_mono from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells

lemma unitOfLifts (q : X ⟶ Y) (hq : IsTrivialKanFibration q) (s : Y ⟶ X)
    (hs : s ≫ q = 𝟙 Y) : NaturalEquivalence (𝟙 X) (q ≫ s) := by
  have := ends_mono X
  have := liftsAllMonos q hq (pairEnds (SSet.ι₀ : X ⟶ _) SSet.ι₁)
  have cyl : CommSq (pairEnds (𝟙 X) (q ≫ s)) (pairEnds SSet.ι₀ SSet.ι₁) q
      (fst _ _ ≫ q) := by
    constructor
    ext n x
    cases x with
    | inl x => rfl
    | inr x => exact congr($(hs).app n (q.app n x))
  refine ⟨cyl.lift,natural _ _ _ ?_ ?_ ?_⟩
  · ext n x
    exact congr($(cyl.fac_left).app n (Sum.inl x))
  · ext n x
    exact congr($(cyl.fac_left).app n (Sum.inr x))
  · intro x
    have left : IsLeftFibration q := fun n i _ => liftsAllMonos q hq (HornInclusion (n+1) i)
    apply ok_left (path cyl.lift x) q left
    unfold path
    rw [Category.assoc,cyl.fac_right,← Category.assoc,lift_fst,const_comp]
    exact ok_const _

omit [Quasicategory A] in
lemma surjective (j : A ⟶ X) (q : X ⟶ Y) (hq : IsIsofibration q)
    (ess : ∀ y : Y _⦋0⦌, ∃ x : A _⦋0⦌, Nonempty (vertex ((j ≫ q).app _ x) ≅ vertex y)) :
    Function.Surjective (q.app (Opposite.op ⦋0⦌)) := by
  intro y
  obtain ⟨x,⟨i⟩⟩ := ess y
  obtain ⟨e,he⟩ := EdgeProof.surj i.hom
  have hi : IsIso (edgeClass e) := by rw [he]; infer_instance
  obtain ⟨z,d,_,hd⟩ := hq.2 (j.app _ x) y e hi
  refine ⟨z,?_⟩
  rw [← (d.map q).tgt_eq, show (d.map q).edge = e.edge from hd, e.tgt_eq]

/-- Transport along the counit before postcomposing. This uses the two
evaluation maps through Necessary.transfer on the whole source at once. -/
lemma allPairs (j : A ⟶ X) (r : X ⟶ A) (q : X ⟶ Y)
    (hj : CategoricalEquivalence j) (e : NaturalEquivalence (r ≫ j) (𝟙 X))
    (hw : ∀ x y : A _⦋0⦌, WeakHomotopyEquivalence (MapRPost x y (j ≫ q)))
    (x y : X _⦋0⦌) : WeakHomotopyEquivalence (MapRPost x y q) := by
  have hr : WeakHomotopyEquivalence (MapRPost x y r) := by
    apply (weakTwoOfThree (MapRPost x y r) (MapRPost _ _ j)).2.2
      ((equivalenceNecessary j hj).2 _ _)
    rw [postComp]
    exact (transfer _ _ e x y).mpr (postId x y)
  have eq := whisker (𝟙 X) e q
  simp only [Category.id_comp,Category.assoc] at eq
  apply (transfer _ _ eq x y).mp
  rw [← postComp]
  exact (weakTwoOfThree _ _).1 hr (hw _ _)

end Detection
open Detection

theorem D01_05 : Specs.JointFoundations.FND08.D01_05.{u} := by
  intro X Y _ _ F
  refine ⟨equivalenceNecessary F,?_⟩
  rintro ⟨ess,hw⟩
  obtain ⟨Z,hz,r,p,j,q,H,_,_,_,hf,hq,jr,_,_,hH,hj⟩ := isoFactor F
  subst F
  have e : NaturalEquivalence (r ≫ j) (𝟙 Z) := ⟨H,hH⟩
  have ht := (boundaryLifting q hq.1 (allPairs j r q hj e hw)).2
    (surjective j q hq ess)
  obtain ⟨s,hs,_⟩ := sectionHomotopy q ht
  refine ⟨s ≫ r,?_,?_⟩
  · have h := whisker j (unitOfLifts q ht s hs) r
    rw [Category.id_comp,jr,Category.assoc] at h
    rwa [Category.assoc]
  · have h := whisker s e q
    rw [Category.id_comp,hs,Category.assoc] at h
    rwa [Category.assoc]

end JointFoundations.FND08
