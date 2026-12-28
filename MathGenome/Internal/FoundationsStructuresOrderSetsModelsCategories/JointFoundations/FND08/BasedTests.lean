import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.BasedTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace JointFoundations.FND08
universe u

abbrev collapseBoundary := @Specs.JointFoundations.FND08.collapseBoundary.{u}
abbrev SimplexSphere := @Specs.JointFoundations.FND08.SimplexSphere.{u}
abbrev sphereProjection := @Specs.JointFoundations.FND08.sphereProjection.{u}
abbrev spherePoint := @Specs.JointFoundations.FND08.spherePoint.{u}
abbrev EvaluationFiber := @Specs.JointFoundations.FND08.EvaluationFiber.{u}
abbrev BasedClasses := @Specs.JointFoundations.FND08.BasedClasses.{u}
abbrev basedPoint := @Specs.JointFoundations.FND08.basedPoint.{u}
abbrev fiberPostcompose := @Specs.JointFoundations.FND08.fiberPostcompose.{u}
abbrev basedMap := @Specs.JointFoundations.FND08.basedMap.{u}
abbrev BasedRepresentative := @Specs.JointFoundations.FND08.BasedRepresentative.{u}
abbrev descendRepresentative := @Specs.JointFoundations.FND08.descendRepresentative.{u}
abbrev representativeVertex := @Specs.JointFoundations.FND08.representativeVertex.{u}
abbrev basedClass := @Specs.JointFoundations.FND08.basedClass.{u}
abbrev postRepresentative := @Specs.JointFoundations.FND08.postRepresentative.{u}

variable {K L : SSet.{u}} (v : K _⦋0⦌) {n : ℕ}

private theorem square (n : ℕ) :
    IsPushout (BoundaryInclusion (n+1)) (collapseBoundary n)
      (sphereProjection.{u} n) (spherePoint n) := IsPushout.of_hasPushout _ _

private theorem prism (n : ℕ) :
    IsPushout (BoundaryInclusion (n+1) ▷ Δ[1]) (collapseBoundary n ▷ Δ[1])
      (sphereProjection.{u} n ▷ Δ[1]) (spherePoint n ▷ Δ[1]) :=
  (tensorRight Δ[1]).map_isPushout (square n)

private def atZero (X : SSet.{u}) : X ⟶ X ⊗ Δ[0] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))

private lemma zero_fst (X : SSet.{u}) : atZero X ≫ fst _ _ = 𝟙 X := rfl

private lemma fst_zero (X : SSet.{u}) : fst X Δ[0] ≫ atZero X = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ rfl SSet.stdSimplex.ext₀

private lemma zero_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ atZero Y = atZero X ≫ f ▷ Δ[0] := rfl

private lemma proj_desc (a : BasedRepresentative v n) :
    sphereProjection n ≫ descendRepresentative v a = a.val := by
  unfold sphereProjection descendRepresentative Specs.JointFoundations.FND08.sphereProjection
    Specs.JointFoundations.FND08.descendRepresentative
  rw [pushout.inl_desc]

private lemma pt_desc (a : BasedRepresentative v n) :
    spherePoint n ≫ descendRepresentative v a = SSet.const v := by
  unfold spherePoint descendRepresentative Specs.JointFoundations.FND08.spherePoint
    Specs.JointFoundations.FND08.descendRepresentative
  rw [pushout.inr_desc]

private abbrev F (n : ℕ) := (EvaluationFiber v n).toSSet

private lemma fixed {m : ℕ} (x : (F v n) _⦋m⦌) :
    spherePoint n ▷ Δ[m] ≫ x.val = SSet.const v := x.property

private lemma fixedZero (x : (F v n) _⦋0⦌) :
    spherePoint n ≫ atZero _ ≫ x.val = SSet.const v := by
  rw [← Category.assoc, zero_nat, Category.assoc, fixed, SSet.comp_const]

private def restrictVertex (x : (F v n) _⦋0⦌) : BasedRepresentative v n :=
  ⟨sphereProjection n ≫ atZero _ ≫ x.val, by
    rw [← Category.assoc, (square n).w, Category.assoc, fixedZero, SSet.comp_const]⟩

private lemma restrict_rep (a : BasedRepresentative v n) :
    restrictVertex v (representativeVertex v a) = a := by
  apply Subtype.ext
  change sphereProjection n ≫ atZero _ ≫ fst _ _ ≫ descendRepresentative v a = a.val
  rw [← Category.assoc (atZero _), zero_fst, Category.id_comp, proj_desc]

private lemma rep_restrict (x : (F v n) _⦋0⦌) :
    representativeVertex v (restrictVertex v x) = x := by
  have e : descendRepresentative v (restrictVertex v x) = atZero _ ≫ x.val := by
    apply (square n).hom_ext
    · rw [proj_desc]; rfl
    · rw [pt_desc, fixedZero]
  apply Subtype.ext
  change fst _ _ ≫ descendRepresentative v (restrictVertex v x) = x.val
  rw [e, ← Category.assoc, fst_zero, Category.id_comp]

theorem basedClass_surjective (n : ℕ) :
    Function.Surjective (basedClass v (n := n)) := by
  intro c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective (X := F v n) c
  refine ⟨restrictVertex v x, ?_⟩
  exact congrArg (SSet.π₀.mk (X := F v n)) (rep_restrict v x)

private def prismMap (x : (F v n) _⦋1⦌) : Δ[n+1] ⊗ Δ[1] ⟶ K :=
  sphereProjection n ▷ Δ[1] ≫ x.val

private lemma start (x : (F v n) _⦋1⦌) :
    (restrictVertex v ((F v n).δ 1 x)).val = SSet.ι₀ ≫ prismMap v x := by
  change sphereProjection n ≫ atZero _ ≫ SimplexSphere n ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫
    x.val = _
  rw [SSet.stdSimplex.δ_one_eq_const]
  rfl

private lemma finish (x : (F v n) _⦋1⦌) :
    (restrictVertex v ((F v n).δ 0 x)).val = SSet.ι₁ ≫ prismMap v x := by
  change sphereProjection n ≫ atZero _ ≫ SimplexSphere n ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫
    x.val = _
  rw [SSet.stdSimplex.δ_zero_eq_const]
  rfl

abbrev BasedElementaryHomotopy (a b : BasedRepresentative v n) :=
  ElementaryHomotopyRel ∂Δ[n+1] a.val b.val

private lemma edge_rel {x y : (F v n) _⦋0⦌} (e : SSet.Edge x y) :
    BasedElementaryHomotopy v (restrictVertex v x) (restrictVertex v y) := by
  obtain ⟨z, rfl, rfl⟩ := e
  refine ⟨prismMap v z, (start v _).symm, (finish v _).symm, ?_⟩
  change BoundaryInclusion (n+1) ▷ Δ[1] ≫ sphereProjection n ▷ Δ[1] ≫ z.val =
    fst _ _ ≫ BoundaryInclusion (n+1) ≫ _
  rw [← Category.assoc, (prism n).w, Category.assoc, fixed,
    (restrictVertex v _).property, SSet.comp_const, SSet.comp_const]

private lemma rel_sound {a b : BasedRepresentative v n} (h : BasedElementaryHomotopy v a b) :
    basedClass v a = basedClass v b := by
  obtain ⟨H,h₀,h₁,hb⟩ := h
  have w : BoundaryInclusion (n+1) ▷ Δ[1] ≫ H = collapseBoundary n ▷ Δ[1] ≫ SSet.const v := by
    change BoundaryInclusion (n+1) ▷ Δ[1] ≫ H = fst _ _ ≫ BoundaryInclusion (n+1) ≫ a.val at hb
    rw [hb, a.property, SSet.comp_const, SSet.comp_const]
  let x : (F v n) _⦋1⦌ := ⟨(prism n).desc H (SSet.const v) w, (prism n).inr_desc _ _ w⟩
  have hx : prismMap v x = H := (prism n).inl_desc _ _ w
  have ha : restrictVertex v ((F v n).δ 1 x) = a := by
    apply Subtype.ext
    rw [start, hx, h₀]
  have hb' : restrictVertex v ((F v n).δ 0 x) = b := by
    apply Subtype.ext
    rw [finish, hx, h₁]
  rw [← ha, ← hb']
  change SSet.π₀.mk (X := F v n) (representativeVertex v _) =
    SSet.π₀.mk (X := F v n) (representativeVertex v _)
  rw [rep_restrict, rep_restrict]
  exact SSet.π₀.sound (SSet.Edge.mk' x)

theorem basedClass_eq_iff (a b : BasedRepresentative v n) :
    basedClass v a = basedClass v b ↔ Relation.EqvGen (BasedElementaryHomotopy v) a b := by
  constructor
  · intro h
    have aux : ∀ x y : (F v n) _⦋0⦌, SameComponent x y →
        Relation.EqvGen (BasedElementaryHomotopy v) (restrictVertex v x) (restrictVertex v y) := by
      intro x y e
      induction e with
      | rel x y h => exact .rel _ _ (edge_rel v h.some)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
    have e := aux (representativeVertex v a) (representativeVertex v b)
      ((component_eq_iff _ _).mp h)
    rwa [restrict_rep, restrict_rep] at e
  · intro h
    induction h with
    | rel _ _ h => exact rel_sound v h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j

theorem basedClass_const (n : ℕ) :
    basedClass v (n := n) ⟨SSet.const v, rfl⟩ = basedPoint v (n+1) := by
  let a : BasedRepresentative v n := ⟨SSet.const v, rfl⟩
  have e : descendRepresentative v a = SSet.const v := by
    apply (square n).hom_ext
    · rw [proj_desc]; rfl
    · rw [pt_desc]; rfl
  apply congrArg (SSet.π₀.mk (X := F v n)) (a₁ := representativeVertex v a)
    (a₂ := ⟨SSet.const v, rfl⟩)
  apply Subtype.ext
  change fst _ _ ≫ descendRepresentative v a = SSet.const v
  rw [e, SSet.comp_const]

variable {w : L _⦋0⦌} (f : K ⟶ L) (h : f.app _ v = w)
include h

theorem basedMap_point (j : ℕ) : basedMap v f h j (basedPoint v j) = basedPoint w j := by
  cases j with
  | zero => exact congrArg (SSet.π₀.mk (X := L)) h
  | succ n =>
    change SSet.π₀.mk (X := F w n) ((fiberPostcompose v f h n).app _ ⟨SSet.const v, rfl⟩) =
      SSet.π₀.mk (X := F w n) ⟨SSet.const w, rfl⟩
    apply congrArg
    apply Subtype.ext
    change SSet.const v ≫ f = SSet.const w
    rw [SSet.const_comp, h]

theorem basedMap_class {n : ℕ} (a : BasedRepresentative v n) :
    basedMap v f h (n+1) (basedClass v a) = basedClass w (postRepresentative v f h a) := by
  have e : descendRepresentative v a ≫ f =
      descendRepresentative w (postRepresentative v f h a) := by
    apply (square n).hom_ext
    · rw [← Category.assoc, proj_desc, proj_desc]; rfl
    · rw [← Category.assoc, pt_desc, pt_desc, SSet.const_comp, h]
  change SSet.π₀.mk (X := F w n) ((fiberPostcompose v f h n).app _ (representativeVertex v a)) =
    SSet.π₀.mk (X := F w n) (representativeVertex w (postRepresentative v f h a))
  apply congrArg
  apply Subtype.ext
  change (fst _ _ ≫ descendRepresentative v a) ≫ f =
    fst _ _ ≫ descendRepresentative w (postRepresentative v f h a)
  rw [Category.assoc, e]

end JointFoundations.FND08
