import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryPresheafMonad
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monad.Monadicity

/-! Pointwise colimits, monadicity, and change of theory for ordinary presheaves. -/

open CategoryTheory CategoryTheory.Limits Opposite

namespace TopicsUA.OrdinaryPresheaf

universe u a b c v w i k

variable {A : Type u} [Category.{a} A]
variable {B : Type b} [Category.{v} B]
variable {C : Type c} [Category.{v} C]

abbrev restrict : Spec.RestrictionType.{u, a, b, v, w} := @restriction
abbrev leftExtend : Spec.ExtensionType.{u, a, b, v, w} := @extension
abbrev leftExtendAdjunction : Spec.AdjunctionType.{u, a, b, v, w} := @adjunction
abbrev monad : Spec.MonadType.{u, a, b, v, w} := @presheafMonad

@[simp]
theorem extension_map_ofPair (j : A ⥤ B) (W : Aᵒᵖ ⥤ Type (max u v w))
    {x y : B} (f : y ⟶ x) {t : A} (z : W.obj (op t)) (h : x ⟶ j.obj t) :
    ((extension j).obj W).map f.op (ofPair j z h) = ofPair j z (f ≫ h) := rfl

@[simp]
theorem extension_app_ofPair (j : A ⥤ B) {W W' : Aᵒᵖ ⥤ Type (max u v w)}
    (α : W ⟶ W') {x : B} {t : A} (z : W.obj (op t)) (h : x ⟶ j.obj t) :
    ((extension j).map α).app (op x) (ofPair j z h) = ofPair j (α.app (op t) z) h := rfl

theorem extensionFormulas : Spec.ExtensionFormulas.{u, a, b, v, w} :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

@[simp]
theorem unit_apply (j : A ⥤ B) (W : Aᵒᵖ ⥤ Type (max u v w))
    (s : A) (z : W.obj (op s)) :
    ((adjunction j).unit.app W).app (op s) z = ofPair j z (𝟙 (j.obj s)) := rfl

@[simp]
theorem counit_ofPair (j : A ⥤ B) (M : Bᵒᵖ ⥤ Type (max u v w))
    {x : B} {t : A} (z : M.obj (op (j.obj t))) (h : x ⟶ j.obj t) :
    ((adjunction j).counit.app M).app (op x) (ofPair j z h) = M.map h.op z := rfl

theorem adjunctionFormulas : Spec.AdjunctionFormulas.{u, a, b, v, w} :=
  fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

@[simp]
theorem monad_unit_apply (j : A ⥤ B) (W : Aᵒᵖ ⥤ Type (max u v w))
    (s : A) (z : W.obj (op s)) :
    ((presheafMonad j).η.app W).app (op s) z = ofPair j z (𝟙 (j.obj s)) := rfl

@[simp]
theorem monad_mul_ofPair (j : A ⥤ B) (W : Aᵒᵖ ⥤ Type (max u v w))
    {s t r : A} (z : W.obj (op r)) (h : j.obj s ⟶ j.obj t) (g : j.obj t ⟶ j.obj r) :
    ((presheafMonad j).μ.app W).app (op s) (ofPair j (ofPair j z g) h) =
      ofPair j z (h ≫ g) := rfl

theorem monadFormulas : Spec.MonadFormulas.{u, a, b, v, w} :=
  fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- Restriction preserves colimits because each of its evaluations is an evaluation
on the target of the original functor, and evaluation there is a left adjoint. -/
instance preservesColimits_restriction (j : A ⥤ B) :
    PreservesColimitsOfSize.{k, i} (restriction.{u, a, b, v, max u v w} j) := by
  apply preservesColimits_of_evaluation
  intro s
  change PreservesColimitsOfSize.{k, i} ((evaluation Bᵒᵖ (Type (max u v w))).obj (j.op.obj s))
  infer_instance

theorem restrictionPreservesColimits :
    Spec.RestrictionPreservesColimits.{u, a, b, v, w, k, i} :=
  fun j => preservesColimits_restriction.{u, a, b, v, w, k, i} j

/-- Surjectivity on objects suffices for restriction to reflect isomorphisms. -/
theorem restrictionReflectsIsomorphisms (j : A ⥤ B) (hj : Function.Surjective j.obj) :
    (restriction.{u, a, b, v, w} j).ReflectsIsomorphisms where
  reflects {X Y} α := by
    intro hα
    let component (x : Bᵒᵖ) : IsIso (α.app x) := by
      obtain ⟨s, hs⟩ := hj x.unop
      have e : j.op.obj (op s) = x := by
        apply Opposite.unop_injective
        exact hs
      rw [← e]
      change IsIso (((restriction j).map α).app (op s))
      exact NatIso.isIso_app_of_isIso ((restriction j).map α) (op s)
    exact NatIso.isIso_of_isIso_app α

section Lift

universe x y p q r

variable {X : Type x} [Category.{p} X] {Y : Type y} [Category.{q} Y]
variable {F : X ⥤ Y} {G : Y ⥤ X} (adj : F ⊣ G)

-- Mathlib's Beck theorem uses a common hom universe. Lift the homs of the
-- category acted on by the monad, and transport its algebras along this lift.
private def liftedAdjunction :
    ULiftHom.down.{p, x, r} ⋙ F ⊣ G ⋙ ULiftHom.up.{p, x, r} where
  unit :=
    { app := fun Z => ⟨adj.unit.app Z.objDown⟩
      naturality := by
        intro Z Z' f
        exact congrArg ULift.up (adj.unit.naturality (ULift.down f)) }
  counit := adj.counit
  left_triangle_components Z := adj.left_triangle_components Z.objDown
  right_triangle_components Z := congrArg ULift.up (adj.right_triangle_components Z)

private def liftAlgebra :
    adj.toMonad.Algebra ⥤ (liftedAdjunction.{_, _, _, _, r} adj).toMonad.Algebra where
  obj Z :=
    { A := ULiftHom.objUp Z.A
      a := ⟨Z.a⟩
      unit := congrArg ULift.up Z.unit
      assoc := congrArg ULift.up Z.assoc }
  map f := { f := ⟨f.f⟩, h := congrArg ULift.up f.h }

private def liftAlgebraFullyFaithful :
    (liftAlgebra.{_, _, _, _, r} adj).FullyFaithful where
  preimage f := { f := f.f.down, h := congrArg ULift.down f.h }
  map_preimage f := by cases f; rfl
  preimage_map f := rfl

private theorem liftAlgebraIsEquivalence : (liftAlgebra.{_, _, _, _, r} adj).IsEquivalence where
  faithful := (liftAlgebraFullyFaithful adj).faithful
  full := (liftAlgebraFullyFaithful adj).full
  essSurj := ⟨fun Z =>
    ⟨{ A := Z.A.objDown
       a := Z.a.down
       unit := congrArg ULift.down Z.unit
       assoc := congrArg ULift.down Z.assoc }, ⟨Iso.refl _⟩⟩⟩

end Lift

/-- Beck's theorem applies with all coequalizers available pointwise. -/
theorem comparison_isEquivalence (j : A ⥤ B) (hj : Function.Surjective j.obj) :
    (comparison.{u, a, b, v, w} j).IsEquivalence := by
  let R := restriction.{u, a, b, v, max u v w} j
  let up : (Aᵒᵖ ⥤ Type (max u v w)) ⥤ ULiftHom.{b} (Aᵒᵖ ⥤ Type (max u v w)) := ULiftHom.up
  let adj := adjunction.{u, a, b, v, w} j
  let : R.ReflectsIsomorphisms := restrictionReflectsIsomorphisms j hj
  let : up.IsEquivalence := (ULiftHom.equiv).isEquivalence_functor
  let : (R ⋙ up).ReflectsIsomorphisms := inferInstance
  let : Monad.HasCoequalizerOfIsSplitPair (R ⋙ up) := ⟨fun _ _ => inferInstance⟩
  let : Monad.PreservesColimitOfIsSplitPair (R ⋙ up) := ⟨fun _ _ => by
    let : PreservesColimitsOfSize.{0, 0} R := preservesColimits_restriction j
    infer_instance⟩
  let hlift : (liftAlgebra.{_, _, _, _, b} adj).IsEquivalence := liftAlgebraIsEquivalence adj
  let hcomp : (comparison.{u, a, b, v, w} j ⋙ liftAlgebra.{_, _, _, _, b} adj).IsEquivalence :=
    (Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
      (liftedAdjunction.{_, _, _, _, b} adj)).eqv
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _
    (comparison.{u, a, b, v, w} j) (liftAlgebra.{_, _, _, _, b} adj) hlift hcomp

theorem comparisonIsEquivalence : Spec.ComparisonIsEquivalence.{u, a, b, v, w} :=
  fun j hj => comparison_isEquivalence j hj.2

theorem comparisonOverRestriction :
    Spec.ComparisonOverRestriction.{u, a, b, v, w} :=
  fun _ => rfl

@[simp]
theorem comparison_action_ofPair (j : A ⥤ B) (M : Bᵒᵖ ⥤ Type (max u v w))
    {s t : A} (z : M.obj (op (j.obj t))) (h : j.obj s ⟶ j.obj t) :
    ((comparison j).obj M).a.app (op s) (ofPair j z h) = M.map h.op z := rfl

/-- The equivalence taking a presheaf to its canonical algebra. -/
noncomputable def algebraEquivalence (j : A ⥤ B) (hj : Function.Bijective j.obj) :
    (Bᵒᵖ ⥤ Type (max u v w)) ≌ (presheafMonad j).Algebra := by
  letI := comparison_isEquivalence.{u, a, b, v, w} j hj.2
  exact (comparison j).asEquivalence

@[simp]
theorem triangleNatTrans_ofPair (j : A ⥤ B) (l : B ⥤ C) (W : Aᵒᵖ ⥤ Type (max u v w))
    {s t : A} (z : W.obj (op t)) (h : j.obj s ⟶ j.obj t) :
    ((triangleNatTrans j l).app W).app (op s) (ofPair j z h) = ofPair (j ⋙ l) z (l.map h) := rfl

/-- Applying a theory map to the arrows induces a monad morphism. -/
def triangleMonadHom (j : A ⥤ B) (l : B ⥤ C) :
    presheafMonad.{u, a, b, v, w} j ⟶ presheafMonad (j ⋙ l) where
  toNatTrans := triangleNatTrans j l
  app_η W := by
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro z
    change ofPair (j ⋙ l) z (l.map (𝟙 (j.obj s.unop))) =
      ofPair (j ⋙ l) z (𝟙 (l.obj (j.obj s.unop)))
    rw [l.map_id]
  app_μ W := by
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t q h =>
      induction q using value_induction with
      | h r z g =>
        change ofPair (j ⋙ l) z (l.map (h ≫ g)) =
          ofPair (j ⋙ l) z (l.map h ≫ l.map g)
        rw [l.map_comp]

/-- Restricting along the monad morphism agrees with presheaf restriction under comparison. -/
def triangleComparisonIso (j : A ⥤ B) (l : B ⥤ C) :
    comparison (j ⋙ l) ⋙ Monad.algebraFunctorOfMonadHom (triangleMonadHom.{u, a, b, c, v, w} j l)
      ≅ restriction l ⋙ comparison j := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine Monad.Algebra.isoMk (Iso.refl _) ?_
    simp only [Iso.refl_hom]
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h => rfl
  · intro M M' α
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext s
    rfl

theorem triangleMonadMorphism :
    Spec.TriangleMonadMorphism.{u, a, b, c, v, w} :=
  fun j l => ⟨triangleMonadHom j l, rfl, fun _ _ _ _ _ => rfl, ⟨triangleComparisonIso j l⟩⟩

theorem triangleIsMate : Spec.TriangleIsMate.{u, a, b, c, v, w} := by
  intro A _ B _ C _ j l W
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro q
  induction q using value_induction with
  | h t z h =>
    change ofPair (j ⋙ l) z (l.map h) =
      ofPair (j ⋙ l) z (l.map h ≫ 𝟙 (l.obj (j.obj t)))
    rw [Category.comp_id]

end TopicsUA.OrdinaryPresheaf
