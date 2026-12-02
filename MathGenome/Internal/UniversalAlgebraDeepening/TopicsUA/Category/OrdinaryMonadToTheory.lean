import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryMonadToTheory
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryArityDensity
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryPresheafMonad
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Yoneda

open CategoryTheory CategoryTheory.Limits Opposite

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

universe w v u

namespace TopicsUA.OrdinaryMonadTheory

open AritySkeleton OrdinaryPresheaf
open Specs.TopicsUA.OrdinaryMonadTheory (nerveEquiv)


section FreeArities

variable {E : Type u} [Category.{v} E] [LocallySmall.{w} E]
  {A : Type w} [SmallCategory A] (i : A ⥤ E) (P : Monad E)

local instance : LocallySmall.{w} P.Algebra := locallySmall_of_faithful P.forget

instance : (intoAlgebras i P).Full := by
  unfold intoAlgebras
  infer_instance

instance : (intoAlgebras i P).Faithful := by
  unfold intoAlgebras
  infer_instance

set_option allowUnsafeReducibility true in
attribute [local reducible] pureArity intoAlgebras freeDiagram ShrinkHoms.functor
  ShrinkHoms.inverse ShrinkHoms.toShrinkHoms ShrinkHoms.fromShrinkHoms
  Monad.free Monad.forget CategoryTheory.Functor.op

@[simp]
theorem pure_intoAlgebras : pureArity i P ⋙ intoAlgebras i P = i ⋙ P.free := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  change (equivShrink.{w} _).symm (equivShrink.{w} _ (P.free.map (i.map f))) =
    eqToHom rfl ≫ P.free.map (i.map f) ≫ eqToHom rfl
  simp

private theorem homEquiv_apply {a b : FreeArity i P} (h : a ⟶ b) :
    homEquiv i P a b h = P.η.app (i.obj a) ≫ ((intoAlgebras i P).map h).f := by
  change (P.adj.homEquiv _ _) ((intoAlgebras i P).map h) = _
  rw [Adjunction.homEquiv_unit, Monad.adj_unit]

private theorem algebra_map_eq {a b : FreeArity i P} (h : a ⟶ b) :
    ((intoAlgebras i P).map h).f = P.map (homEquiv i P a b h) ≫ P.μ.app (i.obj b) := by
  have e := (P.adj.homEquiv (i.obj a) (P.free.obj (i.obj b))).symm_apply_apply
    ((intoAlgebras i P).map h)
  change (P.adj.homEquiv (i.obj a) (P.free.obj (i.obj b))).symm (homEquiv i P a b h) = _ at e
  rw [Adjunction.homEquiv_counit, Monad.adj_counit] at e
  simpa only [Monad.Algebra.comp_f, Monad.free_map_f, Monad.free_obj_a] using (congrArg Monad.Algebra.Hom.f e).symm

@[simp]
theorem homEquiv_id (a : FreeArity i P) :
    homEquiv i P a a (𝟙 a) = P.η.app (i.obj a) := by
  rw [homEquiv_apply, CategoryTheory.Functor.map_id, Monad.Algebra.id_f]
  exact Category.comp_id _

@[simp]
theorem homEquiv_pure {a b : A} (f : a ⟶ b) :
    homEquiv i P ((pureArity i P).obj a) ((pureArity i P).obj b) ((pureArity i P).map f) =
      i.map f ≫ P.η.app (i.obj b) := by
  rw [homEquiv_apply]
  change P.η.app (i.obj a) ≫
    ((equivShrink.{w} _).symm (equivShrink.{w} _ (P.free.map (i.map f)))).f = _
  rw [Equiv.symm_apply_apply, Monad.free_map_f, ← P.unit_naturality]

@[simp]
theorem homEquiv_comp {a b c : FreeArity i P} (h : a ⟶ b) (k : b ⟶ c) :
    homEquiv i P a c (h ≫ k) =
      homEquiv i P a b h ≫ P.map (homEquiv i P b c k) ≫ P.μ.app (i.obj c) := by
  rw [homEquiv_apply, CategoryTheory.Functor.map_comp, Monad.Algebra.comp_f, ← Category.assoc,
    ← homEquiv_apply, algebra_map_eq]

theorem homEquiv_comp_pure {a : FreeArity i P} {b c : A}
    (h : a ⟶ (pureArity i P).obj b) (f : b ⟶ c) :
    homEquiv i P a _ (h ≫ (pureArity i P).map f) =
      homEquiv i P a _ h ≫ P.map (i.map f) := by
  rw [homEquiv_comp, homEquiv_pure, CategoryTheory.Functor.map_comp, Category.assoc, P.right_unit]
  exact congrArg (fun f => homEquiv i P a _ h ≫ f) (Category.comp_id _)

theorem homEquiv_pure_comp {a b : A} {c : FreeArity i P}
    (f : a ⟶ b) (h : (pureArity i P).obj b ⟶ c) :
    homEquiv i P _ c ((pureArity i P).map f ≫ h) =
      i.map f ≫ homEquiv i P _ c h := by
  rw [homEquiv_comp, homEquiv_pure, Category.assoc, ← P.unit_naturality_assoc,
    P.left_unit]
  exact congrArg (fun g => i.map f ≫ g) (Category.comp_id _)

end FreeArities

section LocallyPresentable

variable (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable E κ]

local notation "A" => AritySkeleton E κ
local notation "I" => inclusion E κ
local notation "N" => Specs.TopicsUA.AritySkeleton.nerveValue E κ

theorem freeArityFormulas : Specs.TopicsUA.OrdinaryMonadTheory.FreeArityFormulasAt E κ := by
  intro P
  exact ⟨homEquiv_id I P, fun _ _ => homEquiv_pure I P, fun _ _ _ => homEquiv_comp I P,
    inferInstance, inferInstance, pure_intoAlgebras I P⟩

theorem purePreserves : Specs.TopicsUA.OrdinaryMonadTheory.PurePreservesAt E κ := by
  intro P J _ hJ
  have : PreservesColimitsOfShape J I := AritySkeleton.preservesColimitsOfShape E κ J hJ
  have : PreservesColimitsOfShape J (pureArity I P ⋙ intoAlgebras I P) := by
    rw [pure_intoAlgebras]
    let : P.free.IsLeftAdjoint := P.adj.isLeftAdjoint
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (intoAlgebras I P)

/-- The theory on the labels of the free algebras. -/
noncomputable def theory (P : Monad E) : OrdinaryTheory.{w, w} A κ :=
  ⟨Cat.of (FreeArity I P), pureArity I P, Function.bijective_id, purePreserves E κ P⟩

theorem theory_isLabelled (P : Monad E) :
    Specs.TopicsUA.OrdinaryTheory.isLabelled (theory E κ P) :=
  ⟨rfl, HEq.rfl⟩

variable (P : Monad E)

local notation "j" => pureArity I P
local notation "S" => presheafMonad j
set_option allowUnsafeReducibility true in
attribute [local reducible] pureArity CategoryTheory.Functor.op


private theorem nerveEquiv_obj_map (X : E) {a b : A} (f : a ⟶ b)
    (z : ((N).obj X).obj (op b)) :
    nerveEquiv E κ X a (((N).obj X).map f.op z) =
      (I).map f ≫ nerveEquiv E κ X b z :=
  nerveHomEquiv_obj_map E κ X f.op z

private theorem nerveEquiv_map {X Y : E} (f : X ⟶ Y) (a : A)
    (z : ((N).obj X).obj (op a)) :
    nerveEquiv E κ Y a (((N).map f).app (op a) z) =
      nerveEquiv E κ X a z ≫ f :=
  nerveHomEquiv_map_app E κ f (op a) z

private theorem nerveEquiv_symm_obj_map (X : E) {a b : A} (f : a ⟶ b)
    (g : (I).obj b ⟶ X) :
    ((N).obj X).map f.op ((nerveEquiv E κ X b).symm g) =
      (nerveEquiv E κ X a).symm ((I).map f ≫ g) := by
  apply (nerveEquiv E κ X a).injective
  rw [nerveEquiv_obj_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem nerveEquiv_symm_map {X Y : E} (f : X ⟶ Y) (a : A)
    (g : (I).obj a ⟶ X) :
    ((N).map f).app (op a) ((nerveEquiv E κ X a).symm g) =
      (nerveEquiv E κ Y a).symm (g ≫ f) := by
  apply (nerveEquiv E κ Y a).injective
  rw [nerveEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private noncomputable def comparisonValue (X : E) (a : A) :
    Value j ((N).obj X) ((j).obj a) → ((N).obj (P.obj X)).obj (op a) :=
  desc j (fun b z h =>
    (nerveEquiv E κ (P.obj X) a).symm (homEquiv I P ((j).obj _) ((j).obj _) h ≫ P.map (nerveEquiv E κ X b z)))
    (by
      intro b c f z h
      rw [nerveEquiv_obj_map E κ, homEquiv_comp_pure I P h f,
        CategoryTheory.Functor.map_comp, Category.assoc])

private theorem comparisonValue_apply (X : E) (a b : A)
    (z : ((N).obj X).obj (op b)) (h : (j).obj a ⟶ (j).obj b) :
    comparisonValue E κ P X a (ofPair j z h) =
      (nerveEquiv E κ (P.obj X) a).symm
        (homEquiv I P ((j).obj _) ((j).obj _) h ≫ P.map (nerveEquiv E κ X b z)) := rfl

/-- The comparison with the nerve of the monad, induced by applying the monad to each leg. -/
noncomputable def comparisonHom : N ⋙ (S).toFunctor ⟶ P.toFunctor ⋙ N where
  app X :=
    { app := fun a => ↾(comparisonValue E κ P X a.unop)
      naturality := by
        intro a b f
        apply ConcreteCategory.hom_ext
        intro q
        induction q using value_induction with
        | h t z h =>
          change comparisonValue E κ P X b.unop (ofPair j z ((j).map f.unop ≫ h)) =
            ((N).obj (P.obj X)).map f (comparisonValue E κ P X a.unop (ofPair j z h))
          change _ = ((N).obj (P.obj X)).map f.unop.op
            (comparisonValue E κ P X a.unop (ofPair j z h))
          rw [comparisonValue_apply, comparisonValue_apply,
            nerveEquiv_symm_obj_map E κ _ f.unop, homEquiv_pure_comp, Category.assoc] }
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h b z h =>
      change comparisonValue E κ P Y a.unop (ofPair j (((N).map f).app (op b) z) h) =
        ((N).map (P.map f)).app (op a.unop) (comparisonValue E κ P X a.unop (ofPair j z h))
      rw [comparisonValue_apply, comparisonValue_apply, nerveEquiv_map E κ f,
        nerveEquiv_symm_map E κ (P.map f), CategoryTheory.Functor.map_comp, Category.assoc]

theorem comparisonHom_formula :
    Specs.TopicsUA.OrdinaryMonadTheory.ComparisonFormula (E := E) (κ := κ) (comparisonHom E κ P) := by
  intro X a b z h
  change nerveEquiv E κ (P.obj X) a (comparisonValue E κ P X a (ofPair j z h)) = _
  rw [comparisonValue_apply, Equiv.apply_symm_apply]

section FilteredColimit

private noncomputable def stageFunctor (a : A) : E ⥤ Type w :=
  P.toFunctor ⋙ N ⋙ (evaluation Aᵒᵖ (Type w)).obj (op a)

private noncomputable def stageCocone (X : E) (a : A) :=
  (stageFunctor E κ P a).mapCocone (evaluationCocone E κ X)

private noncomputable def stageIsColimit [P.toFunctor.IsCardinalAccessible κ] (X : E) (a : A) :
    IsColimit (stageCocone E κ P X a) := by
  let J := CostructuredArrow I X
  have : EssentiallySmall.{w} J := inferInstanceAs (EssentiallySmall.{w} (CostructuredArrow I X))
  have : IsCardinalFiltered J κ := inferInstanceAs (IsCardinalFiltered (CostructuredArrow I X) κ)
  have : PreservesColimitsOfShape J P.toFunctor :=
    P.toFunctor.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ J
  have : PreservesColimitsOfShape J N := nervePreservesFilteredColimitsOfShape E κ J
  have : PreservesColimitsOfShape (CostructuredArrow I X) (stageFunctor E κ P a) := by
    unfold stageFunctor
    infer_instance
  exact isColimitOfPreserves (stageFunctor E κ P a) (evaluationColimit E κ X)

private noncomputable def pairOfStage {X : E} {a : A} (d : CostructuredArrow I X)
    (x : ((N).obj (P.obj ((I).obj d.left))).obj (op a)) :
    Value j ((N).obj X) ((j).obj a) :=
  ofPair j ((nerveEquiv E κ X d.left).symm d.hom)
    ((homEquiv I P ((j).obj a) ((j).obj d.left)).symm
      (nerveEquiv E κ (P.obj ((I).obj d.left)) a x))

private theorem comparisonValue_pairOfStage {X : E} {a : A} (d : CostructuredArrow I X)
    (x : ((N).obj (P.obj ((I).obj d.left))).obj (op a)) :
    comparisonValue E κ P X a (pairOfStage E κ P d x) =
      (stageCocone E κ P X a).ι.app d x := by
  change comparisonValue E κ P X a (pairOfStage E κ P d x) =
    ((N).map (P.map d.hom)).app (op a) x
  apply (nerveEquiv E κ (P.obj X) a).injective
  rw [pairOfStage, comparisonValue_apply, nerveEquiv_map]
  simp only [Equiv.apply_symm_apply]

private theorem pairOfStage_map {X : E} {a : A} {d e : CostructuredArrow I X} (f : d ⟶ e)
    (x : ((N).obj (P.obj ((I).obj d.left))).obj (op a)) :
    pairOfStage E κ P d x =
      pairOfStage E κ P e (((N).map (P.map ((I).map f.left))).app (op a) x) := by
  have w := CostructuredArrow.w f
  simp only [pairOfStage]
  rw [← w, ← nerveEquiv_symm_obj_map, ofPair_balance]
  congr 1
  apply (homEquiv I P ((j).obj a) ((j).obj e.left)).injective
  rw [homEquiv_comp_pure, Equiv.apply_symm_apply, Equiv.apply_symm_apply, nerveEquiv_map]

private theorem pairOfStage_surjective (X : E) (a : A) (q : Value j ((N).obj X) ((j).obj a)) :
    ∃ (d : CostructuredArrow I X) (x : ((N).obj (P.obj ((I).obj d.left))).obj (op a)),
      pairOfStage E κ P d x = q := by
  induction q using value_induction with
  | h b z h =>
    refine ⟨CostructuredArrow.mk (nerveEquiv E κ X b z),
      (nerveEquiv E κ (P.obj ((I).obj b)) a).symm (homEquiv I P ((j).obj _) ((j).obj _) h), ?_⟩
    change ofPair j ((nerveEquiv E κ X b).symm (nerveEquiv E κ X b z))
      ((homEquiv I P a b).symm (nerveEquiv E κ _ a ((nerveEquiv E κ _ a).symm
        (homEquiv I P a b h)))) = _
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

variable [P.toFunctor.IsCardinalAccessible κ]

private theorem comparisonValue_bijective (X : E) (a : A) :
    Function.Bijective (comparisonValue E κ P X a) := by
  have : IsFiltered (CostructuredArrow I X) := isFiltered_of_isCardinalFiltered _ κ
  have ht := stageIsColimit E κ P X a
  constructor
  · intro q q' h
    obtain ⟨d, x, rfl⟩ := pairOfStage_surjective E κ P X a q
    obtain ⟨e, y, rfl⟩ := pairOfStage_surjective E κ P X a q'
    rw [comparisonValue_pairOfStage, comparisonValue_pairOfStage] at h
    obtain ⟨k, f, g, eq⟩ := (Types.FilteredColimit.isColimit_eq_iff _ ht).mp h
    change ((N).map (P.map ((I).map f.left))).app (op a) x =
      ((N).map (P.map ((I).map g.left))).app (op a) y at eq
    rw [pairOfStage_map E κ P f, pairOfStage_map E κ P g, eq]
  · intro y
    obtain ⟨d, x, hx⟩ := Types.jointly_surjective_of_isColimit ht y
    exact ⟨pairOfStage E κ P d x, (comparisonValue_pairOfStage E κ P d x).trans hx⟩

/-- The nerve comparison for an accessible monad. -/
noncomputable def comparisonIso : N ⋙ (S).toFunctor ≅ P.toFunctor ⋙ N := by
  let c := comparisonHom E κ P
  have h (X : E) (a : Aᵒᵖ) : IsIso ((c.app X).app a) :=
    (isIso_iff_bijective _).mpr (comparisonValue_bijective E κ P X a.unop)
  have (X : E) : IsIso (c.app X) := NatIso.isIso_of_isIso_app _
  letI : IsIso c := NatIso.isIso_of_isIso_app _
  exact asIso c

@[simp]
theorem comparisonIso_hom : (comparisonIso E κ P).hom = comparisonHom E κ P := rfl

end FilteredColimit

theorem comparisonHom_laws :
    Specs.TopicsUA.OrdinaryMonadTheory.ComparisonLaws
      (E := E) (κ := κ) (comparisonHom E κ P) := by
  intro X
  constructor
  · apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro z
    change comparisonValue E κ P X a.unop (ofPair j z (𝟙 ((j).obj a.unop))) =
      ((N).map (P.η.app X)).app (op a.unop) z
    apply (nerveEquiv E κ (P.obj X) a.unop).injective
    rw [comparisonValue_apply, Equiv.apply_symm_apply, homEquiv_id, nerveEquiv_map,
      ← P.unit_naturality]
    rfl
  · apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h b q h =>
      induction q using value_induction with
      | h c z k =>
        change comparisonValue E κ P X a.unop (ofPair j z (h ≫ k)) =
          ((N).map (P.μ.app X)).app (op a.unop) (comparisonValue E κ P (P.obj X) a.unop
            (ofPair j (comparisonValue E κ P X b (ofPair j z k)) h))
        apply (nerveEquiv E κ (P.obj X) a.unop).injective
        simp only [comparisonValue_apply, Equiv.apply_symm_apply, homEquiv_comp,
          nerveEquiv_map, CategoryTheory.Functor.map_comp, Category.assoc]
        simp only [CategoryTheory.Functor.comp_obj, Equiv.apply_symm_apply]
        simp only [Category.assoc, P.mu_naturality]

theorem comparisonExists : Specs.TopicsUA.OrdinaryMonadTheory.ComparisonExistsAt E κ := by
  intro P _
  refine ⟨comparisonIso E κ P, ?_⟩
  change Specs.TopicsUA.OrdinaryMonadTheory.ComparisonFormula (E := E) (κ := κ)
    (comparisonHom E κ P) ∧ Specs.TopicsUA.OrdinaryMonadTheory.ComparisonLaws
      (E := E) (κ := κ) (comparisonHom E κ P)
  exact ⟨comparisonHom_formula E κ P, comparisonHom_laws E κ P⟩

section Models

private noncomputable def modelValue (X : P.Algebra) {a b : FreeArity I P} (h : a ⟶ b)
    (z : ((N).obj X.A).obj (op b)) : ((N).obj X.A).obj (op a) :=
  (nerveEquiv E κ X.A a).symm
    (homEquiv I P a b h ≫ P.map (nerveEquiv E κ X.A b z) ≫ X.a)

/-- The presheaf on free arities represented by an algebra, via the free adjunction. -/
noncomputable def modelPresheaf (X : P.Algebra) : (FreeArity I P)ᵒᵖ ⥤ Type w where
  obj a := ((N).obj X.A).obj (op a.unop)
  map f := ↾(modelValue E κ P X f.unop)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro z
    apply (nerveEquiv E κ X.A a.unop).injective
    change nerveEquiv E κ X.A a.unop
      (modelValue E κ P X (𝟙 a.unop) z) = nerveEquiv E κ X.A a.unop z
    simp only [modelValue, Equiv.apply_symm_apply, homEquiv_id, ← P.unit_naturality_assoc,
      X.unit, Category.comp_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    apply (nerveEquiv E κ X.A _).injective
    change (nerveEquiv E κ X.A _) (modelValue E κ P X (g.unop ≫ f.unop) z) =
      (nerveEquiv E κ X.A _) (modelValue E κ P X g.unop (modelValue E κ P X f.unop z))
    simp only [modelValue, Equiv.apply_symm_apply, homEquiv_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, ← P.mu_naturality_assoc, X.assoc]

/-- Algebra homomorphisms act on the presheaf by postcomposition. -/
noncomputable def algebraModels : P.Algebra ⥤ (FreeArity I P)ᵒᵖ ⥤ Type w where
  obj := modelPresheaf E κ P
  map {X Y} f :=
    { app := fun a => ((N).map f.f).app (op a.unop)
      naturality := by
        intro a b h
        apply ConcreteCategory.hom_ext
        intro z
        apply (nerveEquiv E κ Y.A b.unop).injective
        change nerveEquiv E κ Y.A b.unop
            (((N).map f.f).app (op b.unop) (modelValue E κ P X h.unop z)) =
          nerveEquiv E κ Y.A b.unop
            (modelValue E κ P Y h.unop (((N).map f.f).app (op a.unop) z))
        simp only [nerveEquiv_map, modelValue, Equiv.apply_symm_apply,
          CategoryTheory.Functor.map_comp, Category.assoc, f.h] }
  map_id X := by
    apply NatTrans.ext
    funext a
    change ((N).map (𝟙 X.A)).app (op a.unop) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext a
    change ((N).map (f.f ≫ g.f)).app (op a.unop) =
      ((N).map f.f).app (op a.unop) ≫ ((N).map g.f).app (op a.unop)
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- Via the free adjunction, model action is precomposition on algebra homs. -/
theorem modelPresheaf_map_represented (X : P.Algebra) {a b : FreeArity I P}
    (h : a ⟶ b) (g : (intoAlgebras I P).obj b ⟶ X) :
    nerveEquiv E κ X.A a
      ((modelPresheaf E κ P X).map h.op
        ((nerveEquiv E κ X.A b).symm ((P.adj.homEquiv ((I).obj b) X) g))) =
      (P.adj.homEquiv ((I).obj a) X) ((intoAlgebras I P).map h ≫ g) := by
  change nerveEquiv E κ X.A a
    (modelValue E κ P X h ((nerveEquiv E κ X.A b).symm ((P.adj.homEquiv ((I).obj b) X) g))) = _
  have hg := (P.adj.homEquiv ((I).obj b) X).symm_apply_apply g
  rw [Adjunction.homEquiv_counit, Monad.adj_counit] at hg
  have hg' : P.map ((P.adj.homEquiv ((I).obj b) X) g) ≫ X.a = g.f := by
    simpa only [Monad.Algebra.comp_f, Monad.free_map_f] using congrArg Monad.Algebra.Hom.f hg
  rw [modelValue, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hg', homEquiv_apply]
  rw [Adjunction.homEquiv_unit, Monad.adj_unit, Monad.forget_map, Monad.Algebra.comp_f]
  exact Category.assoc _ _ _

private theorem modelValue_pure (X : P.Algebra) {a b : A} (f : a ⟶ b)
    (z : ((N).obj X.A).obj (op b)) :
    modelValue E κ P X ((j).map f) z = ((N).obj X.A).map f.op z := by
  apply (nerveEquiv E κ X.A a).injective
  rw [modelValue, Equiv.apply_symm_apply, homEquiv_pure I P f, nerveEquiv_obj_map E κ,
    Category.assoc, ← P.unit_naturality_assoc, X.unit, Category.comp_id]

/-- Restriction of a model recovers the nerve of its underlying object. -/
noncomputable def algebraModelRestriction :
    algebraModels E κ P ⋙ restriction j ≅ P.forget ⋙ N :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun a => Iso.refl (((N).obj X.A).obj a))
    (by
      intro a b f
      simp only [Iso.refl_hom]
      apply ConcreteCategory.hom_ext
      intro z
      exact modelValue_pure E κ P X f.unop z))
    (by
      intro X Y f
      apply NatTrans.ext
      funext a
      change ((N).map f.f).app (op a.unop) ≫ 𝟙 _ =
        𝟙 _ ≫ ((N).map f.f).app a
      rw [Category.comp_id, Category.id_comp])

/-- The presheaf algebra of the attached model has action given by the comparison
followed by the nerve of the original algebra action. -/
theorem modelPresheaf_comparison_action (X : P.Algebra) :
    let e := ((algebraModelRestriction E κ P).app X).hom
    ((comparison j).obj (modelPresheaf E κ P X)).a ≫ e =
      (S).map e ≫ (comparisonHom E κ P).app X.A ≫ (N).map X.a := by
  intro e
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro q
  induction q using value_induction with
  | h b z h =>
    change modelValue E κ P X h z =
      ((N).map X.a).app (op a.unop) (comparisonValue E κ P X.A a.unop (ofPair j z h))
    apply (nerveEquiv E κ X.A a.unop).injective
    rw [modelValue, Equiv.apply_symm_apply, nerveEquiv_map E κ, comparisonValue_apply,
      Equiv.apply_symm_apply, Category.assoc]

theorem nervePreservesArityLimits (X : E) : PreservesArityLimits κ ((N).obj X) := by
  intro J _ hJ
  have : PreservesColimitsOfShape Jᵒᵖ I :=
    AritySkeleton.preservesColimitsOfShape E κ Jᵒᵖ ((hasCardinalLT_arrow_op_iff J κ).2 hJ)
  have : PreservesLimitsOfShape J (I).op := preservesLimitsOfShape_op J I
  change PreservesLimitsOfShape J ((I).op ⋙ (shrinkYoneda.{w}.obj X))
  infer_instance

theorem modelPresheaf_isModel (X : P.Algebra) :
    Specs.TopicsUA.OrdinaryTheory.isModel κ j (modelPresheaf E κ P X) := by
  intro J _ hJ
  have : PreservesLimitsOfShape J ((P.forget ⋙ N).obj X) :=
    nervePreservesArityLimits E κ X.A J hJ
  exact preservesLimitsOfShape_of_natIso ((algebraModelRestriction E κ P).app X).symm

/-- The algebra-to-model functor with values in the full category satisfying the model test. -/
noncomputable def toModels : P.Algebra ⥤ OrdinaryTheory.Models (theory E κ P) :=
  (Specs.TopicsUA.OrdinaryTheory.isModel κ j).lift
    (algebraModels E κ P) (modelPresheaf_isModel E κ P)

theorem algebraModelExists : Specs.TopicsUA.OrdinaryMonadTheory.AlgebraModelExistsAt E κ := by
  intro P
  refine ⟨algebraModels E κ P, algebraModelRestriction E κ P, ?_, ?_⟩
  · intro X a b h z
    change nerveEquiv E κ X.A a (modelValue E κ P X h z) = _
    change _ = homEquiv I P _ _ h ≫ P.map (nerveEquiv E κ X.A b z) ≫ X.a
    exact Equiv.apply_symm_apply _ _
  · exact modelPresheaf_isModel E κ P

end Models

section MonadMorphisms

variable {P Q : Monad E} (p : P ⟶ Q)

/-- Change of monad on the free arities, acting by postcomposition on Kleisli arrows. -/
noncomputable def changeFreeArity : FreeArity I P ⥤ FreeArity I Q where
  obj a := a
  map {a b} h := (homEquiv I Q a b).symm (homEquiv I P a b h ≫ p.app ((I).obj b))
  map_id a := by
    apply (homEquiv I Q a a).injective
    rw [Equiv.apply_symm_apply, homEquiv_id, homEquiv_id, p.app_η]
  map_comp {a b c} h k := by
    apply (homEquiv I Q a c).injective
    simp only [Equiv.apply_symm_apply, homEquiv_comp, Category.assoc, p.app_μ]
    rw [← CategoryTheory.Functor.map_comp_assoc, p.toNatTrans.naturality_assoc]

@[simp]
theorem changeFreeArity_map {a b : FreeArity I P} (h : a ⟶ b) :
    homEquiv I Q a b ((changeFreeArity E κ p).map h) =
      homEquiv I P a b h ≫ p.app ((I).obj b) :=
  Equiv.apply_symm_apply _ _

theorem changeFreeArity_comm : pureArity I P ⋙ changeFreeArity E κ p = pureArity I Q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.comp_map]
  apply (homEquiv I Q a b).injective
  rw [changeFreeArity_map, homEquiv_pure I P f, homEquiv_pure I Q f,
    Category.assoc, p.app_η]

private theorem transport_pair {B : Type w} [SmallCategory B] {j₁ j₂ : A ⥤ B}
    (h : j₁ = j₂) (W : Aᵒᵖ ⥤ Type w) (a b : A) (z : W.obj (op b))
    (f : j₁.obj a ⟶ j₁.obj b) :
    (eqToHom (congrArg (fun j' => (presheafMonad.{w,w,w,w,w} j').obj W) h)).app (op a)
        (ofPair j₁ z f) =
      ofPair j₂ z (eqToHom (CategoryTheory.Functor.congr_obj h a).symm ≫
        f ≫ eqToHom (CategoryTheory.Functor.congr_obj h b)) := by
  subst j₂
  simp

theorem changeFreeArity_compatibility :
    let F := changeFreeArity E κ p
    let comm := changeFreeArity_comm E κ p
    Specs.TopicsUA.OrdinaryMonadTheory.ChangeFormula (E := E) (κ := κ) p F comm ∧
      ∀ (cP : N ⋙ (presheafMonad (pureArity I P)).toFunctor ⟶ P.toFunctor ⋙ N)
        (cQ : N ⋙ (presheafMonad (pureArity I Q)).toFunctor ⟶ Q.toFunctor ⋙ N),
        Specs.TopicsUA.OrdinaryMonadTheory.ComparisonFormula (E := E) (κ := κ) cP →
        Specs.TopicsUA.OrdinaryMonadTheory.ComparisonFormula (E := E) (κ := κ) cQ →
        ∀ X : E,
          (triangleNatTrans (pureArity I P) F).app ((N).obj X) ≫
              eqToHom (congrArg (fun j' => (presheafMonad j').obj ((N).obj X)) comm) ≫ cQ.app X =
            cP.app X ≫ (N).map (p.app X) := by
  let F := changeFreeArity E κ p
  let comm := changeFreeArity_comm E κ p
  constructor
  · intro a b h
    change homEquiv I Q a b (eqToHom (rfl : a = a) ≫ F.map h ≫ eqToHom (rfl : b = b)) = _
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      (changeFreeArity_map E κ p h)
  · intro cP cQ hP hQ X
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h b z h =>
      change (cQ.app X).app (op a.unop)
          ((eqToHom (congrArg (fun j' => (presheafMonad.{w,w,w,w,w} j').obj ((N).obj X)) comm)).app
            (op a.unop) (ofPair (pureArity I P ⋙ F) z (F.map h))) =
        ((N).map (p.app X)).app (op a.unop)
          ((cP.app X).app (op a.unop) (ofPair (pureArity I P) z h))
      rw [transport_pair E κ comm]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply (nerveEquiv E κ (Q.obj X) a.unop).injective
      rw [hQ X a.unop b, nerveEquiv_map E κ, hP X a.unop b, changeFreeArity_map E κ p]
      simp only [Category.assoc, p.toNatTrans.naturality]

theorem changeExists : Specs.TopicsUA.OrdinaryMonadTheory.ChangeExistsAt E κ := by
  intro P Q p
  exact ⟨changeFreeArity E κ p, changeFreeArity_comm E κ p,
    changeFreeArity_compatibility E κ p⟩

@[simp]
theorem changeFreeArity_id (P : Monad E) :
    changeFreeArity E κ (𝟙 P) = 𝟭 (FreeArity I P) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.id_map]
  apply (homEquiv I P a b).injective
  rw [changeFreeArity_map]
  exact Category.comp_id _

set_option allowUnsafeReducibility true in
attribute [local reducible] changeFreeArity

theorem changeFreeArity_comp {R : Monad E} (q : Q ⟶ R) :
    changeFreeArity E κ (p ≫ q) = changeFreeArity E κ p ⋙ changeFreeArity E κ q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.comp_map]
  apply (homEquiv I R a b).injective
  rw [changeFreeArity_map, changeFreeArity_map, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm

/-- The functor assigning to each accessible monad its theory of labelled free arities. -/
noncomputable def theoryFunctor : AccessibleMonads E κ ⥤ OrdinaryTheory.{w,w} A κ where
  obj P := theory E κ P.obj
  map f := ⟨changeFreeArity E κ f.hom, changeFreeArity_comm E κ f.hom⟩
  map_id P := Specs.TopicsUA.OrdinaryTheory.hom_ext (changeFreeArity_id E κ P.obj)
  map_comp f g := Specs.TopicsUA.OrdinaryTheory.hom_ext (changeFreeArity_comp E κ f.hom g.hom)

end MonadMorphisms

end LocallyPresentable

end TopicsUA.OrdinaryMonadTheory
