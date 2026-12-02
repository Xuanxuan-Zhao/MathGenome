import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryAritySkeleton
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityDensity
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Presentable.Dense

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace TopicsUA.AritySkeleton

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

/-- The canonical cocone for the diagram of arities over `X`. -/
noncomputable def evaluationCocone (X : E) :
    Cocone (CostructuredArrow.proj (inclusion E κ) X ⋙ inclusion E κ) :=
  Specs.TopicsUA.AritySkeleton.evaluationCoconeValue E κ X

@[simp]
theorem evaluationCocone_pt (X : E) : (evaluationCocone E κ X).pt = X := rfl

@[simp]
theorem evaluationCocone_ι_app (X : E) (a : CostructuredArrow (inclusion E κ) X) :
    (evaluationCocone E κ X).ι.app a = a.hom := rfl

/-- The category of arities over any object is small in the arity universe. -/
theorem smallIndexArrows (X : E) :
    Small.{w} (Arrow (CostructuredArrow (inclusion E κ) X)) :=
  (small_congr (Arrow.equivSigma _)).2 inferInstance

instance indexIsCardinalFiltered (X : E) :
    IsCardinalFiltered (CostructuredArrow (inclusion E κ) X) κ := by
  let F := CostructuredArrow.pre (equivalence E κ).functor (isCardinalPresentable E κ).ι X
  exact IsCardinalFiltered.of_equivalence κ F.asEquivalence.symm

local instance inclusionIsDense : (inclusion E κ).IsDense := by
  unfold inclusion
  infer_instance

/-- The canonical cocone exhibits `X` as a colimit of the arities over it. -/
noncomputable def evaluationColimit (X : E) : IsColimit (evaluationCocone E κ X) := by
  let F := inclusion E κ
  refine IsColimit.ofIsoColimit (F.denseAt X) (Cocone.ext (Iso.refl X) ?_)
  intro a
  change (𝟙 (F.obj a.left) ≫ a.hom) ≫ 𝟙 X = a.hom
  simp

theorem evaluationIsColimit (X : E) : Nonempty (IsColimit (evaluationCocone E κ X)) :=
  ⟨evaluationColimit E κ X⟩

/-- The restricted Yoneda nerve with values in the arity universe. -/
noncomputable def nerve : E ⥤ (AritySkeleton E κ)ᵒᵖ ⥤ Type w :=
  Specs.TopicsUA.AritySkeleton.nerveValue E κ

/-- The value of the nerve is the hom-set out of the chosen arity. -/
noncomputable def nerveHomEquiv (X : E) (a : (AritySkeleton E κ)ᵒᵖ) :
    ((nerve E κ).obj X).obj a ≃ ((inclusion E κ).obj a.unop ⟶ X) :=
  shrinkYonedaObjObjEquiv

@[simp]
theorem nerveHomEquiv_obj_map (X : E) {a b : (AritySkeleton E κ)ᵒᵖ}
    (f : a ⟶ b) (g : ((nerve E κ).obj X).obj a) :
    nerveHomEquiv E κ X b (((nerve E κ).obj X).map f g) =
      (inclusion E κ).map f.unop ≫ nerveHomEquiv E κ X a g :=
  shrinkYonedaObjObjEquiv_obj_map ((inclusion E κ).op.map f) g

@[simp]
theorem nerveHomEquiv_map_app {X Y : E} (f : X ⟶ Y)
    (a : (AritySkeleton E κ)ᵒᵖ) (g : ((nerve E κ).obj X).obj a) :
    nerveHomEquiv E κ Y a (((nerve E κ).map f).app a g) =
      nerveHomEquiv E κ X a g ≫ f :=
  shrinkYonedaObjObjEquiv_map_app g f

private noncomputable def nerveCompUliftIso :
    nerve E κ ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{v, w} ≅
      Presheaf.restrictedULiftYoneda.{w} (inclusion E κ) := by
  let restrict := (Functor.whiskeringLeft _ _ (Type (max w v))).obj (inclusion E κ).op
  exact Functor.isoWhiskerRight
    (shrinkYonedaUliftFunctorIso.{w, v, v, u} ≪≫ uliftYonedaIsoShrinkYoneda.{w, v, u}.symm)
    restrict

instance nerveFull : (nerve E κ).Full :=
  Functor.Full.of_comp_faithful_iso (nerveCompUliftIso E κ)

instance nerveFaithful : (nerve E κ).Faithful :=
  Functor.Faithful.of_comp_iso (nerveCompUliftIso E κ)

instance nervePreservesFilteredColimitsOfShape (J : Type uJ) [Category.{vJ} J]
    [EssentiallySmall.{w} J] [IsCardinalFiltered J κ] :
    PreservesColimitsOfShape J (nerve E κ) := by
  apply preservesColimitsOfShape_of_evaluation
  intro a
  let Q := nerve E κ ⋙ (evaluation (AritySkeleton E κ)ᵒᵖ (Type w)).obj a
  let a' := (inclusion E κ).op.obj a
  have h : IsCardinalPresentable a'.unop κ :=
    (isCardinalPresentable E κ).prop_ι_obj ((equivalence E κ).functor.obj a.unop)
  have := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall a'.unop κ J
  have hQ : PreservesColimitsOfShape J (Q ⋙ uliftFunctor.{v, w}) :=
    preservesColimitsOfShape_of_natIso
      (shrinkYonedaCompEvaluationCompUliftFunctorIsoUliftFunctor.{w, v, u} a').symm
  exact preservesColimitsOfShape_of_reflects_of_preserves Q uliftFunctor.{v, w}

end TopicsUA.AritySkeleton
