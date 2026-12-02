import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryArityDensity
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityNerveImage
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Presheaf

open CategoryTheory CategoryTheory.Limits

universe w v u vJ uJ

namespace TopicsUA.AritySkeleton

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

/-- The arrow bound lets us test preservation using shapes in the arity universe. -/
theorem preservesSmallLimitsOfShape
    {W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w} (hW : preservesSmallLimits E κ W)
    (J : Type uJ) [Category.{vJ} J] (hJ : HasCardinalLT (Arrow J) κ) :
    PreservesLimitsOfShape J W := by
  have : Small.{w} (Arrow J) := hJ.small
  have : Small.{w} J := small_of_small_arrow J
  have : LocallySmall.{w} J := locallySmall_of_small_arrow J
  let e := (Shrink.equivalence.{w} J).trans (ShrinkHoms.equivalence.{w} (Shrink.{w} J))
  have := hW (ShrinkHoms.{w} (Shrink.{w} J)) (by simpa using hJ)
  exact preservesLimitsOfShape_of_equiv e.symm W

/-- The nerve presheaf sends the designated colimits of arities to limits. -/
theorem nervePreservesSmallLimits (X : E) : preservesSmallLimits E κ ((nerve E κ).obj X) := by
  intro J _ hJ
  have := preservesColimitsOfShape E κ Jᵒᵖ (by simpa using hJ)
  have := preservesLimitsOfShape_op J (inclusion E κ)
  change PreservesLimitsOfShape J ((inclusion E κ).op ⋙ shrinkYoneda.{w}.obj X)
  infer_instance

/-- A small diagram of elements admits a cocone from the limit of the opposite diagram.
The category of elements has that limit because the presheaf preserves the projected limit. -/
theorem elementsIsCardinalFiltered (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w)
    (hW : preservesSmallLimits E κ W) : IsCardinalFiltered W.Elementsᵒᵖ κ where
  nonempty_cocone {J} _ F hJ := by
    have := hW Jᵒᵖ (by simpa using hJ)
    have : HasLimitsOfShape Jᵒᵖ (AritySkeleton E κ)ᵒᵖ :=
      (hasLimitsOfShape_opposite_iff).2
        (hasColimitsOfShape E κ Jᵒᵖᵒᵖ (by simpa using hJ))
    -- The limit in the category of elements also exists for the empty diagram.
    exact ⟨coconeOfConeLeftOp (limit.cone F.leftOp)⟩

/-- At an arity the nerve is the presheaf represented by that arity. -/
private noncomputable def arityNerveIso :
    uliftYoneda.{w} (C := AritySkeleton E κ) ≅ inclusion E κ ⋙ nerve E κ := by
  let i := inclusion E κ
  let h := Functor.FullyFaithful.ofFullyFaithful i
  refine NatIso.ofComponents (fun a ↦ NatIso.ofComponents (fun b ↦
    (Equiv.ulift.trans (h.homEquiv.trans (nerveHomEquiv E κ (i.obj a) b).symm)).toIso) ?_) ?_
  · intro b c f
    ext x
    apply (nerveHomEquiv E κ _ c).injective
    simp [h, i, Equiv.ulift, uliftYoneda_obj_map, nerveHomEquiv_obj_map, ← Functor.map_comp]
  · intro a b f
    ext c x
    apply (nerveHomEquiv E κ _ c).injective
    simp [h, i, Equiv.ulift, uliftYoneda_map_app, nerveHomEquiv_map_app, ← Functor.map_comp]

/-- The nerve of the colimit of the arities of a presheaf preserving the designated
limits is isomorphic to that presheaf. -/
theorem nerveOfElementsColimit (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w)
    (hW : preservesSmallLimits E κ W) :
    Nonempty ((nerve E κ).obj
      (colimit ((Functor.Elements.π W).leftOp ⋙ inclusion E κ)) ≅ W) := by
  have := elementsIsCardinalFiltered E κ W hW
  let p := (Functor.Elements.π W).leftOp
  let D := p ⋙ inclusion E κ
  let e : D ⋙ nerve E κ ≅ Presheaf.functorToRepresentables W :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft p (arityNerveIso E κ).symm
  exact ⟨preservesColimitIso (nerve E κ) D ≪≫ HasColimit.isoOfNatIso e ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (Presheaf.colimitOfRepresentable W)⟩

/-- The replete essential image of the nerve consists exactly of the presheaves
preserving limits of shapes with fewer than `κ` arrows. -/
theorem nerveEssImageIff (W : (AritySkeleton E κ)ᵒᵖ ⥤ Type w) :
    (nerve E κ).essImage W ↔ preservesSmallLimits E κ W := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩ J _ hJ
    have := nervePreservesSmallLimits E κ X J hJ
    exact preservesLimitsOfShape_of_natIso e
  · intro hW
    exact ⟨_, nerveOfElementsColimit E κ W hW⟩

/-- The nerve induces an equivalence onto the full subcategory of presheaves preserving
the designated limits. -/
theorem nerveEquivalence :
    ∃ e : E ≌ (preservesSmallLimits E κ).FullSubcategory,
      Nonempty (e.functor ⋙ (preservesSmallLimits E κ).ι ≅ nerve E κ) := by
  let P := preservesSmallLimits E κ
  let F := P.lift (nerve E κ) (nervePreservesSmallLimits E κ)
  have : F.EssSurj := ⟨fun W ↦ by
    obtain ⟨X, ⟨e⟩⟩ := (nerveEssImageIff E κ W.obj).2 W.property
    exact ⟨X, ⟨P.isoMk e⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ⟨P.liftCompιIso _ _⟩⟩

end TopicsUA.AritySkeleton
