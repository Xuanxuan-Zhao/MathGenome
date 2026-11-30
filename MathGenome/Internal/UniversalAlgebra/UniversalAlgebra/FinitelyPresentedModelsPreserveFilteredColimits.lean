import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitelyPresentedModelsPreserveFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.NonemptyEquationalFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Presentations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RetractsOfFinitePresentations
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Batteries.Tactic.OpenPrivate

universe s a f x u v w z t

namespace UniversalAlgebra.NonemptyEquationalModel

open CategoryTheory CategoryTheory.Limits
open NonemptyEquationalFilteredColimitSpec (carrierDiagram AlgebraLegs)
open private free_hom_ext presented_hom_ext from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RetractsOfFinitePresentations

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)}
  {A : NonemptyEquationalModel.{s, a} S E} {X : Type x}
  {F : Free.{s, x, f} S E X} {R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)}
  {mark : X → A.Carrier}
  {J : Type v} [Category.{w} J] [IsFiltered J]
  {D : J ⥤ NonemptyEquationalModel.{s, u} S E}
  {c : (carrierDiagram D).CoconeTypes.{z}} {M : Algebra S c.pt}

private theorem descend_relation_equalities (hc : c.IsColimit) {i : J}
    {I : Type x} [Finite I] (l r : I → (D.obj i).Carrier)
    (h : ∀ p, c.ι i (l p) = c.ι i (r p)) :
    ∃ (j : J) (g : i ⟶ j), ∀ p, D.map g (l p) = D.map g (r p) := by
  obtain ⟨k, g, g', hg⟩ := (carrier_tuple_lift_eq_iff hc l r).mp h
  let e := IsFiltered.coeqHom g g'
  refine ⟨IsFiltered.coeq g g', g ≫ e, fun p => ?_⟩
  calc
    D.map (g ≫ e) (l p) = D.map e (D.map g (l p)) :=
      ConcreteCategory.congr_hom (D.map_comp g e) _
    _ = D.map e (D.map g' (r p)) := congrArg (D.map e) (hg p)
    _ = D.map (g' ≫ e) (r p) :=
      (ConcreteCategory.congr_hom (D.map_comp g' e) _).symm
    _ = D.map (g ≫ e) (r p) := by rw [IsFiltered.coeq_condition g g']

private theorem hom_lifts_to_stage [Finite X] (hR : R.Finite) (hA : Presents F R A mark)
    (hc : c.IsColimit) (hM : AlgebraLegs D c M) (hne : Nonempty c.pt)
    (hME : M.SatisfiesIdentities E) (h : Hom A.algebra M) :
    ∃ (i : J) (g : Hom A.algebra (D.obj i).algebra), (homCocone D A c M hM).ι i g = h := by
  let B := ofAlgebra M hne hME
  obtain ⟨e, he⟩ := hA
  let θ := presentationCongruence F R
  let q := e.toHom.comp θ.quotientMap
  -- The finite tuple theorem places the empty marking at a stage as well.
  obtain ⟨i, a, ha⟩ := carrier_tuple_lift hc (fun x => h (mark x))
  obtain ⟨l, hl, _⟩ := F.existsUnique_extension (D.obj i) a
  let leg (j : J) : Hom (D.obj j).algebra B.algebra := ⟨c.ι j, hM j⟩
  have hcomp : (leg i).comp l = h.comp q :=
    free_hom_ext F (B := B) (fun x => by
      change c.ι i (l (F.generator x)) = h (e (θ.quotientMap (F.generator x)))
      rw [hl x, he x]
      exact ha x)
  have q_rel {b d : F.model.val.val.Carrier} (hbd : (b, d) ∈ R) : q b = q d :=
    congrArg e ((θ.quotientMap_eq_iff b d).mpr
      (Congruence.rel_le_generated _ (fun b d => (b, d) ∈ R) hbd))
  have heq (p : R) : c.ι i (l p.val.1) = c.ι i (l p.val.2) :=
    (DFunLike.congr_fun hcomp p.val.1).trans
      ((congrArg h (q_rel p.property)).trans (DFunLike.congr_fun hcomp p.val.2).symm)
  let : Finite R := hR.to_subtype
  obtain ⟨j, g, hg⟩ := descend_relation_equalities hc
    (fun p : R => l p.val.1) (fun p : R => l p.val.2) heq
  let transition : Hom (D.obj i).algebra (D.obj j).algebra := D.map g
  let l' := transition.comp l
  have identifies (b d : F.model.val.val.Carrier) (hbd : (b, d) ∈ R) : l' b = l' d :=
    hg ⟨(b, d), hbd⟩
  let factored := Presentation.factorTo (F := toNonemptyAlg F.model)
    (A := (D.obj j).toNonemptyAlg) (fun b d => (b, d) ∈ R) l' identifies
  let hStage : Hom A.algebra (D.obj j).algebra := factored.comp e.symm.toHom
  refine ⟨j, hStage, presented_hom_ext (F := F) (R := R) (B := B) ⟨e, he⟩ ?_⟩
  intro x
  have haStage : hStage (mark x) = D.map g (a x) := by
    rw [← he x]
    change factored (e.toEquiv.symm (e (θ.quotientMap (F.generator x)))) = transition (a x)
    rw [e.toEquiv.symm_apply_apply]
    change transition (l (F.generator x)) = transition (a x)
    rw [hl x]
  change c.ι j (hStage (mark x)) = h (mark x)
  rw [haStage]
  exact (c.ι_naturality_apply g (a x)).trans (ha x)

/-- The canonical comparison on the original hom sets is bijective. -/
theorem Presents.filteredHomComparison_bijective (hX : Finite X) (hR : R.Finite)
    (hA : Presents F R A mark)
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ NonemptyEquationalModel.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}) (hc : c.IsColimit)
    (M : Algebra S c.pt) (hM : AlgebraLegs D c M) :
    Function.Bijective ((homDiagram D A).descColimitType (homCocone D A c M hM)) := by
  let : Finite X := hX
  constructor
  · apply (homCocone D A c M hM).descColimitType_injective_iff_of_isFiltered.mpr
    intro i j g h heq
    change Hom A.algebra (D.obj i).algebra at g
    change Hom A.algebra (D.obj j).algebra at h
    let leg (k : J) : Hom (D.obj k).algebra M := ⟨c.ι k, hM k⟩
    change (leg i).comp g = (leg j).comp h at heq
    have hmark (x : X) : c.ι i (g (mark x)) = c.ι j (h (mark x)) :=
      DFunLike.congr_fun heq (mark x)
    obtain ⟨k, p, q, hpq⟩ := (carrier_tuple_lift_eq_iff hc
      (fun x => g (mark x)) (fun x => h (mark x))).mp hmark
    exact ⟨k, p, q, presented_hom_ext hA (B := D.obj k) hpq⟩
  · apply (homCocone D A c M hM).descColimitType_surjective_iff.mpr
    intro h
    obtain ⟨hne, N, _, hNE, hUnique⟩ := colimit_of_carrier_cocone D c hc
    exact hom_lifts_to_stage hR hA hc hM hne (hUnique M hM ▸ hNE) h

/-- The ordinary covariant hom functor preserves filtered colimits that are small
in the working carrier universe. -/
theorem HasFinitePresentation.preservesFilteredColimitsOfShape (hA : HasFinitePresentation A)
    {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{a} J] :
    PreservesColimitsOfShape J (coyoneda.obj (Opposite.op A)) := by
  obtain ⟨n, F, R, hR, mark, hA⟩ := hA
  let : PreservesColimitsOfShape J (forget.{s, a} S E) :=
    forgetPreservesFilteredColimitsOfShape
  refine ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  let cCarrier := (carrierDiagram D).coconeTypesEquiv.symm ((forget S E).mapCocone c)
  have hcCarrier : cCarrier.IsColimit :=
    (Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨isColimitOfPreserves (forget S E) hc⟩
  have hM : AlgebraLegs D cCarrier c.pt.algebra := fun j σ x =>
    (show Hom (D.obj j).algebra c.pt.algebra from c.ι.app j).map_op σ x
  exact ((Types.isColimit_iff_coconeTypesIsColimit _).mpr
    ⟨hA.filteredHomComparison_bijective (Finite.of_fintype (Fin n)) hR
      D cCarrier hcCarrier c.pt.algebra hM⟩).some

/-- The hom functor of the enlarged model preserves every filtered diagram of
the given shape in the common ambient category. -/
theorem HasFinitePresentation.preservesAmbientFilteredColimitsOfShape (hA : HasFinitePresentation A)
    {J : Type v} [Category.{w} J] [IsFiltered J] :
    PreservesColimitsOfShape J
      (coyoneda.obj (Opposite.op (lift.{s, a, max v w t} A))) := by
  let : Small.{max a v w t} J := small_max.{max a w t, v} J
  have hLift : HasFinitePresentation (lift.{s, a, max v w t} A) :=
    (lift_hasFinitePresentation_iff A).mpr hA
  exact hLift.preservesFilteredColimitsOfShape

end UniversalAlgebra.NonemptyEquationalModel
