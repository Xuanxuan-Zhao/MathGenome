import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RightDerivedHomologyEdgeCoherence
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.LieHochschildSerre

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits
open DerivedCategory.Plus (Q homologyFunctor)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open AdvancedHomologicalAlgebra.LieHochschildSerre (composition_unit_on_complex)
open Specs.SchemeFoundations.RightDerivedHomologyEdgeCoherence

namespace SchemeFoundations.RightDerivedHomologyEdgeCoherence

section Ordinary

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* C] [Abelian C]
  (P P' : A ⥤ B) (G : B ⥤ C) [P.Additive] [P'.Additive] [G.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteLimits P'] [PreservesFiniteLimits G]

@[reassoc]
private lemma compareHomology_π (S : ShortComplex A) :
    (S.map P).homologyπ ≫ compareHomology P S = compareCycles P S ≫ P.map S.homologyπ :=
  (S.map P).π_descHomology _ _

theorem homologyComparisonCharacterization : homologyComparisonCharacterizationType := by
  intro A B _ _ _ _ P _ _ S f
  rw [← compareHomology_π P S, cancel_epi]

private lemma compareCycles_comp (S : ShortComplex A) :
    compareCycles (P ⋙ G) S = compareCycles G (S.map P) ≫ G.map (compareCycles P S) := by
  apply (cancel_mono ((P ⋙ G).map S.iCycles)).mp
  rw [compareCycles_i, assoc]
  change (S.map (P ⋙ G)).iCycles =
    compareCycles G (S.map P) ≫ G.map (compareCycles P S) ≫ G.map (P.map S.iCycles)
  rw [← G.map_comp, compareCycles_i, compareCycles_i]
  rfl

private lemma compareHomology_comp (S : ShortComplex A) :
    compareHomology (P ⋙ G) S =
      compareHomology G (S.map P) ≫ G.map (compareHomology P S) := by
  apply (cancel_epi ((S.map (P ⋙ G)).homologyπ)).mp
  rw [compareHomology_π, compareCycles_comp, assoc]
  change compareCycles G (S.map P) ≫ G.map (compareCycles P S) ≫ G.map (P.map S.homologyπ) =
    ((S.map P).map G).homologyπ ≫ compareHomology G (S.map P) ≫ G.map (compareHomology P S)
  rw [compareHomology_π_assoc, ← G.map_comp, ← G.map_comp, compareHomology_π]

@[reassoc]
private lemma compareCycles_naturality (t : P ⟶ P') (S : ShortComplex A) :
    ShortComplex.cyclesMap (S.mapNatTrans t) ≫ compareCycles P' S =
      compareCycles P S ≫ t.app S.cycles := by
  apply (cancel_mono (P'.map S.iCycles)).mp
  rw [assoc, compareCycles_i, ShortComplex.cyclesMap_i, assoc, ← t.naturality,
    compareCycles_i_assoc]
  rfl

private lemma compareHomology_naturality (t : P ⟶ P') (S : ShortComplex A) :
    ShortComplex.homologyMap (S.mapNatTrans t) ≫ compareHomology P' S =
      compareHomology P S ≫ t.app S.homology := by
  apply (cancel_epi (S.map P).homologyπ).mp
  rw [ShortComplex.homologyπ_naturality_assoc, compareHomology_π, compareHomology_π_assoc,
    compareCycles_naturality_assoc, t.naturality]

theorem cochainNaturality : cochainNaturalityType := by
  intro A B _ _ _ _ P P' _ _ _ _ t q K
  exact compareHomology_naturality P P' t (K.obj.sc q)

end Ordinary

section Models

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]

private lemma ext_on_injective_models {E : Type*} [Category* E]
    {F F' : DerivedCategory.Plus A ⥤ E} (α β : F ⟶ F')
    (h : ∀ I : CochainComplex.Plus (InjectiveObject A),
      α.app (Q.obj ((InjectiveObject.ι A).mapCochainComplexPlus.obj I)) =
        β.app (Q.obj ((InjectiveObject.ι A).mapCochainComplexPlus.obj I))) : α = β := by
  let J := (CochainComplex.Plus.localizerMorphism A).functor ⋙ Q
  let : J.EssSurj := (CochainComplex.Plus.localizerMorphism A).essSurj_of_hasRightResolutions Q
  ext X
  let e := J.objObjPreimageIso X
  apply (cancel_epi (F.map e.hom)).mp
  rw [α.naturality, β.naturality]
  exact congrArg (fun f => f ≫ F'.map e.hom) (h (J.objPreimage X))

variable (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P]

/-- Express normalization with both source and target still in the localized model. -/
@[reassoc]
private lemma normalized_on_model (q : ℤ) (edge : Edge P q) (h : IsNormalized P q edge)
    (K : CochainComplex.Plus A) :
    (homologyFunctor B q).map (P.rightDerivedFunctorPlusUnit.app K) ≫ edge.app (Q.obj K) =
      (localizedHomology B q).hom.app (P.mapCochainComplexPlus.obj K) ≫
        compareHomology P (K.obj.sc q) ≫ P.map ((localizedHomology A q).inv.app K) := by
  let eA : (homologyFunctor A q).obj (Q.obj K) ≅ (K.obj.sc q).homology :=
    (localizedHomology A q).app K
  let eB : (homologyFunctor B q).obj (Q.obj (P.mapCochainComplexPlus.obj K)) ≅
      ((K.obj.sc q).map P).homology :=
    (localizedHomology B q).app (P.mapCochainComplexPlus.obj K)
  let u : (homologyFunctor B q).obj (Q.obj (P.mapCochainComplexPlus.obj K)) ⟶
      (homologyFunctor B q).obj (P.rightDerivedFunctorPlus.obj (Q.obj K)) :=
    (homologyFunctor B q).map (P.rightDerivedFunctorPlusUnit.app K)
  let d := compareHomology P (K.obj.sc q)
  apply (cancel_epi eB.inv).mp
  apply (cancel_mono (P.map eA.hom)).mp
  change (eB.inv ≫ u ≫ edge.app (Q.obj K)) ≫ P.map eA.hom =
    (eB.inv ≫ eB.hom ≫ d ≫ P.map eA.inv) ≫ P.map eA.hom
  rw [eB.inv_hom_id_assoc, assoc d, ← P.map_comp, eA.inv_hom_id, P.map_id, comp_id]
  have hK : eB.inv ≫ u ≫ edge.app (Q.obj K) ≫ P.map eA.hom = d := h K
  simpa only [assoc] using hK

end Models

/-- The normalized edge of a composite is the composite of the normalized edges
after the canonical right-derived composition comparison. -/
theorem composition : compositionType := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ P G _ _ _ _ q edgeP edgeG edgePG hP hG hPG
  let H := homologyFunctor C q
  let H' := homologyFunctor B q
  let rhs : Edge (P ⋙ G) q :=
    (whiskerRight (comparisonValue P G) H) ≫
      (Functor.associator _ _ _).hom ≫ whiskerLeft P.rightDerivedFunctorPlus edgeG ≫
      (Functor.associator _ _ _).inv ≫ whiskerRight edgeP G ≫ (Functor.associator _ _ _).hom
  have h : edgePG = rhs := by
    apply ext_on_injective_models
    intro I
    let K := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
    have : IsIso ((P ⋙ G).rightDerivedFunctorPlusUnit.app K) := by
      dsimp only [K]
      infer_instance
    apply (cancel_epi (H.map ((P ⋙ G).rightDerivedFunctorPlusUnit.app K))).mp
    simp only [rhs, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
      associator_hom_app, associator_inv_app, id_comp, comp_id]
    change H.map ((P ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫ edgePG.app (Q.obj K) =
      H.map ((P ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
        H.map ((comparisonValue P G).app (Q.obj K)) ≫
        edgeG.app (P.rightDerivedFunctorPlus.obj (Q.obj K)) ≫ G.map (edgeP.app (Q.obj K))
    rw [← H.map_comp_assoc, composition_unit_on_complex, H.map_comp, assoc]
    have hn := edgeG.naturality (P.rightDerivedFunctorPlusUnit.app K)
    change H.map (G.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnit.app K)) ≫
        edgeG.app (P.rightDerivedFunctorPlus.obj (Q.obj K)) =
      edgeG.app (Q.obj (P.mapCochainComplexPlus.obj K)) ≫
        G.map (H'.map (P.rightDerivedFunctorPlusUnit.app K)) at hn
    rw [reassoc_of% hn, normalized_on_model (P ⋙ G) q edgePG hPG,
      normalized_on_model_assoc G q edgeG hG, ← G.map_comp]
    rw [normalized_on_model P q edgeP hP]
    let eA : (homologyFunctor A q).obj (Q.obj K) ≅ (K.obj.sc q).homology :=
      (localizedHomology A q).app K
    let eB : H'.obj (Q.obj (P.mapCochainComplexPlus.obj K)) ≅ ((K.obj.sc q).map P).homology :=
      (localizedHomology B q).app (P.mapCochainComplexPlus.obj K)
    let eC : H.obj (Q.obj ((P ⋙ G).mapCochainComplexPlus.obj K)) ≅
        (((K.obj.sc q).map P).map G).homology :=
      (localizedHomology C q).app ((P ⋙ G).mapCochainComplexPlus.obj K)
    let dP := compareHomology P (K.obj.sc q)
    let dG := compareHomology G ((K.obj.sc q).map P)
    let dPG := compareHomology (P ⋙ G) (K.obj.sc q)
    have hc : dPG = dG ≫ G.map dP := compareHomology_comp P G _
    change eC.hom ≫ dPG ≫ G.map (P.map eA.inv) =
      eC.hom ≫ (dG ≫ G.map eB.inv) ≫ G.map (eB.hom ≫ dP ≫ P.map eA.inv)
    rw [hc]
    simp only [assoc, ← G.map_comp, eB.inv_hom_id_assoc]

  intro X
  simpa only [rhs, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    associator_hom_app, associator_inv_app, id_comp, comp_id] using congrArg (fun t => t.app X) h

/-- Changing the underived functor by a natural isomorphism commutes with
the normalized edge and its total right derivative. -/
theorem naturalityIso : naturalityIsoType := by
  intro A B _ _ _ _ _ _ _ P P' _ _ _ _ e q edgeP edgeP' hP hP'
  let H := homologyFunctor B q
  let H' := homologyFunctor A q
  let t := e.hom
  let lhs : P.rightDerivedFunctorPlus ⋙ H ⟶ H' ⋙ P' := whiskerRight t.rightDerivedFunctorPlus H ≫ edgeP'
  let rhs : P.rightDerivedFunctorPlus ⋙ H ⟶ H' ⋙ P' :=
    edgeP ≫ whiskerLeft H' t
  have h : lhs = rhs := by
    apply ext_on_injective_models
    intro I
    let K := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
    have : IsIso (P.rightDerivedFunctorPlusUnit.app K) := by
      dsimp only [K]
      infer_instance
    apply (cancel_epi (H.map (P.rightDerivedFunctorPlusUnit.app K))).mp
    let m := t.mapCochainComplexPlus.app K
    change H.map (P.rightDerivedFunctorPlusUnit.app K) ≫
        H.map (t.rightDerivedFunctorPlus.app (Q.obj K)) ≫ edgeP'.app (Q.obj K) =
      H.map (P.rightDerivedFunctorPlusUnit.app K) ≫ edgeP.app (Q.obj K) ≫
        t.app (H'.obj (Q.obj K))
    rw [← H.map_comp_assoc, t.rightDerivedFunctorPlus_fac_app, H.map_comp, assoc,
      normalized_on_model P' q edgeP' hP', normalized_on_model_assoc P q edgeP hP]
    have hn := (localizedHomology B q).hom.naturality m
    change H.map (Q.map m) ≫ (localizedHomology B q).hom.app (P'.mapCochainComplexPlus.obj K) =
      (localizedHomology B q).hom.app (P.mapCochainComplexPlus.obj K) ≫
        (HomologicalComplex.homologyFunctor B (.up ℤ) q).map m.hom at hn
    rw [reassoc_of% hn]
    let eA : H'.obj (Q.obj K) ≅ (K.obj.sc q).homology := (localizedHomology A q).app K
    let eB : H.obj (Q.obj (P.mapCochainComplexPlus.obj K)) ≅ ((K.obj.sc q).map P).homology :=
      (localizedHomology B q).app (P.mapCochainComplexPlus.obj K)
    let d := compareHomology P (K.obj.sc q)
    let d' := compareHomology P' (K.obj.sc q)
    let n : ((K.obj.sc q).map P).homology ⟶ ((K.obj.sc q).map P').homology :=
      (HomologicalComplex.homologyFunctor B (.up ℤ) q).map m.hom
    have hc : n ≫ d' = d ≫ t.app (K.obj.sc q).homology := cochainNaturality P P' t q K
    change eB.hom ≫ n ≫ d' ≫ P'.map eA.inv =
      eB.hom ≫ (d ≫ P.map eA.inv) ≫ t.app (H'.obj (Q.obj K))
    rw [← assoc n, hc, assoc d, ← t.naturality, assoc d]

  intro X
  exact congrArg (fun t' => t'.app X) h

end SchemeFoundations.RightDerivedHomologyEdgeCoherence
