import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ExactCohomology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C05_03

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace JointFoundations.FND08.C05_04

universe v u v' u' v'' u''

attribute [local instance] HasDerivedCategory.standard

theorem derivedExact :
    Specs.JointFoundations.FND08.C05_04.derivedExact.{v,u,v',u'} := by
  intro A _ _ B _ _ F _ h
  let : F.PreservesHomology := ⟨h.1, h.2⟩
  let := F.preservesFiniteLimits_of_preservesHomology
  let := F.preservesFiniteColimits_of_preservesHomology
  refine ⟨⟨F.mapDerivedCategoryFactors⟩, ⟨F.mapDerivedCategoryFactorsh⟩, fun n => ?_⟩
  obtain ⟨_, e, _⟩ := exactCohomology F h n
  -- Compare on complexes first, then descend the isomorphism along Q.
  let ff := Localization.fullyFaithfulWhiskeringLeft (Q (C := A))
    (HomologicalComplex.quasiIso A (.up ℤ)) B
  refine ⟨ff.preimageIso ?_⟩
  exact (Functor.associator Q F.mapDerivedCategory (homologyFunctor B n)).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (homologyFunctorFactors B n) ≪≫ e ≪≫
    Functor.isoWhiskerRight (homologyFunctorFactors A n).symm F ≪≫
    Functor.associator _ _ _

theorem derivedId : Specs.JointFoundations.FND08.C05_04.derivedId.{v,u} := by
  intro A _ _
  refine ⟨Functor.mapDerivedCategoryIdIso A, Functor.mapDerivedCategoryIdIso_hom_app, ?_⟩
  intro e he
  apply Iso.ext
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ))
  intro X
  exact (he X).trans (Functor.mapDerivedCategoryIdIso_hom_app X).symm

theorem derivedComp :
    Specs.JointFoundations.FND08.C05_04.derivedComp.{v,u,v',u',v'',u''} := by
  intro A _ _ B _ _ C _ _ F _ G _ h k
  let : F.PreservesHomology := ⟨h.1, h.2⟩
  let := F.preservesFiniteLimits_of_preservesHomology
  let := F.preservesFiniteColimits_of_preservesHomology
  let : G.PreservesHomology := ⟨k.1, k.2⟩
  let := G.preservesFiniteLimits_of_preservesHomology
  let := G.preservesFiniteColimits_of_preservesHomology
  refine ⟨F.mapDerivedCategoryCompIso G,
    F.mapDerivedCategoryCompIso_hom_app_Q_obj G, ?_⟩
  intro e he
  apply Iso.ext
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ))
  intro X
  exact (he X).trans (F.mapDerivedCategoryCompIso_hom_app_Q_obj G X).symm

end JointFoundations.FND08.C05_04
