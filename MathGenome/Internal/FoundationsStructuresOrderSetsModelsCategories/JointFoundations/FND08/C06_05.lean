import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Topoi

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf

namespace JointFoundations.FND08
universe u

theorem spaceSheafTopos : Specs.JointFoundations.FND08.spaceSheafTopos.{u} := by
  intro X
  exact ⟨Opens X, inferInstance, Opens.grothendieckTopology X, ⟨CategoryTheory.Equivalence.refl⟩⟩

theorem continuousGeometricMorphism :
    Specs.JointFoundations.FND08.continuousGeometricMorphism.{u} := by
  intro X Y f D P J L
  let K := Opens.grothendieckTopology Y
  have adj : L ⊣ D :=
    Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) (Type u) K J
  have lex : PreservesFiniteLimits L := by
    change PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) (Type u) K J)
    infer_instance
  refine ⟨⟨⟨L, D, adj, lex⟩, rfl, rfl⟩, fun G => rfl, ?_, ?_⟩
  · intro F U
    exact ⟨IsColimit.coconePointUniqueUpToIso
      ((Opens.map f).op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F.obj (op U))
      (colimit.isColimit _)⟩
  · intro F x
    have : IsIso (stalkPullbackHom (Type u) f F.obj x) :=
      (stalkPullbackIso (Type u) f F.obj x).isIso_hom
    have h : IsIso ((stalkFunctor (Type u) x).map (CategoryTheory.toSheafify J (P.obj F.obj))) :=
      stalkFunctor_map_unit_toSheafify_isIso x (Type u) (P.obj F.obj)
    exact (isIso_comp_left_iff (stalkPullbackHom (Type u) f F.obj x) _).mpr h

end JointFoundations.FND08
