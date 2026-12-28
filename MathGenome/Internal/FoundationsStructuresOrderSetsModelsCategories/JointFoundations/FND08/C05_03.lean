import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Complexes

open CategoryTheory DerivedCategory
namespace JointFoundations.FND08.C05_03

universe v u

attribute [local instance] HasDerivedCategory.standard

theorem quasiIsomorphisms : Specs.JointFoundations.FND08.C05_03.quasiIsomorphisms.{v,u} := by
  intro A _ _
  constructor
  · intro X Y f
    exact ⟨HomologicalComplex.mem_quasiIso_iff f, isQuasiIsomorphism_iff f,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff f).trans
        (HomologicalComplex.mem_quasiIso_iff f)⟩
  · intro X Y f
    exact HomotopyCategory.mem_quasiIso_iff f

theorem localizations : Specs.JointFoundations.FND08.C05_03.localizations.{v,u} := by
  intro A _ _
  exact ⟨inferInstance, inferInstance, ⟨quotientCompQhIso A⟩⟩

theorem roofs : Specs.JointFoundations.FND08.C05_03.roofs.{v,u} := by
  intro A _ _ W L h X Y
  exact ⟨fun f => Localization.exists_leftFraction L W f,
    fun r s => MorphismProperty.LeftFraction.map_eq_iff L W r s,
    fun f => Localization.exists_rightFraction L W f,
    fun r s => MorphismProperty.RightFraction.map_eq_iff L W r s⟩

theorem verdierQuotient : Specs.JointFoundations.FND08.C05_03.verdierQuotient.{v,u} := by
  intro A _ _ S
  exact ⟨fun X => HomotopyCategory.mem_subcategoryAcyclic_iff X, inferInstance,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic A, inferInstance, inferInstance⟩

end JointFoundations.FND08.C05_03
