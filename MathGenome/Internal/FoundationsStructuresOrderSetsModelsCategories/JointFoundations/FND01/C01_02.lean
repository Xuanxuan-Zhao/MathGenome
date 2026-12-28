import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C01_02
import Mathlib.Logic.Equiv.Basic

namespace JointFoundations.FND01.C01_02

theorem productUniversal : Specs.JointFoundations.FND01.C01_02.productUniversal := by
  intro I X Z a
  refine ⟨fun z i => a i z, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro g h
  exact funext fun z => funext fun i => congrFun (h i) z

theorem sumUniversal : Specs.JointFoundations.FND01.C01_02.sumUniversal := by
  intro I X Z b
  refine ⟨fun s => b s.1 s.2, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro g h
  exact funext fun ⟨i, x⟩ => congrFun (h i) x

theorem productReindex : Specs.JointFoundations.FND01.C01_02.productReindex := by
  intro I X J e
  exact ⟨(Equiv.piCongrLeft X e).symm, Equiv.piCongrLeft_symm_apply X e,
    Equiv.piCongrLeft_apply X e⟩

theorem sumReindex : Specs.JointFoundations.FND01.C01_02.sumReindex := by
  intro I X J e
  exact ⟨Equiv.sigmaCongrLeft (β := X) e, fun _ _ => rfl, fun _ _ => rfl⟩

theorem emptyIndex : Specs.JointFoundations.FND01.C01_02.emptyIndex := by
  intro I X h
  exact ⟨⟨fun i => (h.false i).elim, fun _ => funext fun i => (h.false i).elim⟩,
    ⟨fun s => h.false s.1⟩⟩

end JointFoundations.FND01.C01_02
