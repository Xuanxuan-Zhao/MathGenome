import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Quillen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ProjectiveModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C05_03

open DerivedFormalization.Model.Complexes

namespace JointFoundations.FND08.D03_02

universe w v₁ v₂ u₁ u₂ u

theorem derivedQuillen : Specs.JointFoundations.FND08.D03_02.derivedQuillen.{w,v₁,v₂,u₁,u₂} :=
  Quillen.quillen.{w,v₁,v₂,u₁,u₂}

theorem projectiveDerived : Specs.JointFoundations.FND08.D03_02.projectiveDerived.{u} := by
  intro S _ C W P L
  obtain ⟨h, m, hw, hp, hl, hf⟩ := projectiveModel S
  let M : ProjectiveModel S := ⟨m, hw, hp, hl⟩
  exact ⟨h, m, hw, hp, hl, hf, (C05_03.localizations (ModuleCat.{u} S)).2.1,
    projectiveDerivedComparison S M⟩

end JointFoundations.FND08.D03_02
