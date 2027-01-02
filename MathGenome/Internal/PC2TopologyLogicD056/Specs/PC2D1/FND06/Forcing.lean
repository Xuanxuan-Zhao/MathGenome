import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceTruth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03

open JointFoundations.FND02 PC2D1.FND06.ForceData
universe u
namespace PC2D1.FND06.Forcing.Expected

def setCase : Prop := Specs.JointFoundations.FND02.extensionTheorem_type.{u}

def preservation : Prop :=
  ∀ (W : Set ZFSet.{u}) (P R o G : ZFSet.{u}), forcing W P R o → generic W P R G →
    let U := extension W P G
    SetTheory.transitiveModel Vmem U Core.ZFC ∧ W ⊆ U ∧ G ∈ U ∧
      ∀ y, Core.isOrdSet Vmem y → (y ∈ U ↔ y ∈ W)

def minimality : Prop :=
  ∀ (W : Set ZFSet.{u}) (P R o G : ZFSet.{u}), forcing W P R o → generic W P R G →
    ∀ U : Set ZFSet.{u}, SetTheory.transitiveModel Vmem U Core.ZF →
      W ⊆ U → G ∈ U → extension W P G ⊆ U

end PC2D1.FND06.Forcing.Expected
