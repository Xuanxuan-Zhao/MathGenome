import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CollapseOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.ChainCondition
open CollapseOrder

def rel (W : Set ZFSet.{u}) (x y : W) : Prop := x.val ∈ y.val

def small (W : Set ZFSet.{u}) (κ A : ZFSet.{u}) : Prop :=
  ∃ h : A ∈ W, ∃ l : W, Core.isCardOf (rel W) ⟨A,h⟩ l ∧ l.val ∈ κ

namespace Expected
def chain : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ I A : ZFSet.{u}), context W κ →
    I ⊆ indices κ → A ∈ W →
    Core.Forcing.antichain ForceData.Vmem (product I) (order (product I)) A →
    small W κ A

def bounded : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ I δ : ZFSet.{u}), context W κ →
    I ⊆ indices κ → δ ∈ κ → I ⊆ δ →
    (∃ B, product I ⊆ B ∧ small W κ B) ∧
    (product I ∈ W → small W κ (product I))
end Expected
end PC2D1.FND06.ChainCondition
