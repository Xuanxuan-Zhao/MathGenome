import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.ForceData


def Vmem (x y : ZFSet.{u}) : Prop := x ∈ y

def setGround (M : ZFSet.{u}) : Prop :=
  SetTheory.transitiveModel Vmem M.toSet Core.ZFC

def ground (W : Set ZFSet.{u}) : Prop :=
  (∃ M : ZFSet.{u}, W = M.toSet ∧ setGround M) ∨
  ∃ c : ClassCode ZFSet.{u}, W = Core.classSet Vmem c ∧ Core.definableInnerModel Vmem Core.ZFC c

def forcing (W : Set ZFSet.{u}) (P R o : ZFSet.{u}) : Prop :=
  ground W ∧ P ∈ W ∧ R ∈ W ∧ Core.Forcing.isForcing Vmem P R o

def stronger := Core.Forcing.stronger Vmem.{u}
def compatible := Core.Forcing.compatible Vmem.{u}
def dense := Core.Forcing.dense Vmem.{u}
def filter := Core.Forcing.isFilter Vmem.{u}

def generic (W : Set ZFSet.{u}) (P R G : ZFSet.{u}) : Prop :=
  filter P R G ∧ ∀ D ∈ W, dense P R D → ∃ p ∈ G, p ∈ D

def maximalAntichain (P R A : ZFSet.{u}) : Prop :=
  Core.Forcing.antichain Vmem P R A ∧ Core.Forcing.predense Vmem P R A

def cone (P R p : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun q => stronger R q p) P

def maximalBelow (P R A p : ZFSet.{u}) : Prop :=
  Core.Forcing.antichain Vmem P R A ∧ (∀ q ∈ A, stronger R q p) ∧
    Core.Forcing.predenseBelow Vmem P R A p

/-- Induced graph on Q. For the forcing below p use Q = cone P R p and top p. -/
def restrictOrder (R Q : ZFSet.{u}) : ZFSet.{u} := R ∩ ZFSet.prod Q Q

def restrictFilter (G Q : ZFSet.{u}) : ZFSet.{u} := G ∩ Q

/-- Fix the programs supplied by C06-01, including its recursive equations. -/
noncomputable def codes : Core.Names.Codes := forcingExtension.{u}.choose

def name := Core.Names.isName Vmem.{u}
noncomputable def checkName := Core.Names.check Vmem.{u} codes.{u}
noncomputable def genericName := Core.Names.generic Vmem.{u} codes.{u}
noncomputable def valuation := Core.Names.val Vmem.{u} codes.{u}

def extension (W : Set ZFSet.{u}) (P G : ZFSet.{u}) : Set ZFSet.{u} :=
  {y | ∃ x ∈ W, name P x ∧ valuation G x y}

/-- Restrict a P-name to the cone by replacing each condition by all
common strengthenings with p and recursively restricting the first coordinates.
The graph need only cover a subname-closed set containing x. -/
def restrictName (P R p x y : ZFSet.{u}) : Prop :=
  name P x ∧ p ∈ P ∧ ∃ d f : ZFSet.{u}, x ∈ d ∧ Core.graphOn Vmem f d ∧
    Core.graphValue Vmem f x y ∧ ∀ t ∈ d,
      (∀ s, Core.Names.subname Vmem s t → s ∈ d) ∧
      ∀ b, Core.graphValue Vmem f t b → ∀ z, z ∈ b ↔
        ∃ s q, Core.graphValue Vmem t s q ∧ ∃ a, Core.graphValue Vmem f s a ∧
          ∃ r ∈ cone P R p, stronger R r q ∧ Core.kuratowski Vmem a r z

namespace Expected
def classPred := Set ZFSet.{u} → Prop
def groundPoset := Set ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
def binary := ZFSet.{u} → ZFSet.{u} → Prop
def unary := ZFSet.{u} → Prop
def ternary := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
def quaternary := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
def five := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
def subsetOp := ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
def coneOp := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
def extensionOp := Set ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Set ZFSet.{u}
def programs := Core.Names.Codes
def recursion : Prop := Core.Names.laws Vmem.{u} codes.{u}
def through : Prop :=
  ∀ (M : ZFSet.{u}) [Countable ↥M] (P R o p : ZFSet.{u}), setGround M →
    P ∈ M → R ∈ M → Core.Forcing.isForcing Vmem P R o → p ∈ P →
    ∃ G, generic M.toSet P R G ∧ p ∈ G
end Expected
end PC2D1.FND06.ForceData
