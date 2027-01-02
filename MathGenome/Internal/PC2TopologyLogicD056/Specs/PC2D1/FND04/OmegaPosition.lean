import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionOrders

namespace PC2D1.FND04.OmegaPosition
open OmegaCalc InductionOrders

def progression (p : Presentation) : Progression := ⟨p.domain, p.precedes⟩

noncomputable def position (p : Presentation) (h : p.Ordered) (n : p.domain) : Ordinal.{0} :=
  @Ordinal.typein p.domain p.rel h n

namespace Expected
def positionSup : Prop :=
  ∀ (p : Presentation) (h : p.Ordered) (n : p.domain),
    position p h n = ⨆ m : {x : p.domain // p.rel x n}, position p h m.val + 1

def memberBound : Prop :=
  ∀ (p : Presentation) (h : p.Ordered) (γ : Ordinal.{0}) (Γ : Sequent),
    Deriv (some (progression p)) 0 γ Γ →
    (∀ A ∈ Γ, ∃ n : p.domain, A = atomX true n.val) →
    ∃ n : p.domain, atomX true n.val ∈ Γ ∧ position p h n ≤ γ
end Expected
end PC2D1.FND04.OmegaPosition
