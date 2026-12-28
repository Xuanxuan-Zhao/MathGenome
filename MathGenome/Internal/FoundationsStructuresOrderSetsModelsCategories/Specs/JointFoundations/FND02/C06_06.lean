import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CountableClosure

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax

namespace Specs.JointFoundations.FND02.CollapseCH
open Decisions Closure
variable {A : Type w} (E : A → A → Prop)

/-- a is omega, b is omega-one and l is the ground continuum ordinal. -/
def condition (a b l p : A) :=
  ∃ d, graphOn E p d ∧ setIncl E d b ∧ injectsInto E d a ∧
    ∀ x y, graphValue E p x y → E y l

def construction (a b s l P R o : A) :=
  (∀ x, E x s ↔ setIncl E x a) ∧ isCardOf E s l ∧
  (∀ p, E p P ↔ condition E a b l p) ∧
  (∀ q, E q P → ∀ p, E p P → (stronger E R q p ↔ setIncl E p q)) ∧
  Omega.voidSet E o ∧ isForcing E P R o ∧ countablyClosed E P R ∧
  (∀ x, E x b → ∃ D, dense E P R D ∧ ∀ p, E p D → ∃ y, graphValue E p x y) ∧
  (∀ y, E y l → ∃ D, dense E P R D ∧ ∀ p, E p D → ∃ x, graphValue E p x y)

def internal_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ a b, Omega.leastInductive E a →
      isSuccessorCardinal E a b → ∃ s l P R o, construction E a b s l P R o

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def conclusion (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ground C N M ∧ (satisfies (B M) choiceAx default →
    ∃ a b s l P R o : ↥M, Omega.leastInductive (B M) a ∧ isSuccessorCardinal (B M) a b ∧
      construction (B M) a b s l P R o ∧
      forces (B M) C P R Set.univ (default : Empty → ↥M) (parse CH) Fin.elim0 o ∧
      ∀ G, isGeneric Vmem M P.val R.val G →
        ∀ (W : ZFSet.{u}) [Nonempty ↥W],
          (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
          unchanged M W a b ∧ satisfies (B W) CH default ∧
          ∃ f : ↥W, (∀ z, z ∈ f.val ↔ ∃ p ∈ G, z ∈ p) ∧
            graphOn Vmem f.val b.val ∧ isRange Vmem f.val l.val)

def collapseCH_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    result (A := ZFSet.{u}) Vmem C N ∧ supported.{u} (conclusion C N) ∧
    ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)
end Specs.JointFoundations.FND02.CollapseCH
