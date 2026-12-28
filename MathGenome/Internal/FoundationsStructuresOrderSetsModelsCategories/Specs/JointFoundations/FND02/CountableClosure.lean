import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
namespace Specs.JointFoundations.FND02.Closure
open Decisions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

variable {A : Type w} (E : A → A → Prop)
def intoSet (f a b : A) :=
  graphOn E f a ∧ ∀ x y, graphValue E f x y → E y b

def density [Nonempty A] (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ P R o p f a b ca cb : A, isForcing E P R o → countablyClosed E P R →
    E p P → isName E P f → Omega.leastInductive E a →
    check E N o a ca → check E N o b cb → forced E C mapping P R f ca cb p →
    Atomic.denseAt E P R (fun r => ∃ s cs, intoSet E s a b ∧ check E N o s cs ∧
      Atomic.test E C.equal P R f cs r) p

def unchanged (M W : ZFSet.{u}) (a l : ↥M) :=
  ∃ (d k : ↥W), d.val = a.val ∧ k.val = l.val ∧
    Omega.leastInductive (B W) d ∧ isSuccessorCardinal (B W) d k ∧
    (∀ f : ↥W, graphOn (B W) f d →
      (∀ i y, graphValue (B W) f i y → isOrdSet (B W) y) →
      (∃ b : ↥M, isOrdSet Vmem b.val ∧ intoSet Vmem f.val a.val b.val) ∧ f.val ∈ M) ∧
    (∀ x : ↥W, setIncl (B W) x d → x.val ∈ M) ∧
    (∀ f : ↥W, graphOn (B W) f d →
      (∀ i y, graphValue (B W) f i y → setIncl (B W) y d) → f.val ∈ M)

def ground (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  result (B M) C N ∧ absolute Vmem N M ∧ extensionFacts N M ∧
  (satisfies (B M) choiceAx default →
    density (B M) C N ∧
    ∃ a l, Omega.leastInductive (B M) a ∧ isSuccessorCardinal (B M) a l ∧
    ∀ (P R o : ↥M) (G : ZFSet.{u}), isForcing (B M) P R o →
      countablyClosed (B M) P R → isGeneric Vmem M P.val R.val G →
      ∀ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) →
        unchanged M W a l)

def countableClosure_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes),
    result (A := ZFSet.{u}) Vmem C N ∧ supported.{u} (ground C N) ∧
    ∀ {α : Type} (φ : Form α), ∃ f : Form (Params α),
      supported.{u} (fun M _ => extensionFacts N M ∧ forcingConclusion C N φ f M)

end Specs.JointFoundations.FND02.Closure
