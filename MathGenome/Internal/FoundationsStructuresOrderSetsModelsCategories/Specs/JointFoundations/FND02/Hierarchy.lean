import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ConstructibleDefs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetSatisfaction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TransitiveClosure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Codes
namespace JointFoundations.FND02.Core.Constructible

def param {α : Type} (b : Bool) (a : α) : Option α := if b then some a else none

variable {M : Type w} [Nonempty M] (E : M → M → Prop) (P : Programs)

def operation (b : Bool) (a m d : M) :=
  satisfies E (step P (param b 0) 1 2) ![a,m,d]

def level (u b : Bool) (a i m : M) :=
  satisfies E (stage P (param u 0) (param b 0) 1 2) ![a,i,m]

def height (E : M → M → Prop) (m h : M) :=
  ∀ x, E x h ↔ E x m ∧ isOrdSet E x

def OperationLaws (b : Bool) (a : M) :=
  ∀ m, (∃! d, operation E P b a m d) ∧
    ∀ d, operation E P b a m d →
      (∀ x, E x d → setIncl E x m) ∧ E m d ∧
      (transSet E m → setIncl E m d ∧ transSet E d ∧
        ∃ h k, height E m h ∧ isOrdSet E h ∧ E h d ∧ height E d k ∧ Omega.nextSet E h k)

def HierarchyLaws (u b : Bool) (a : M) :=
  let F := level E P u b a
  (∀ i, isOrdSet E i → ∃! m, F i m) ∧
  (∀ i m, F i m → isOrdSet E i ∧ transSet E m ∧
    (Omega.voidSet E i → if u then (∃ s, (∀ x, E x s ↔ x = a) ∧ closureGraph E s m) ∧ E a m
      else Omega.voidSet E m) ∧
    (∀ j n, E j i → F j n → setIncl E n m ∧ E n m ∧
      (Omega.nextSet E j i → operation E P b a n m)) ∧
    (OrdinalRec.limitAt E i → ∀ x, E x m ↔ ∃ j, E j i ∧ ∃ n, F j n ∧ E x n) ∧
    (u = false → height E m i)) ∧
  (∀ x, isOrdSet E x → ∃ i m, F i m ∧ E x m) ∧
  ∀ x y, (∃ i m, F i m ∧ E y m) → E x y → ∃ i m, F i m ∧ E x m

end JointFoundations.FND02.Core.Constructible

namespace Specs.JointFoundations.FND02

def constructibleHierarchy_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, Omega.leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ a, OperationLaws E P false a ∧ OperationLaws E P true a ∧
    HierarchyLaws E P false false a ∧ HierarchyLaws E P true false a ∧
    HierarchyLaws E P false true a

end Specs.JointFoundations.FND02
