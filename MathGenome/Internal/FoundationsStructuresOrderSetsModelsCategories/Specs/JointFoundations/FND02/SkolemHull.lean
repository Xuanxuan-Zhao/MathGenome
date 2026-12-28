import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02

universe w
namespace JointFoundations.FND02.Core.Hull
open Omega Codes Truth
variable {M : Type w} {E : M → M → Prop} {o : M} (D : Machine E o)

/-- Agreement also for open matrices with an internal stack of bound parameters. -/
def MatrixAgreement (r u a : M) :=
  ∀ n c : Num E o, D.accepts false n c →
    ∀ s h, finiteSeq E a o s → finiteSeq E a n.val h →
      (Holds E r c.val s h ↔ Holds E u c.val s h)

/-- Existentials are negated universals in the primitive syntax. -/
def Witnesses (a u : M) :=
  ∀ n x y : Num E o,
    let c := D.ops.mkNode (D.ops.num 4) x y
    D.accepts false n c →
    ∀ s h, finiteSeq E a o s → finiteSeq E a n.val h →
    ¬ Holds E u c.val s h →
    ∃ v, E v a ∧ ∃ g, appended E h n.val v g ∧ ¬ Holds E u x.val s g

def Elementary [Nonempty M] (P : Programs) (a m e : M) :=
  ∃ f, Sub E false a f a m e m ∧ TupleAgreement D P false a f a m e m ∧
    ∀ r u, Graph D false a f a r → Graph D false m e m u → MatrixAgreement D r u a

end JointFoundations.FND02.Core.Hull

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Hull
namespace Specs.JointFoundations.FND02

/-- Ordinary elementary inclusion suffices even for internal open matrices. -/
def matrixOfTuple_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ a f m e, Sub E false a f a m e m → TupleAgreement D P false a f a m e m →
  ∀ r u, Graph D false a f a r → Graph D false m e m u → MatrixAgreement D r u a

def witnessCriterion_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m e, StructureOK E false m e m → ∀ u, Graph D false m e m u →
  ∀ a, ¬ voidSet E a → incl E a m → (Elementary D P a m e ↔ Witnesses D a u)

def elementaryUnion_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m e, StructureOK E false m e m → ∀ F, ¬ voidSet E F →
  (∀ a, E a F → Elementary D P a m e) →
  (∀ a b, E a F → E b F → ∃ c, E c F ∧ incl E a c ∧ incl E b c) →
  ∀ l, (∀ x, E x l ↔ ∃ a, E a F ∧ E x a) → Elementary D P l m e

def skolemHull_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E → satisfies E choiceAx default →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m e, StructureOK E false m e m → ∀ k, isInitial E k → incl E o k →
  ∀ p, incl E p m → injectsInto E p k →
  ∃ a, incl E p a ∧ injectsInto E a k ∧ Elementary D P a m e

end Specs.JointFoundations.FND02
