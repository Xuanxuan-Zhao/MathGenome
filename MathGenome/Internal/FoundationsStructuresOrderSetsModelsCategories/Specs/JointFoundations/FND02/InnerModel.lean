import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefs

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core
open Omega Truth
variable {M : Type w} (E : M → M → Prop)

def transitiveClass (W : Set M) : Prop :=
  ∀ x y, E x y → y ∈ W → x ∈ W

def ordinalAt (a : M) : Prop := truth E (ordinal ()) (fun _ => a)

/-- W is an external predicate. The index σ is standard syntax in Lean,
never a variable ranging over codes in the membership structure. -/
def innerModel (T : L.Theory) (W : Set M) : Prop :=
  transitiveClass E W ∧ (∀ a, ordinalAt E a → a ∈ W) ∧
  ∀ σ ∈ T, inside E W σ default

def membershipGraph (m e : M) : Prop :=
  StructureOK E false m e m ∧ ∀ x y, E x m → E y m → (graphValue E e x y ↔ E x y)

variable [Nonempty M]

def definableInnerModel (T : L.Theory) (c : ClassCode M) : Prop :=
  transitiveClass E (classSet E c) ∧ (∀ a, ordinalAt E a → a ∈ classSet E c) ∧
  ∀ σ ∈ T, truth E (translate (Formula.relabel (Option.map Sum.inr) c.predicate)
    Sum.inl σ) (Sum.elim Empty.elim c.params)

/-- A single formula for the graph, with slots for index, stage and fixed parameters. -/
def stageAt {k : ℕ} (g : BinaryForm (Fin k)) (v : Fin k → M) (a s : M) : Prop :=
  satisfies E g (fun i => i.elim a (fun j => j.elim s v))

def continuousExhaustion (W : Set M) {k : ℕ} (g : BinaryForm (Fin k))
    (v : Fin k → M) : Prop :=
  let G := stageAt E g v
  (∀ a, ordinalAt E a → ∃! s, G a s) ∧
  (∀ a s, ordinalAt E a → G a s → transSet E s) ∧
  (∀ a b s t, ordinalAt E a → ordinalAt E b → E a b → G a s → G b t → incl E s t) ∧
  (∀ b t, truth E (nonzeroLimit ()) (fun _ => b) → G b t →
    ∀ x, E x t ↔ ∃ a s, E a b ∧ G a s ∧ E x s) ∧
  (∀ x, x ∈ W ↔ ∃ a s, ordinalAt E a ∧ G a s ∧ E x s)

/-- Use the internal set satisfaction formula, including all internal codes.
P is the syntax program parameter of the upstream satisfaction construction. -/
def elementaryMembership (P : Programs) (m l : M) : Prop :=
  ∃ e f, membershipGraph E m e ∧ membershipGraph E l f ∧
    satisfies E (inclusion P false 0 1 2 3 4 5) ![m,e,m,l,f,l]

end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

def transitiveClass_type := ∀ {M : Type w}, (M → M → Prop) → Set M → Prop
def ordinalAt_type := ∀ {M : Type w}, (M → M → Prop) → M → Prop
def innerModel_type := ∀ {M : Type w}, (M → M → Prop) → L.Theory → Set M → Prop
def definableInnerModel_type := ∀ {M : Type w}, (M → M → Prop) →
  ∀ [Nonempty M], L.Theory → ClassCode M → Prop
def stageAt_type := ∀ {M : Type w}, (M → M → Prop) →
  ∀ [Nonempty M],
  ∀ {k : ℕ}, BinaryForm (Fin k) → (Fin k → M) → M → M → Prop
def continuousExhaustion_type := ∀ {M : Type w}, (M → M → Prop) →
  ∀ [Nonempty M],
  Set M → ∀ {k : ℕ}, BinaryForm (Fin k) → (Fin k → M) → Prop
def membershipGraph_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def elementaryMembership_type := ∀ {M : Type w}, (M → M → Prop) →
  ∀ [Nonempty M], Programs → M → M → Prop

def definableInnerModel_iff_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (T : L.Theory) (c : ClassCode M),
    definableInnerModel E T c ↔ innerModel E T (classSet E c)

/-- Actual well-founded ordinals permit external induction even with an
arbitrary class parameter. No external well-foundedness enters innerModel. -/
def innerOrdinalInduction_type : Prop :=
  ∀ {M : Type w} (E : M → M → Prop) (T : L.Theory) (W : Set M), innerModel E T W →
    WellFounded (fun a b : {x // ordinalAt E x} => E a.val b.val) →
    ∀ Q : M → Prop, (∀ a, ordinalAt E a → a ∈ W →
      (∀ b, ordinalAt E b → E b a → Q b) → Q a) → ∀ a, ordinalAt E a → Q a

def elementaryMembership_iff_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ m l, elementaryMembership E P m l ↔ incl E m l ∧
    ∃ e f, membershipGraph E m e ∧ membershipGraph E l f ∧
      TupleAgreement D P false m e m l f l

end Specs.JointFoundations.FND02
