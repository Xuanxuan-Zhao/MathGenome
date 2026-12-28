import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Membership

universe w
namespace JointFoundations.FND02.Core

def transitiveSet {α : Type} (b : α) : Form α :=
  ball b (subset none (some b))

/-- The graph of transitive closure in the pure membership language. -/
def TC {α : Type} (a b : α) : Form α :=
  transitiveSet b ⊓ subset a b ⊓
    univ ((transitiveSet none ⊓ subset (some a) none).imp (subset (some b) none))

variable {M : Type w} [Nonempty M] (E : M → M → Prop)

def closureGraph (a b : M) : Prop :=
  satisfies E (TC false true) (fun i => if i then b else a)

/-- Semantic notation only, with unique existence supplied at the point of use. -/
noncomputable def tc (a : M) (h : ∃! b, closureGraph E a b) : M :=
  h.exists.choose

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02

def transitiveSet_type := ∀ {α : Type}, α → Form α
def TC_type := ∀ {α : Type}, α → α → Form α
def closureGraph_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → M → Prop
def tc_type := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (a : M),
  (∃! b, Core.closureGraph E a b) → M

def TCClause_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (a b : α),
    let sub := fun x y : M => ∀ z, E z x → E z y
    let tr := fun x : M => ∀ y, E y x → sub y x
    Core.satisfies E (Core.TC a b) s ↔
      (tr (s b) ∧ sub (s a) (s b)) ∧ ∀ c, (tr c ∧ sub (s a) c) → sub (s b) c

def tc_spec_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (a : M) (h : ∃! b, Core.closureGraph E a b),
    Core.closureGraph E a (Core.tc E a h)

end Specs.JointFoundations.FND02
