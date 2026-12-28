import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Membership

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02

/-- Implication and falsity generate all Boolean operations. In L every
term is a variable. Option introduces a fresh variable for the body only. -/
inductive DeltaZero : {α : Type} → Form α → Prop
  | bot {α : Type} : DeltaZero (⊥ : Form α)
  | eq {α : Type} (x y : α) : DeltaZero (Core.eq x y)
  | mem {α : Type} (x y : α) : DeltaZero (Core.mem x y)
  | imp {α : Type} {p q : Form α} : DeltaZero p → DeltaZero q → DeltaZero (p.imp q)
  | ball {α : Type} (y : α) {p : Form (Option α)} :
      DeltaZero p → DeltaZero (Core.ball y p)
  | bex {α : Type} (y : α) {p : Form (Option α)} :
      DeltaZero p → DeltaZero (Core.bex y p)

namespace Core

def truth {M : Type w} (E : M → M → Prop) {α : Type} (p : Form α) (s : α → M) : Prop :=
  letI := interpret E
  Formula.Realize p s

def inside {M : Type w} (E : M → M → Prop) (S : Set M) {α : Type}
    (p : Form α) (s : α → S) : Prop :=
  truth (fun a b : S => E a.val b.val) p s

def translate {α β : Type} (D : Form (Option β)) (f : α → β) (p : Form α) : Form β :=
  relativize D (p.subst (fun i => .var (f i)))

end Core
end JointFoundations.FND02

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02

def interpretation_type : Prop := ∀ {M : Type w} (E : M → M → Prop) (S : Set M)
    {α β : Type} (D : Form (Option β)) (f : α → β) (p : Form α)
    (s : α → S) (v : β → M), (∀ i, v (f i) = (s i).val) →
    (∀ a, Core.truth E D (fun i => i.elim a v) ↔ a ∈ S) →
    (Core.inside E S p s ↔ Core.truth E (Core.translate D f p) v)

def classInterpretation_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (c : ClassCode M) {α : Type} (p : Form α) (s : α → Core.classSet E c),
    Core.inside E (Core.classSet E c) p s ↔
      Core.truth E (Core.translate (Formula.relabel (Option.map Sum.inr) c.predicate)
        Sum.inl p) (Sum.elim (Subtype.val ∘ s) c.params)

def setInterpretation_type : Prop := ∀ {M : Type w} (E : M → M → Prop) (a : M)
    {α : Type} (p : Form α) (s : α → {x : M | E x a}),
    Core.inside E {x | E x a} p s ↔
      Core.truth E (Core.translate (Core.mem none (some none)) some p) (fun i => i.elim a (Subtype.val ∘ s))

def restrictedQuantifiers_type : Prop := ∀ {M : Type w} (E : M → M → Prop) (S : Set M)
    {α : Type} (p : Form (Option α)) (s : α → S),
    (Core.inside E S (Core.univ p) s ↔ ∀ a : M, ∀ h : a ∈ S,
      Core.inside E S p (fun i => i.elim ⟨a,h⟩ s)) ∧
    (Core.inside E S (Core.exist p) s ↔ ∃ a : M, ∃ h : a ∈ S,
      Core.inside E S p (fun i => i.elim ⟨a,h⟩ s))

def deltaZeroAbsolute_type : Prop := ∀ {M : Type w} (E : M → M → Prop) (S : Set M),
    (∀ x y, E x y → y ∈ S → x ∈ S) → ∀ {α : Type} (p : Form α), DeltaZero p →
    ∀ s : α → S, Core.inside E S p s ↔ Core.truth E p (Subtype.val ∘ s)

end Specs.JointFoundations.FND02
