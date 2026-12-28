import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Axioms

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core

variable {M : Type w} (E : M → M → Prop)

def twoSet (a b c : M) : Prop := ∀ t, E t c ↔ t = a ∨ t = b

def kuratowski (x y z : M) : Prop :=
  ∃ s, twoSet E x x s ∧ ∃ p, twoSet E x y p ∧ twoSet E s p z

def graphValue (f x y : M) : Prop := ∃ z, E z f ∧ kuratowski E x y z

def graphOn (f d : M) : Prop :=
  ((∀ x, E x d ↔ ∃ y, graphValue E f x y) ∧
    ∀ x, E x d → ∃! y, graphValue E f x y) ∧
  ∀ z, E z f → ∃ x, E x d ∧ ∃ y, kuratowski E x y z

end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def extensionalitySemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E extensionalityAx default ↔
  ∀ a b, (∀ t, E t a ↔ E t b) → a = b

def emptySetSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E emptySetAx default ↔
  ∃ a, ∀ t, ¬ E t a

def pairingSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E pairingAx default ↔
  ∀ a b, ∃ c, ∀ t, E t c ↔ t = a ∨ t = b

def unionSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E unionAx default ↔
  ∀ a, ∃ b, ∀ t, E t b ↔ ∃ u, E u a ∧ E t u

def powerSetSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E powerSetAx default ↔
  ∀ a, ∃ b, ∀ t, E t b ↔ ∀ u, E u t → E u a

def infinitySemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E infinityAx default ↔
  ∃ a, (∃ e, E e a ∧ ∀ t, ¬ E t e) ∧
    ∀ t, E t a → ∃ u, E u a ∧ ∀ s, E s u ↔ E s t ∨ s = t

def foundationSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E foundationAx default ↔
  ∀ a, (∃ x, E x a) → ∃ t, E t a ∧ ∀ x, E x t → ¬ E x a

def choiceSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  satisfies E choiceAx default ↔
  ∀ I A, (graphOn E A I ∧ ∀ i, E i I → ∀ y, graphValue E A i y → ∃ x, E x y) →
    ∃ f, graphOn E f I ∧ ∀ i, E i I → ∀ y, graphValue E A i y →
      ∃ x, E x y ∧ graphValue E f i x

def closeInputSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (p : Form (Option (Fin n))),
  satisfies E (closeInput p) default ↔ ∀ a (v : Fin n → M), satisfies E p (fun i => i.elim a v)

def separationSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (φ : Form (Option (Fin n))),
  satisfies E (separation φ) default ↔ ∀ a (v : Fin n → M), ∃ b, ∀ t,
    E t b ↔ E t a ∧ satisfies E φ (fun i => i.elim t v)

def replacementSemantics_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) {n : ℕ}
    (ψ : Form (Option (Option (Fin n)))),
  satisfies E (replacement ψ) default ↔ ∀ a (v : Fin n → M),
    (∀ t, E t a → ∃! u, satisfies E ψ (fun i => i.elim u (fun j => j.elim t v))) →
    ∃ b, ∀ u, E u b ↔ ∃ t, E t a ∧ satisfies E ψ (fun i => i.elim u (fun j => j.elim t v))

def schemeFreshness_type : Prop := ∀ n : ℕ,
  (∀ i : Option (Fin n), i.elim none (fun j => some (some (some j))) ≠ some none) ∧
  (∀ i : Option (Option (Fin n)),
    i.elim (some none) (fun k => k.elim none (fun j => some (some (some (some j))))) ≠
      some (some none)) ∧
  (∀ i : Option (Option (Fin n)),
    i.elim none (fun k => k.elim (some (some none)) (fun j => some (some (some (some j))))) ≠
      some none)

def memZF_type : Prop := ∀ σ : L.Sentence, σ ∈ ZF ↔
  σ = extensionalityAx ∨ σ = emptySetAx ∨ σ = pairingAx ∨ σ = unionAx ∨
  σ = powerSetAx ∨ σ = infinityAx ∨ σ = foundationAx ∨
  (∃ n, ∃ φ : Form (Option (Fin n)), σ = separation φ) ∨
  (∃ n, ∃ ψ : Form (Option (Option (Fin n))), σ = replacement ψ)

def memZFC_type : Prop := ∀ σ : L.Sentence, σ ∈ ZFC ↔ σ = choiceAx ∨ σ ∈ ZF

end Specs.JointFoundations.FND02
