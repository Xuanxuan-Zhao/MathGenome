import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Binding

namespace PC2D1.FND04.Binding
universe u v
variable {S : Type u} {L : Type v}

def Raw.Binds (x : Var S) : Raw S L → Prop
  | .var _ => False
  | .node _ _ a _ c => (∃ j, a j = x) ∨ ∃ i, (c i).Binds x

/-- Distinct across all slots, including inactive slots and separate subtrees. -/
def Raw.Distinct : Raw S L → Prop
  | .var _ => True
  | .node _ _ a _ c =>
    (∀ i j, a i = a j → i = j) ∧ (∀ i, (c i).Distinct) ∧
    (∀ i j, ¬ (c i).Binds (a j)) ∧
    (∀ i j x, (c i).Binds x → (c j).Binds x → i = j)

variable [DecidableEq S]

/-- Simultaneous change of binder names in two aligned stacks.
A changed leaf must refer to the same slot on each side without shadowing. -/
inductive Rename : List (Var S) → List (Var S) → Raw S L → Raw S L → Prop where
  | free {Γ Δ x} : x ∉ Γ → x ∉ Δ → Rename Γ Δ (.var x) (.var x)
  | linked {Γ Δ} {x y : Var S} {k} : x.1 = y.1 → lookup x Γ = some k → lookup y Δ = some k →
      Rename Γ Δ (.var x) (.var y)
  | node {Γ Δ s l} {b n : Nat} {a d : Fin b → Var S} {m : Fin n → Fin b → Bool}
      {c e : Fin n → Raw S L} :
      (fun i => (a i).1) = (fun i => (d i).1) →
      (∀ i, Rename (visible a (m i) ++ Γ) (visible d (m i) ++ Δ) (c i) (e i)) →
      Rename Γ Δ (.node s l a m c) (.node s l d m e)

def Assignment.avoid (σ : Assignment S L) : List (Var S) :=
  σ.keys ++ σ.keys.flatMap fun x => (σ.value x).pointers.freeLeaves

def Raw.replaceNames (σ : Assignment S L) : Raw S L → Raw S L
  | .var x => σ.value x
  | .node s l a m c => .node s l a m (fun i => (c i).replaceNames σ)

def Raw.namedSubst (t : Raw S L) (σ : Assignment S L) :=
  (t.freshen σ.avoid).replaceNames σ

namespace AlphaExpected
def wellScoped : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (t : Raw S L),
  t.pointers.Scoped []
def reconstruct : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (p : Ptr S L)
  (A : List (Var S)), p.Scoped [] → (p.realize A).pointers = p
def fresh : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (t : Raw S L)
  (A : List (Var S)), (t.freshen A).Alpha t ∧ (t.freshen A).Distinct ∧
  ∀ x, (t.freshen A).Binds x → x ∉ A ++ t.pointers.freeLeaves
def renameIff : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (t r : Raw S L),
  t.Alpha r ↔ Rename [] [] t r
def common : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (t r : Raw S L)
  (A : List (Var S)), t.Alpha r ↔ ∃ w, Rename [] [] t w ∧ Rename [] [] r w ∧
    w.Distinct ∧ ∀ x, w.Binds x → x ∉ A ++ t.pointers.freeLeaves
def decision : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] [DecidableEq L],
  ∃ test : Raw S L → Raw S L → Bool, ∀ t r, test t r = true ↔ t.Alpha r
def named : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (t : Raw S L)
  (σ : Assignment S L), (t.namedSubst σ).pointers = t.pointers.subst σ
def subst : Prop := ∀ {S : Type u} {L : Type v} [DecidableEq S] (t : Raw S L)
  (σ : Assignment S L), (t.subst σ).pointers = t.pointers.subst σ
end AlphaExpected
end PC2D1.FND04.Binding
