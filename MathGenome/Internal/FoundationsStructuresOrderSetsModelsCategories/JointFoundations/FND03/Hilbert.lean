import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Hilbert

open FirstOrder FirstOrder.Language
universe u v

namespace JointFoundations.FND03
variable {L : Language.{u,v}}

/-- A derivation retains its rule labels, formulas and finite subderivations. -/
abbrev ProofCode (T : L.Theory) (p : NamedFormula L) := HilbertTree T p

def Derives (T : L.Theory) (p : NamedFormula L) : Prop :=
  Nonempty (ProofCode T p)

def Proves (T : L.Theory) (s : L.Sentence) : Prop :=
  Derives T (asNamed s)

def Consistent (T : L.Theory) : Prop := ¬ Proves T ⊥

def witnessAxiom (p : L.BoundedFormula Empty 1) (c : L.Constants) : L.Sentence :=
  p.not.all.not.imp (p.toFormula.subst (fun _ => c.term))

def Henkin (T : L.Theory) : Prop :=
  ∀ p : L.BoundedFormula Empty 1, ∃ c : L.Constants, witnessAxiom p c ∈ T

variable {T : L.Theory} {p q : NamedFormula L}

theorem consistent_iff_no_tree : Consistent T ↔ ¬ Nonempty (ProofCode T ⊥) :=
  Iff.rfl

theorem Proves.premise {s : L.Sentence} (h : s ∈ T) : Proves T s :=
  ⟨HilbertTree.premise s h⟩

theorem Derives.mp (h : Derives T (p.imp q)) (hp : Derives T p) : Derives T q := by
  obtain ⟨d⟩ := h
  obtain ⟨e⟩ := hp
  exact ⟨d.mp e⟩

theorem Derives.gen (h : Derives T p) (x : ℕ) : Derives T (forallName x p) := by
  obtain ⟨d⟩ := h
  exact ⟨HilbertTree.gen x d⟩

end JointFoundations.FND03
