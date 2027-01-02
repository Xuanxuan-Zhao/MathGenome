import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hilbert

namespace PC2D1.FND06.SetProof
open JointFoundations.FND02 PC2D1.FND04 HilbertSyntax FirstOrder
universe w

/-- The intermediate tree retains primitive bottom. Expansion into C03 syntax
replaces it by a closed contradiction and permits different bound names. -/
def Represents (p : Named) (a : Formula L) : Prop :=
  ∃ b : FOL.WithEq L, Hilbert.Basic b ∧ Hilbert.encode b = p ∧ Formula.expand b = a

def presents (s : L.Sentence) (a : Sentence L) : Prop :=
  Represents (JointFoundations.FND03.asNamed s) a.val

def premises (T : L.Theory) : Theory L :=
  {a | ∃ s ∈ T, presents s a}

/-- A proof uses only the specified theory. A uniform internal claim must
itself be the sentence s, including its quantifiers over internal codes. -/
def proves (T : L.Theory) (s : L.Sentence) : Prop :=
  ∃ a, presents s a ∧ Proves (premises T) a

namespace Expected
def repType := Named → Formula L → Prop
def presType := L.Sentence → Sentence L → Prop
def premType := L.Theory → Theory L
def proofType := L.Theory → L.Sentence → Prop

def total : Prop := (∀ p, ∃ a, Represents p a) ∧
  (∀ a : Formula L, Represents (Hilbert.encode a.toFOL) a)

def roundTrip : Prop := ∀ {p a}, Represents p a →
  JointFoundations.FND03.Hilbert.Derives ∅ (p.imp (Hilbert.encode a.toFOL)) ∧
  JointFoundations.FND03.Hilbert.Derives ∅ ((Hilbert.encode a.toFOL).imp p)

def uniqueUpToProof : Prop := ∀ {p a b}, Represents p a → Represents p b →
  Derives ∅ (a.imp b) ∧ Derives ∅ (b.imp a)

def finiteContext : Prop := ∀ a : Formula L, ∃ n, ∃ p : TupleForm n,
  Language.Formula.relabel Fin.val p = Hilbert.encode a.toFOL

def assignments : Prop := ∀ {α : Type} (i : α ↪ ℕ) (p : Form α) (a : Formula L),
  Represents (Language.Formula.relabel i p) a →
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (v : α → M),
    (∃ ρ : ℕ → M, ρ ∘ i = v) ∧
    ∀ ρ : ℕ → M, ρ ∘ i = v → (letI := Core.interpret E
      Core.satisfies E p v ↔ a.toFOL.Realize ρ)

def sentences : Prop := (∀ s, ∃ a, presents s a) ∧ (∀ a, ∃ s, presents s a)

def instances : Prop := ∀ (T : L.Theory) (s : L.Sentence), s ∈ T →
  ∃ a ∈ premises T, presents s a ∧ Proves (premises T) a

def models : Prop := ∀ (T : L.Theory) {M : Type w} [Nonempty M] (E : M → M → Prop),
  letI := Core.interpret E
  Hilbert.Models (premises T) M ↔ SetTheory.models E T

def consequence : Prop := ∀ (T : L.Theory) (s : L.Sentence),
  proves T s ↔ ∀ (M : Type w) [Nonempty M] (E : M → M → Prop),
    SetTheory.models E T → Core.satisfies E s default

def proofBridge : Prop := ∀ (T : L.Theory) (s : L.Sentence) (a : Sentence L), presents s a →
  (Proves (premises T) a ↔ proves T s) ∧ (proves T s ↔ JointFoundations.FND03.Hilbert.Proves T s)
end Expected
end PC2D1.FND06.SetProof
