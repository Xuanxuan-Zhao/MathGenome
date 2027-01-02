import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import Mathlib.ModelTheory.Complexity

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.Presentation
open EffectiveSyntax
noncomputable section
universe u v w
variable {L : Language.{u,v}}

/-- The domain consists of the accepted codes themselves. The supplied
membership answers need not be computable for an arbitrary presentation. -/
structure Model (L : Language.{u,v}) where
  test : ℕ → Bool
  inhabited : ∃ n, test n = true
  interp : L.Structure {n // test n = true}

abbrev Model.domain (B : Model L) := {n // B.test n = true}

/-- Free slots are individual names. Each slot is interpreted by its own
element, with the external number given by the embedding. Bound variables
are coded separately by fc. -/
def diagram {D : Type} (S : Signature L) (names : D ↪ ℕ)
    (B : L.Structure D) (atomicOnly : Bool) : Set ℕ :=
  letI : L.Structure D := B
  {c | ∃ p : L.Formula D, fc S names p = c ∧
    (atomicOnly = true → BoundedFormula.IsAtomic p) ∧ Formula.Realize p id}

def atomic (S : Signature L) (B : Model L) : Set ℕ :=
  diagram S ⟨Subtype.val, Subtype.val_injective⟩ B.interp true

def elementary (S : Signature L) (B : Model L) : Set ℕ :=
  diagram S ⟨Subtype.val, Subtype.val_injective⟩ B.interp false

def answer (S : Signature L) (B : Model L) : ℕ → Bool := Oracle.bit (atomic S B)

def isComputable (S : Signature L) (B : Model L) : Prop :=
  Computable B.test ∧ Computable (answer S B)

/-- On all naturals the membership test is constantly true. -/
def fullAtomic (S : Signature L) (B : L.Structure ℕ) : Set ℕ :=
  diagram S (Function.Embedding.refl ℕ) B true

def fullElementary (S : Signature L) (B : L.Structure ℕ) : Set ℕ :=
  diagram S (Function.Embedding.refl ℕ) B false

def fullComputable (S : Signature L) (B : L.Structure ℕ) : Prop :=
  Computable (Oracle.bit (fullAtomic S B))

abbrev Iso (B A : L.Structure ℕ) := @Language.Equiv L ℕ ℕ B A

def copy (B A : L.Structure ℕ) : Prop := Nonempty (Iso B A)

def computablyCategorical (S : Signature L) (A : L.Structure ℕ) : Prop :=
  fullComputable S A ∧ ∀ B, copy B A → fullComputable S B →
    ∃ f : Iso B A, Computable (fun n => (@Language.Equiv.toEquiv L ℕ ℕ B A f) n)

def relativelyCategorical (S : Signature L) (A : L.Structure ℕ) : Prop :=
  fullComputable S A ∧ ∀ B, copy B A →
    ∃ f : Iso B A, Oracle.functionReducible (fun n => (@Language.Equiv.toEquiv L ℕ ℕ B A f) n) (fullAtomic S B)

def uniformlyCategorical (S : Signature L) (A : L.Structure ℕ) : Prop :=
  fullComputable S A ∧ ∃ e, ∀ B, copy B A →
    ∃ f : Iso B A, Oracle.computes e (fullAtomic S B) (fun n => (@Language.Equiv.toEquiv L ℕ ℕ B A f) n)

variable {M : Type w}

@[instance_reducible] def pullback (A : L.Structure M) (g : ℕ ≃ M) : L.Structure ℕ :=
  letI : L.Structure M := A
  _root_.Equiv.inducedStructure g.symm

def cylinder {k : ℕ} (p : Fin k ↪ M) : Set (ℕ ≃ M) :=
  {g | ∀ i : Fin k, g i.val = p i}

def degree (X : Set ℕ) : Set (Set ℕ) := {Y | Oracle.turingEquiv Y X}

def spectrum (S : Signature L) (A : L.Structure M) : Set (Set (Set ℕ)) :=
  Set.range fun g : ℕ ≃ M => degree (fullAtomic S (pullback A g))

namespace Types
def ModelType := Language.{u,v} → Type (max u v)
def ModelValue : Language.{u,v} → Type (max u v) := Model
def domainType := ∀ {L : Language.{u,v}}, Model L → Type
def diagramType := ∀ {L : Language.{u,v}}, ∀ {D : Type}, Signature L → (D ↪ ℕ) → L.Structure D → Bool → Set ℕ
def atomicType := ∀ {L : Language.{u,v}}, Signature L → Model L → Set ℕ
def elementaryType := ∀ {L : Language.{u,v}}, Signature L → Model L → Set ℕ
def answerType := ∀ {L : Language.{u,v}}, Signature L → Model L → ℕ → Bool
def isComputableType := ∀ {L : Language.{u,v}}, Signature L → Model L → Prop
def fullAtomicType := ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Set ℕ
def fullElementaryType := ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Set ℕ
def fullComputableType := ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop
def computablyCategoricalType := ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop
def relativelyCategoricalType := ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop
def uniformlyCategoricalType := ∀ {L : Language.{u,v}}, Signature L → L.Structure ℕ → Prop
def IsoType := ∀ {L : Language.{u,v}}, L.Structure ℕ → L.Structure ℕ → Type
def copyType := ∀ {L : Language.{u,v}}, L.Structure ℕ → L.Structure ℕ → Prop
def pullbackType := ∀ {L : Language.{u,v}}, ∀ {M : Type w}, L.Structure M → (ℕ ≃ M) → L.Structure ℕ
def cylinderType := ∀ {M : Type w} {k : ℕ}, (Fin k ↪ M) → Set (ℕ ≃ M)
def degreeType := Set ℕ → Set (Set ℕ)
def spectrumType := ∀ {L : Language.{u,v}}, ∀ {M : Type w}, Signature L → L.Structure M → Set (Set (Set ℕ))
end Types
end
end PC2D1.FND05.Presentation
