import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal

namespace PC2D1.FND04.Modal

namespace Formula

/-- Simultaneous substitution, without further substitution in the images. -/
def subst (σ : Atom → Formula) : Formula → Formula
  | atom p => σ p
  | bot => bot
  | top => top
  | neg A => neg (A.subst σ)
  | conj A B => conj (A.subst σ) (B.subst σ)
  | disj A B => disj (A.subst σ) (B.subst σ)
  | imp A B => imp (A.subst σ) (B.subst σ)
  | iff A B => iff (A.subst σ) (B.subst σ)
  | box A => box (A.subst σ)

/-- Boolean truth table on depth-zero templates. The box branch is unused there. -/
def boolEval (v : Atom → Prop) : Formula → Prop
  | atom p => v p
  | bot => False
  | top => True
  | neg A => ¬ A.boolEval v
  | conj A B => A.boolEval v ∧ B.boolEval v
  | disj A B => A.boolEval v ∨ B.boolEval v
  | imp A B => A.boolEval v → B.boolEval v
  | iff A B => A.boolEval v ↔ B.boolEval v
  | box _ => False

def Tautology (A : Formula) : Prop := A.depth = 0 ∧ ∀ v, A.boolEval v

end Formula

/-- All uniform instances of any collection of axiom templates. -/
def instancesOf (S : Set Formula) : Set Formula :=
  {A | ∃ B ∈ S, ∃ σ, B.subst σ = A}

/-- The parameter E contains the added axioms, already expanded into instances.
The inductive rules generate finite, hypothesis-free proofs. -/
inductive TheoremProof (E : Set Formula) : Formula → Prop where
  | boolean (A : Formula) (h : A.Tautology) (σ : Atom → Formula) :
      TheoremProof E (A.subst σ)
  | distribution (A B : Formula) :
      TheoremProof E (.imp (.box (.imp A B)) (.imp (.box A) (.box B)))
  | extra {A : Formula} (h : A ∈ E) : TheoremProof E A
  | mp {A B : Formula} : TheoremProof E (.imp A B) → TheoremProof E A → TheoremProof E B
  | nec {A : Formula} : TheoremProof E A → TheoremProof E (.box A)

/-- Local trees allow arbitrary sets of premises, but use only finitely many.
Only closed theorem proofs can supply necessitations. -/
inductive LocalProof (E Γ : Set Formula) : Formula → Prop where
  | hyp {A : Formula} (h : A ∈ Γ) : LocalProof E Γ A
  | thm {A : Formula} : TheoremProof E A → LocalProof E Γ A
  | mp {A B : Formula} : LocalProof E Γ (.imp A B) → LocalProof E Γ A → LocalProof E Γ B

inductive Scheme where
  | D | T | B | four | five
  deriving DecidableEq

def Scheme.apply : Scheme → Formula → Formula
  | .D, A => .imp (.box A) A.dia
  | .T, A => .imp (.box A) A
  | .B, A => .imp A (.box A.dia)
  | .four, A => .imp (.box A) (.box (.box A))
  | .five, A => .imp A.dia (.box A.dia)

def schemeInstances (S : Set Scheme) : Set Formula :=
  {B | ∃ s ∈ S, ∃ A, s.apply A = B}

def lob (A : Formula) : Formula := .imp (.box (.imp (.box A) A)) (.box A)

/-- Systems are specified by their extra axioms over the common rules. -/
def K : Set Formula := ∅
def S4 : Set Formula := schemeInstances {.T, .four}
def S5 : Set Formula := schemeInstances {.T, .four, .five}
def GL : Set Formula := {B | ∃ A, lob A = B}

end PC2D1.FND04.Modal

namespace PC2D1.FND04.Modal.Expected

def substitutionType := (Atom → Formula) → Formula → Formula
def substitutionValue : (Atom → Formula) → Formula → Formula := Formula.subst

def booleanEvaluationType := (Atom → Prop) → Formula → Prop
def booleanEvaluationValue : (Atom → Prop) → Formula → Prop := Formula.boolEval

def booleanTautologyType := Formula → Prop
def booleanTautologyValue : Formula → Prop := Formula.Tautology

def axiomInstancesType := Set Formula → Set Formula
def axiomInstancesValue : Set Formula → Set Formula := instancesOf

def theoremProofType := Set Formula → Formula → Prop
def theoremProofValue : Set Formula → Formula → Prop := TheoremProof

def localProofType := Set Formula → Set Formula → Formula → Prop
def localProofValue : Set Formula → Set Formula → Formula → Prop := LocalProof

def namedSchemeType := Type
def namedSchemeValue : Type := Scheme

def schemeFormulaType := Scheme → Formula → Formula
def schemeFormulaValue : Scheme → Formula → Formula := Scheme.apply

def selectedAxiomsType := Set Scheme → Set Formula
def selectedAxiomsValue : Set Scheme → Set Formula := schemeInstances

def lobAxiomType := Formula → Formula
def lobAxiomValue : Formula → Formula := lob

def KAxiomsType := Set Formula
def KAxiomsValue : Set Formula := K

def S4AxiomsType := Set Formula
def S4AxiomsValue : Set Formula := S4

def S5AxiomsType := Set Formula
def S5AxiomsValue : Set Formula := S5

def GLAxiomsType := Set Formula
def GLAxiomsValue : Set Formula := GL

end PC2D1.FND04.Modal.Expected
