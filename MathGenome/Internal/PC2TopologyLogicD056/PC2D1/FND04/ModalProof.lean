import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalProof

namespace PC2D1.FND04.Modal

def substitution : (Atom → Formula) → Formula → Formula := Formula.subst

def booleanEvaluation : (Atom → Prop) → Formula → Prop := Formula.boolEval

def booleanTautology : Formula → Prop := Formula.Tautology

def axiomInstances : Set Formula → Set Formula := instancesOf

def theoremProof : Set Formula → Formula → Prop := TheoremProof

def localProof : Set Formula → Set Formula → Formula → Prop := LocalProof

def namedScheme : Type := Scheme

def schemeFormula : Scheme → Formula → Formula := Scheme.apply

def selectedAxioms : Set Scheme → Set Formula := schemeInstances

def lobAxiom : Formula → Formula := lob

def KAxioms : Set Formula := K

def S4Axioms : Set Formula := S4

def S5Axioms : Set Formula := S5

def GLAxioms : Set Formula := GL

theorem localProof_empty_iff (E : Set Formula) (A : Formula) :
    LocalProof E ∅ A ↔ TheoremProof E A := by
  refine ⟨fun h => ?_, LocalProof.thm⟩
  induction h with
  | hyp h => exact False.elim h
  | thm h => exact h
  | mp _ _ hi ha => exact .mp hi ha

end PC2D1.FND04.Modal
