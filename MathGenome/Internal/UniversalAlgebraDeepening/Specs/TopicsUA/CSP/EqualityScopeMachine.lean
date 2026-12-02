import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.UnaryStackPrograms
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityWordSemantics

namespace TopicsUA.CSP.EqualityScopeMachineSpec

open StackProgram
open scoped StackProgram

/-- The four registers supplied by the class stage. The count has no terminator. -/
def initialMemory (w : Word) (labels reps : List Nat) : Memory :=
  Function.update
    (Function.update
      (Function.update (input w) table (EqualityWordSemanticsSpec.numerals labels))
      representativesTape (EqualityWordSemanticsSpec.numerals reps))
    repCount (List.replicate reps.length true)

def writeCoordinate : Program :=
  popBit coordinateCount ;;ₛ
  readLabel source label ;;ₛ findLabel representativesTape ;;ₛ
  emitUnary lookupIndex reverseResult ;;ₛ clear found ;;ₛ clear label

def writeConstraint (arities : List Nat) : Program :=
  popBit relationCount ;;ₛ
  readUnary source numeral ;;ₛ copy numeral preservedCopy ;;ₛ
  emitUnary preservedCopy reverseResult ;;ₛ selectArity arities ;;ₛ
  .loop (.nonempty coordinateCount) writeCoordinate

def program (arities : List Nat) : Program :=
  pushBit reverseResult true ;;ₛ emitUnary repCount reverseResult ;;ₛ
  readUnary source relationCount ;;ₛ copy relationCount numeral ;;ₛ
  emitUnary numeral reverseResult ;;ₛ
  .loop (.nonempty relationCount) (writeConstraint arities) ;;ₛ
  clear source ;;ₛ clear table ;;ₛ clear representativesTape ;;ₛ
  reverseOnto reverseResult destination

def InitialMemoryType := Word → List Nat → List Nat → Memory

def ProgramType := List Nat → Program

/-- A single polynomial for each fixed arity table bounds the entire run on
every remainder word and on arbitrary bounded label and representative lists. -/
def Correct : Prop :=
  ∀ arities, ∃ bound : Polynomial Nat,
    ∀ (B : Nat) (w : Word) (labels reps : List Nat),
      w.length ≤ B → labels.length ≤ B → reps.length ≤ B →
      (∀ x ∈ labels, x ≤ B) → (∀ x ∈ reps, x ≤ B) →
      ExecutesWithin (program arities) (initialMemory w labels reps)
        (output (EqualityWordSemanticsSpec.scopeOutput arities labels reps w)) (bound.eval B)

end TopicsUA.CSP.EqualityScopeMachineSpec
