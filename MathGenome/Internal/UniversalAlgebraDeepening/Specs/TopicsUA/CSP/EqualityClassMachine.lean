import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.UnaryStackPrograms
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityWordSemantics

namespace TopicsUA.CSP.EqualityClassMachineSpec

open StackProgram
open scoped StackProgram

def reverseEdgeInput : Program :=
  .loop (.nonempty edgeCount)
    (popBit edgeCount ;;ₛ moveNumeral source reverseEdges numeral ;;ₛ
     moveNumeral source reverseEdges numeral)

def collectEdges : Program :=
  readUnary source edgeCount ;;ₛ reverseEdgeInput ;;ₛ reverseNumerals reverseEdges edges numeral

def buildTable : Program :=
  .loop (.nonempty varCount)
    (popBit varCount ;;ₛ copy varCount numeral ;;ₛ pushUnary numeral table)

def initializeTable : Program :=
  popBit source ;;ₛ readUnary source varCount ;;ₛ buildTable

def compareCopies : Program :=
  copy numeral preservedCopy ;;ₛ copy rightLabel soughtCopy ;;ₛ compare soughtCopy preservedCopy

def selectLabel : Program :=
  .branch (.empty mismatch) (clear numeral ;;ₛ copy leftLabel numeral) (clear mismatch)

def rewriteLabel : Program :=
  readUnary table numeral ;;ₛ compareCopies ;;ₛ selectLabel ;;ₛ pushUnary numeral reverseTable

def rewriteTable : Program :=
  .loop (.nonempty table) rewriteLabel

def relabelTable : Program :=
  rewriteTable ;;ₛ reverseNumerals reverseTable table numeral

def mergeLabels : Program :=
  readLabel edges leftLabel ;;ₛ readLabel edges rightLabel ;;ₛ
  relabelTable ;;ₛ clear leftLabel ;;ₛ clear rightLabel

def mergeAll : Program := .loop (.nonempty edges) mergeLabels

def registerRepresentative : Program :=
  .branch (.empty found)
    (pushUnary label representativesTape ;;ₛ pushBit repCount true)
    (clear label ;;ₛ popBit found)

def representativeStep : Program :=
  readUnary reverseTable label ;;ₛ findLabel representativesTape ;;ₛ
  registerRepresentative ;;ₛ clear lookupIndex

def buildRepresentatives : Program := .loop (.nonempty reverseTable) representativeStep

def collectRepresentatives : Program :=
  copy table scanTape ;;ₛ reverseNumerals scanTape reverseTable numeral ;;ₛ buildRepresentatives

def ClassStageType := Program

def classStage : Program :=
  collectEdges ;;ₛ initializeTable ;;ₛ mergeAll ;;ₛ collectRepresentatives

/-- The representative count contains one true bit per class and no terminator. -/
def classMemory (rest : Word) (xs rs : List Nat) : Memory :=
  Function.update
    (Function.update (Function.update (input rest) table (numerals xs))
      representativesTape (numerals rs))
    repCount (List.replicate rs.length true)

def prefixMemory (w : Word) : Memory :=
  let p := EqualityWordSemanticsSpec.readPrefix w
  let xs := EqualityWordSemanticsSpec.labels p.numVars p.edges
  classMemory p.rest xs (EqualityWordSemanticsSpec.representatives xs)

noncomputable def timeBound : Polynomial Nat := 256 * (Polynomial.X + 1)^3

def RepresentativeSweep : Prop :=
  ∀ (s : Memory) (xs : List Nat) (B : Nat),
    s reverseTable = numerals xs.reverse →
    emptyOutside s [source, table, reverseTable] →
    xs.length ≤ B → (∀ a ∈ xs, a ≤ B) →
    ExecutesWithin buildRepresentatives s
      (Function.update
        (Function.update (Function.update s reverseTable []) representativesTape
          (numerals xs.dedup))
        repCount (List.replicate xs.dedup.length true))
      (timeBound.eval B)

def ClassStageExecution (p : Program) : Prop :=
  ∀ w, ExecutesWithin p (input w) (prefixMemory w) (timeBound.eval w.length)

def ClassStageRun : Prop := ClassStageExecution classStage

def ClassStageSizes : Prop :=
  ∀ w,
    let p := EqualityWordSemanticsSpec.readPrefix w
    let xs := EqualityWordSemanticsSpec.labels p.numVars p.edges
    let rs := EqualityWordSemanticsSpec.representatives xs
    p.rest.length ≤ w.length ∧ xs.length = p.numVars ∧ xs.length ≤ w.length ∧
      (∀ x ∈ xs, x < p.numVars) ∧ rs.length ≤ xs.length ∧ (∀ r ∈ rs, r ∈ xs) ∧
      (numerals xs).length ≤ w.length * (w.length + 1) ∧
      (numerals rs).length ≤ w.length * (w.length + 1)

end TopicsUA.CSP.EqualityClassMachineSpec
