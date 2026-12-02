import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver

namespace TopicsUA.CSP.PairPropagationWordsSpec

open FiniteDecisionSpec
open FrameEncodingSpec (frameWord writeList)
open OracleDriver (WordRoutine)
open PairPropagation
open TimeModelSpec (Word unary separatePair)

universe u

/-- A cap records the retained values in the input domain order, including
an unchanged list for every isolated variable. -/
def replyWord {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) : Outcome S.D → Word
  | .reject => [false, false]
  | .certify => [false, true]
  | .restrict allowed => true :: writeList (writeList unary) (S.vars.map fun x =>
      ((S.values x).filter fun a => decide ((⟨x, a⟩ : Value S.D) ∈ allowed)).map
        fun a => (number a.val).val)

/-- All actual variable-value tags, in frame variable order and then
current domain order. The matrix uses their lexicographic product order. -/
def valueTags {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w) : List (Value S.D) :=
  S.vars.flatMap fun x => (S.values x).map fun a => ⟨x, a⟩

def matrixWord {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w) (P : PairTable S.D) : Word :=
  ((valueTags S).product (valueTags S)).map fun p => decide (p ∈ P)

/-- Classify a relation after the initial bad-input test. -/
def classify {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w) (P : PairTable S.D) : Outcome S.D :=
  let active := Recipe.activeVariables S.tables
  if Recipe.badPair active P then .reject
  else
    let allowed := Recipe.allowed active P
    if allowed = Finset.univ then .certify else .restrict allowed

/-- The context is the static data used to assemble the sweep probes and
classification scans. Its internal layout belongs to the implementation. -/
structure Prepared where
  invalid : Bool
  active : Word
  initial : Word
  fuel : Nat
  context : Word

def preparedWord (p : Prepared) : Word :=
  p.invalid :: separatePair (p.active,
    separatePair (p.initial, separatePair (unary p.fuel, p.context)))

def iterate (sweep : Word × Word → Word) (p : Prepared) (i : Nat) : Word :=
  (fun matrix => sweep (p.context, matrix))^[i] p.initial

def result (prepare : Word → Prepared) (sweep finish : Word × Word → Word)
    (input : Word) : Word :=
  let p := prepare input
  if p.invalid then [false, false]
  else finish (p.context, iterate sweep p p.fuel)

/-- The routine and all its exposed stages operate on finite-alphabet words.
Their machine bounds apply on every input, including malformed words. The
shared size bound is in the length of the original raw frame word. -/
def PairPropagationTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    ∃ (prepare : Word → Prepared) (sweep finish : Word × Word → Word)
      (bound : Polynomial Nat),
      Nonempty (WordRoutine id preparedWord prepare) ∧
      Nonempty (WordRoutine separatePair id sweep) ∧
      Nonempty (WordRoutine separatePair id finish) ∧
      Nonempty (WordRoutine id id (fun input => separatePair
        (input, result prepare sweep finish input))) ∧
      (∀ input,
        let p := prepare input
        (preparedWord p).length ≤ bound.eval input.length ∧
        (separatePair (input, result prepare sweep finish input)).length ≤
          bound.eval input.length ∧
        (∀ i ≤ p.fuel, (separatePair (p.context, iterate sweep p i)).length ≤
          bound.eval input.length)) ∧
      (∀ (S : Frame.{u,0} w), arityBounded k S →
        let input := frameWord number S
        let p := prepare input
        let active := Recipe.activeVariables S.tables
        let initial := Recipe.initial S.tables active
        p.invalid = decide (Recipe.badInput S.tables) ∧
        p.active = S.vars.map (fun x => decide (x ∈ active)) ∧
        p.initial = matrixWord S initial ∧
        p.fuel = initial.card + 1 ∧
        (∀ P : PairTable S.D,
          sweep (p.context, matrixWord S P) = matrixWord S (Recipe.sweep active P) ∧
          finish (p.context, matrixWord S P) = replyWord number S (classify S P)) ∧
        result prepare sweep finish input = replyWord number S (Recipe.test S.tables))

end TopicsUA.CSP.PairPropagationWordsSpec
