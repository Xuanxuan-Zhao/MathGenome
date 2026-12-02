import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

namespace TopicsUA.CSP.AffineWeakeningWordsSpec

open FiniteDecisionSpec FrameEncodingSpec FrameWordScansSpec TimeModelSpec
open Turing

universe u

section

variable {A : Type u} [Fintype A] [LinearOrder A]
variable {m : Nat} {w : (Fin m → A) → A}

/-- The first field is the complete frame. The second field contains exactly
one unary occurrence ordinal in the current table list. -/
def inputWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (j : Nat) : Word :=
  separatePair (frameWord number S, unary j)

/-- The successful reply keeps the domains and replaces the selected
occurrence simultaneously by all its strict compatible weakenings, using
the reference normalization, deduplication and occurrence order. -/
def successWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (j : Fin S.tables.length) : Word :=
  let tables := Affine.LearningSpec.replaceExplicit S.operations
    (occurrenceOrder (U := S.domains)) S.tables j
  frameReply (some (frameWord number { S with tables := tables }))

/-- Canonical frame syntax, including ranges and domain closure, is the
published frame parser's contract. The ordinal must consume its whole field. -/
def validInput (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Prop :=
  ∃ (frame ordinal : Word) (j : Nat) (S : Frame.{u,0} w),
    readSeparatePair input = some (frame, ordinal) ∧
    readUnary ordinal = some (j, []) ∧
    parseFrame number w k frame = some S ∧ j < S.tables.length

def Correct (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (run : Word → Word) : Prop :=
  (∀ (S : Frame.{u,0} w) (j : Fin S.tables.length),
    arityBounded k S → (∀ x, (S.domains x).Nonempty) →
    run (inputWord number S j.val) = successWord number S j) ∧
  (∀ input, ¬ validInput number w k input → run input = frameReply none)

end

/-- An actual finite-alphabet run for every bit input. The same machine has
a uniform bound on every stack at each intermediate configuration. -/
def MachineBounds (run : Word → Word) : Prop :=
  ∃ M : TM2ComputableInPolyTime (id : Word → Word) (id : Word → Word) run,
    Nonempty (∀ p, Fintype (M.tm.Γ p)) ∧
    ∃ space : Polynomial Nat, ∀ (input : Word) (steps : Nat) (c : M.tm.Cfg),
      steps ≤ M.time.eval input.length →
      ProgramRuns M.tm.m (initList M.tm (input.map M.inputAlphabet.symm)) c steps →
      ∀ p, (c.stk p).length ≤ space.eval input.length

def ReplacementTime.{v} : Prop :=
  ∀ {A : Type v} [Fintype A] [LinearOrder A] {m : Nat}
    (w : (Fin m → A) → A) (k : Nat) (number : A ≃ Fin (Fintype.card A)),
    ∃ run : Word → Word, Correct number w k run ∧ MachineBounds run

end TopicsUA.CSP.AffineWeakeningWordsSpec
