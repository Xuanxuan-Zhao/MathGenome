import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

namespace TopicsUA.CSP.Runtime.EliminationParserSpec

open Affine
open TimeModelSpec (Word unary)

/-- The symbols written by the parser, in ordinary reading order on the command stack. -/
inductive Command (m : Nat)
  | identity
  | contradiction
  | linear (p rhs : Fin m)
  | coefficient (a : Fin m)
  | endRow
  deriving DecidableEq

instance (m : Nat) : Fintype (Command m) :=
  Fintype.ofEquiv (Option (Option (Option (Fin m ⊕ (Fin m × Fin m))))) {
    toFun
      | none => .identity
      | some none => .contradiction
      | some (some none) => .endRow
      | some (some (some (.inl a))) => .coefficient a
      | some (some (some (.inr (p, rhs)))) => .linear p rhs
    invFun
      | .identity => none
      | .contradiction => some none
      | .endRow => some (some none)
      | .coefficient a => some (some (some (.inl a)))
      | .linear p rhs => some (some (some (.inr (p, rhs))))
    left_inv := by rintro (_ | (_ | (_ | (a | ⟨p, r⟩)))) <;> rfl
    right_inv := by intro c; cases c <;> rfl
  }

def encodeSpace (P : PrimeSpace) : Word :=
  let ps := (Finset.univ : Finset P.primes).sort
  unary ps.length ++ ps.flatMap fun p =>
    unary p.val ++ unary (P.dimension p)

def encodeEquation {P : PrimeSpace} : Equation P → Word
  | .identity => [false, false]
  | .contradiction => [false, true]
  | .linear p f _ rhs =>
    true :: (unary p.val ++ unary rhs.val ++
      (List.finRange (P.dimension p)).flatMap fun i => unary (f (Pi.single i 1)).val)

def encodeInput (P : PrimeSpace) (rows : List (Equation P)) : Word :=
  unary 4 ++ encodeSpace P ++ unary rows.length ++ rows.flatMap encodeEquation

def encodeHeader (P : PrimeSpace) {m : Nat} (p : Fin m) : Word :=
  if hp : p.val ∈ P.primes then false :: List.replicate (P.dimension ⟨p.val, hp⟩) true
  else []

theorem prime_lt_arity {m : Nat} (hm : 3 ≤ m) {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (p : P.primes) : p.val < m :=
  lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < m - 1) (allowed p.val p.property))
    (by omega)

def encodeCommand (m : Nat) (hm : 3 ≤ m) {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) : Equation P → List (Command m)
  | .identity => [.identity]
  | .contradiction => [.contradiction]
  | .linear p f _ rhs =>
    let hp := prime_lt_arity hm allowed p
    .linear ⟨p.val, hp⟩ ⟨rhs.val, (ZMod.val_lt rhs).trans hp⟩ ::
      ((List.finRange (P.dimension p)).map (fun i =>
        .coefficient ⟨(f (Pi.single i 1)).val, (ZMod.val_lt (f (Pi.single i 1))).trans hp⟩)
        ++ [.endRow])

def encodeCommands (m : Nat) (hm : 3 ≤ m) {P : PrimeSpace}
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P)) : List (Command m) :=
  rows.flatMap (encodeCommand m hm allowed)

def WellFormed (m : Nat) (w : Word) : Prop :=
  ∃ (P : PrimeSpace) (rows : List (Equation P)),
    (∀ p ∈ P.primes, p ∣ m - 1) ∧ encodeInput P rows = w

/-- A callable finite TM2 program with disjoint input, header, and command stacks.
    Alphabet equivalences map the external symbols into the internal stack alphabets. -/
structure Routine (m : Nat) where
  tm : Turing.FinTM2
  alphabetFinite : ∀ k : tm.K, Fintype (tm.Γ k)
  inputAlphabet : Bool ≃ tm.Γ tm.k₀
  headerKey : Fin m ↪ tm.K
  headerAlphabet : ∀ p, Bool ≃ tm.Γ (headerKey p)
  commandAlphabet : Command m ≃ tm.Γ tm.k₁
  input_ne_command : tm.k₀ ≠ tm.k₁
  header_ne_input : ∀ p, headerKey p ≠ tm.k₀
  header_ne_command : ∀ p, headerKey p ≠ tm.k₁
  acceptState : tm.σ
  rejectState : tm.σ
  accept_ne_reject : acceptState ≠ rejectState

def Routine.start {m : Nat} (r : Routine m) (w : Word) : r.tm.Cfg :=
  Turing.initList r.tm (w.map r.inputAlphabet)

def Routine.Accepted {m : Nat} (r : Routine m) (hm : 3 ≤ m) (P : PrimeSpace)
    (allowed : ∀ p ∈ P.primes, p ∣ m - 1) (rows : List (Equation P))
    (c : r.tm.Cfg) : Prop :=
  c.l = none ∧ c.var = r.acceptState ∧
    c.stk r.tm.k₁ = (encodeCommands m hm allowed rows).map r.commandAlphabet ∧
    (∀ p, c.stk (r.headerKey p) = (encodeHeader P p).map (r.headerAlphabet p)) ∧
    ∀ k, k ≠ r.tm.k₁ → (∀ p, k ≠ r.headerKey p) → c.stk k = []

def Routine.Rejected {m : Nat} (r : Routine m) (c : r.tm.Cfg) : Prop :=
  c.l = none ∧ c.var = r.rejectState ∧ ∀ k, c.stk k = []

def Routine.Correct {m : Nat} (r : Routine m) (hm : 3 ≤ m) : Prop :=
  ∃ cost : Polynomial Nat,
    (∀ (P : PrimeSpace) (rows : List (Equation P)) (allowed : ∀ p ∈ P.primes, p ∣ m - 1),
      let w := encodeInput P rows
      ∃ c : r.tm.Cfg, r.Accepted hm P allowed rows c ∧
        Nonempty (StateTransition.EvalsToInTime r.tm.step (r.start w) (some c)
          (cost.eval w.length))) ∧
    (∀ w : Word, ¬ WellFormed m w →
      ∃ c : r.tm.Cfg, r.Rejected c ∧
        Nonempty (StateTransition.EvalsToInTime r.tm.step (r.start w) (some c)
          (cost.eval w.length)))

def ParserCorrect : Prop :=
  ∀ (m : Nat) (hm : 3 ≤ m), ∃ r : Routine m, r.Correct hm

def EncodingBounds : Prop :=
  ∀ (m : Nat) (hm : 3 ≤ m), ∃ bound : Polynomial Nat,
    ∀ (P : PrimeSpace) (rows : List (Equation P)) (allowed : ∀ p ∈ P.primes, p ∣ m - 1),
      let n := (encodeInput P rows).length
      (∀ p : P.primes, P.dimension p ≤ bound.eval n) ∧
        rows.length ≤ bound.eval n ∧ (encodeCommands m hm allowed rows).length ≤ bound.eval n

def encodeSpaceType := type_of% (@encodeSpace)
def encodeSpaceValue : encodeSpaceType := @encodeSpace

def encodeEquationType := type_of% (@encodeEquation)
def encodeEquationValue : encodeEquationType := @encodeEquation

def encodeInputType := type_of% (@encodeInput)
def encodeInputValue : encodeInputType := @encodeInput

def encodeHeaderType := type_of% (@encodeHeader)
def encodeHeaderValue : encodeHeaderType := @encodeHeader

def encodeCommandType := type_of% (@encodeCommand)
def encodeCommandValue : encodeCommandType := @encodeCommand

def encodeCommandsType := type_of% (@encodeCommands)
def encodeCommandsValue : encodeCommandsType := @encodeCommands

end TopicsUA.CSP.Runtime.EliminationParserSpec
