import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Zero
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

namespace Specs.JointGeometry.CounterQueries

open JointGeometry.CounterMachine
open CounterWords WordDefs
open Amplifier (letter exponent)

universe u
noncomputable section

abbrev State (Q : Type u) := Q ⊕ (Bool × Fin 3)

abbrev QueryAlphabet (r : ℕ) (Q : Type u) := Alphabet r (State Q)

def liftInstruction {Q : Type u} : Instruction Q → Instruction (State Q)
  | .increment i q => .increment i (.inl q)
  | .decrement i q => .decrement i (.inl q)
  | .branch i q z => .branch i (.inl q) (.inl z)

def extendedProgram {Q : Type u} [Finite Q] (p : Program Q) : Program (State Q) where
  initial := .inl p.initial
  accepting := .inl p.accepting
  initial_ne_accepting := fun h => p.initial_ne_accepting (Sum.inl.inj h)
  instruction
    | .inl q => (p.instruction q).map liftInstruction
    | .inr _ => none
  accepting_halts := by simp [p.accepting_halts]

def endpointState {Q : Type u} [Finite Q] (p : Program Q) (accept : Bool) : Q :=
  if accept then p.accepting else p.initial

def chainState {Q : Type u} (accept : Bool) (i : Fin 3) : State Q := .inr (accept, i)

def nextChainState {Q : Type u} [Finite Q] (p : Program Q) (accept : Bool)
    (i : Fin 3) : State Q :=
  if h : i.val + 1 < 3 then chainState accept ⟨i.val + 1, h⟩
  else .inl (endpointState p accept)

def chainLinks {Q : Type u} [Finite Q] (r : ℕ) (p : Program Q) (accept : Bool)
    (i : Fin 3) : List (Word (QueryAlphabet r Q) × Word (QueryAlphabet r Q)) :=
  [(letter (controlLetter (.inl (chainState accept i))),
    privatePort (chainState accept i) false 0 i),
   (privatePort (chainState accept i) false 1 i,
    letter (controlLetter (.inl (nextChainState p accept i))))]

def queryRules {Q : Type u} [Finite Q] (r : ℕ) (p : Program Q) :
    List (Word (QueryAlphabet r Q) × Word (QueryAlphabet r Q)) :=
  rules r (extendedProgram p) ++
    ([false, true].flatMap fun accept =>
      ([0, 1, 2] : List (Fin 3)).flatMap fun i => chainLinks r p accept i)

def queryWord {Q : Type u} (r : ℕ) (accept : Bool) : Word (QueryAlphabet r Q) :=
  letter (controlLetter (.inl (chainState accept 0)))

def QueryRulesType :=
  ∀ {Q : Type u} [Finite Q] (r : ℕ), Program Q →
    List (Word (QueryAlphabet r Q) × Word (QueryAlphabet r Q))

def QueryWordType :=
  ∀ {Q : Type u} (r : ℕ), Bool → Word (QueryAlphabet r Q)

def QueryReachability : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) (r : ℕ),
    Joined (queryRules r p) (queryWord r false) (queryWord r true) ↔
      Relation.ReflTransGen (Spec.step p (some (exponent r)))
        (Spec.initialConfig p) (Spec.acceptingConfig p)

end
end Specs.JointGeometry.CounterQueries
