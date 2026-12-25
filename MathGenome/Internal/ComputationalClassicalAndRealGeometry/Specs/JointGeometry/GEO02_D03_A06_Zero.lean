import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Tagged
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Counters

namespace Specs.JointGeometry.CounterWords

open WordDefs (Word Joined)
open Amplifier (TaggedAlphabet taggedTop taggedRules liftRules exponent lowerState endpoint letter)
open JointGeometry.CounterMachine

universe u

noncomputable section

/-- The right summand of the control alphabet contains the private states
(d_q) and (u_q), indexed by `false` and `true`. -/
abbrev Control (Q : Type u) := Q ⊕ (Q × Bool)

abbrev Alphabet (r : ℕ) (Q : Type u) := TaggedAlphabet r ⊕ (Control Q ⊕ Fin 3)

variable {Q : Type u} {r : ℕ}

abbrev amp : TaggedAlphabet r ↪ Alphabet r Q := Function.Embedding.inl

abbrev controlLetter (s : Control Q) : Alphabet r Q := .inr (.inl s)

abbrev counterLetter (i : Fin 3) : Alphabet r Q := .inr (.inr i)

abbrev counterIndex (i : Fin 3) : Fin 4 := i.castSucc

def complementLetter (i : Fin 3) : Alphabet r Q := amp (taggedTop r (Amplifier.b (counterIndex i)))

abbrev port (t : Fin 2) (i : Fin 3) : Word (Alphabet r Q) :=
  (endpoint r t (counterIndex i) 0).embDomain amp

def inventory (r : ℕ) (v : Fin 3 → ℕ) : Word (Alphabet r Q) :=
  ∑ i : Fin 3, (Finsupp.single (counterLetter i) (v i) +
    Finsupp.single (complementLetter i) (exponent r - v i))

def configurationWord (r : ℕ) (c : Configuration Q) : Word (Alphabet r Q) :=
  letter (controlLetter (.inl c.state)) + inventory r c.counts

def ordinaryRule (q q' : Q) (a b : Alphabet r Q) :
    Word (Alphabet r Q) × Word (Alphabet r Q) :=
  (letter (controlLetter (.inl q)) + letter a, letter (controlLetter (.inl q')) + letter b)

def privatePort (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3) : Word (Alphabet r Q) :=
  letter (controlLetter (.inr (q, side))) + port t i

/-- The branch entry, crossing, and exit rules use exactly the specified tags. -/
def zeroRules (r : ℕ) (q qZero : Q) (i : Fin 3) :
    List (Word (Alphabet r Q) × Word (Alphabet r Q)) :=
  [(letter (controlLetter (.inl q)), privatePort q false 1 i),
   (privatePort q false 0 i, privatePort q true 0 i),
   (privatePort q true 1 i, letter (controlLetter (.inl qZero)))]

def instructionRules (r : ℕ) (q : Q) :
    Option (Instruction Q) → List (Word (Alphabet r Q) × Word (Alphabet r Q))
  | none => []
  | some (.increment i q') => [ordinaryRule q q' (complementLetter i) (counterLetter i)]
  | some (.decrement i q') => [ordinaryRule q q' (counterLetter i) (complementLetter i)]
  | some (.branch i qZero qPos) =>
      ordinaryRule q qPos (counterLetter i) (counterLetter i) :: zeroRules r q qZero i

def programRules (r : ℕ) [Finite Q] (p : Program Q) :
    List (Word (Alphabet r Q) × Word (Alphabet r Q)) :=
  letI := Fintype.ofFinite Q
  (Finset.univ.toList : List Q).flatMap fun q => instructionRules r q (p.instruction q)

def amplifierRules (r : ℕ) (Q : Type u) :
    List (Word (Alphabet r Q) × Word (Alphabet r Q)) :=
  liftRules amp (taggedRules r)

def rules (r : ℕ) [Finite Q] (p : Program Q) :
    List (Word (Alphabet r Q) × Word (Alphabet r Q)) :=
  amplifierRules r Q ++ programRules r p

def Undirected [Finite Q] (p : Program Q) (r : ℕ) (a b : Configuration Q) : Prop :=
  Spec.step p (some (exponent r)) a b ∨ Spec.step p (some (exponent r)) b a

def ConfigurationWordType :=
  ∀ {Q : Type u} (r : ℕ), Configuration Q → Word (Alphabet r Q)

def RulesType :=
  ∀ {Q : Type u} (r : ℕ) [Finite Q], Program Q →
    List (Word (Alphabet r Q) × Word (Alphabet r Q))

/-- Reachability from a valid configuration. Every reached word with an
ordinary state has valid counts and is reached by undirected machine steps. -/
def OrdinaryReachability : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) (r : ℕ)
    (a : Configuration Q) (w : Word (Alphabet r Q)),
    Spec.bounded a (exponent r) →
    Joined (rules r p) (configurationWord r a) w →
    (∃ q : Q, w (controlLetter (.inl q)) ≠ 0) →
    ∃ b : Configuration Q, Spec.bounded b (exponent r) ∧
      w = configurationWord r b ∧ Relation.ReflTransGen (Undirected p r) a b

def ConfigurationReachability : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) (r : ℕ) (a b : Configuration Q),
    Spec.bounded a (exponent r) → Spec.bounded b (exponent r) →
    (Joined (rules r p) (configurationWord r a) (configurationWord r b) ↔
      Relation.ReflTransGen (Undirected p r) a b)

end
end Specs.JointGeometry.CounterWords
