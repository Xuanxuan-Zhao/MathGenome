import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_Reduction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_DenseReadWord
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Specs.JointGeometry.DenseEmitArray

open BinaryModel Transducers ReplacementReduction

def loopSlots {K : ℕ} (levels : List (Fin K × Fin K)) : List (Fin K) :=
  levels.flatMap fun p => [p.1, p.2]

/-- Controls 0 and 1 are comparison temporaries, 2 is scratch, 3 through 5
are flags, and 6 holds the unary arity. The bound holds unary arity plus one. -/
structure Layout {K : ℕ} (ctl : Fin 7 → Fin K) (bound tally : Fin K)
    (levels : List (Fin K × Fin K)) (tuple left right : List (Fin K)) : Prop where
  disjointSlots :
    (bound :: tally :: (List.finRange 7).map ctl ++ loopSlots levels ++ tuple ++ left ++ right).Nodup
  tupleWidth : tuple.length = levels.length
  leftWidth : left.length = levels.length
  rightWidth : right.length = levels.length

/-- Every non-flag work stack is empty at entry and after emission. -/
def Clean {K : ℕ} (ctl : Fin 7 → Fin K) (tally : Fin K)
    (levels : List (Fin K × Fin K)) (tuple : List (Fin K)) (r : Registers K) : Prop :=
  r.stack (ctl 0) = [] ∧ r.stack (ctl 1) = [] ∧ r.stack (ctl 2) = [] ∧
    r.stack tally = [] ∧ (∀ j ∈ loopSlots levels, r.stack j = []) ∧
    (∀ j ∈ tuple, r.stack j = [])

def EmitterContract {K : ℕ} (ctl : Fin 7 → Fin K) (bound tally : Fin K)
    (levels : List (Fin K × Fin K)) (tuple left right : List (Fin K)) (p : Program K) : Prop :=
  ∃ cost : Polynomial ℕ, ∀ (x : Bits) (r : Registers K) (n : ℕ) (u v : WordData n),
    r.stack (ctl 6) = List.replicate n true →
    r.stack bound = List.replicate (n + 1) true →
    Clean ctl tally levels tuple r →
    DenseReadWord.storedIndices r left ((DenseReadWord.occurrences u).map Fin.val) →
    DenseReadWord.storedIndices r right ((DenseReadWord.occurrences v).map Fin.val) →
    ∃ z t, p.Executes x r z t ∧ t ≤ cost.eval n ∧ z.head = r.head ∧
      z.reversed =
        (encodeList encodeRat (denseCoefficients levels.length (difference u v))).reverse ++
          r.reversed ∧
      Clean ctl tally levels tuple z ∧
      (∀ j ∈ left ++ right, z.stack j = r.stack j) ∧
      (∀ j, j ≠ ctl 3 → j ≠ ctl 4 → j ≠ ctl 5 → z.stack j = r.stack j)

def EmitterExists : Prop :=
  ∀ {K : ℕ} (ctl : Fin 7 → Fin K) (bound tally : Fin K)
    (levels : List (Fin K × Fin K)) (tuple left right : List (Fin K)),
    Layout ctl bound tally levels tuple left right →
      ∃ p : Program K, EmitterContract ctl bound tally levels tuple left right p

def ClearBankExists : Prop :=
  ∀ {K : ℕ} (bank : List (Fin K)), ∃ p : Program K,
    ∀ (x : Bits) (r : Registers K) (L : ℕ), (∀ j ∈ bank, (r.stack j).length ≤ L) →
      ∃ z t, p.Executes x r z t ∧ t ≤ bank.length * (2 * L + 1) + 1 ∧
        (∀ j ∈ bank, z.stack j = []) ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
        (∀ j ∉ bank, z.stack j = r.stack j)

end Specs.JointGeometry.DenseEmitArray
