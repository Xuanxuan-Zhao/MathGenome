import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProductMeasure

open MeasureTheory
open scoped BigOperators ENNReal

namespace ShiftLimits.ListsSpec

noncomputable section

/-- Real absolutely summable sequences with their norm topology. -/
abbrev LengthSequence := lp (fun _ : ℕ => ℝ) 1

instance lengthSequenceMeasurableSpace : MeasurableSpace LengthSequence := borel _

instance lengthSequenceBorelSpace : BorelSpace LengthSequence := ⟨rfl⟩

/-- Regard a sequence as an element of ℓ¹, with zero as the exceptional value. -/
def packLengths (a : ℕ → ℝ) : LengthSequence := by
  classical
  exact if h : Memℓp a 1 then ⟨a, h⟩ else 0

/-- The entry at zero-based rank `k`. Take the supremum of the smallest
entry among any choice of `k + 1` distinct indices. -/
def rankedLength (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (⨆ e : Fin (k + 1) ↪ ℕ, ⨅ j : Fin (k + 1), ENNReal.ofReal (a (e j))).toReal

/-- The decreasing rearrangement on nonnegative summable inputs. -/
def rankedLengths (a : ℕ → ℝ) : LengthSequence :=
  packLengths (rankedLength a)

/-- Prime pieces with denominator `log N`. The factor list repeats primes
according to their multiplicities, and lookup beyond its length gives zero. -/
def primeFactorLengthsAt (N n : ℕ) : LengthSequence :=
  rankedLengths fun i =>
    (n.primeFactorsList[i]?.map (fun p => Real.log (p : ℝ) / Real.log (N : ℝ))).getD 0

/-- Prime pieces with denominator `log n`, including the empty list at one. -/
def primeFactorLengths (n : ℕ) : LengthSequence :=
  primeFactorLengthsAt n n

/-- Uniform probability on the open unit interval, viewed as a law on ℝ. -/
def stickUniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Ioo 0 1), ⟨by simp⟩⟩

/-- Index zero is the first draw. -/
def stickInputs : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi (fun _ : ℕ => (stickUniform : Measure ℝ)), inferInstance⟩

/-- Unallocated portion after the first `i` draws. -/
def stickRemainder (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, (1 - v j)

/-- The unsorted lengths in order of allocation. -/
def stickLengths (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  v i * stickRemainder v i

/-- Poisson–Dirichlet law of parameter one on real ℓ¹. -/
def poissonDirichletOne : ProbabilityMeasure LengthSequence :=
  stickInputs.map (fun v => rankedLengths (stickLengths v))

/-- Retain just the pieces strictly above `δ`. On a ranked sequence with a
positive threshold this leaves a ranked, zero-padded sequence. -/
def truncateLengths (δ : ℝ) (a : LengthSequence) : LengthSequence :=
  packLengths fun i => if δ < a i then a i else 0

/-- Counting measure on ordered tuples of distinct retained indices. Different
indices with the same value still contribute separately. At order zero the
empty tuple is counted once. -/
def lengthTupleMeasure (δ : ℝ) (s : ℕ) (a : LengthSequence) : Measure (Fin s → ℝ) := by
  classical
  exact Measure.sum fun e : Fin s ↪ ℕ =>
    if ∀ i : Fin s, δ < a (e i) then Measure.dirac (fun i => a (e i)) else 0

def measurableRankedLengthsStatement : Prop := Measurable rankedLengths

def measurableStickLengthsStatement : Prop := Measurable stickLengths

def measurableTruncateLengthsStatement : Prop :=
  ∀ δ, Measurable (truncateLengths δ)

def primeFactorLengthsOneStatement : Prop := primeFactorLengths 1 = 0

def lengthTupleMeasureZeroStatement : Prop :=
  ∀ δ a, lengthTupleMeasure δ 0 a = Measure.dirac (fun i => Fin.elim0 i)

abbrev LengthSequenceType := type_of% @LengthSequence
abbrev packLengthsType := type_of% @packLengths
abbrev rankedLengthType := type_of% @rankedLength
abbrev rankedLengthsType := type_of% @rankedLengths
abbrev primeFactorLengthsAtType := type_of% @primeFactorLengthsAt
abbrev primeFactorLengthsType := type_of% @primeFactorLengths
abbrev stickUniformType := type_of% @stickUniform
abbrev stickInputsType := type_of% @stickInputs
abbrev stickRemainderType := type_of% @stickRemainder
abbrev stickLengthsType := type_of% @stickLengths
abbrev poissonDirichletOneType := type_of% @poissonDirichletOne
abbrev truncateLengthsType := type_of% @truncateLengths
abbrev lengthTupleMeasureType := type_of% @lengthTupleMeasure

end

end ShiftLimits.ListsSpec
