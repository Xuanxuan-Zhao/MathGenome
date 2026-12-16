import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.StickLawSpec

open ListsSpec

noncomputable section

/-- The sum of a nonnegative test over ordered tuples of distinct indices. -/
def tupleSum (s : ℕ) (a : ℕ → ℝ) (f : (Fin s → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e : Fin s ↪ ℕ, f (fun i => a (e i))

def tupleSumType := type_of% @tupleSum

def remainderStatement : Prop :=
  ∀ (v : ℕ → ℝ) (j : ℕ),
    1 - (∑ i ∈ Finset.range j, stickLengths v i) = ∏ i ∈ Finset.range j, (1 - v i)

def meanRemainderStatement : Prop :=
  ∀ j : ℕ, (∫ v, stickRemainder v j ∂(stickInputs : Measure (ℕ → ℝ))) = (1 / 2 : ℝ) ^ j

def totalAllocatedStatement : Prop :=
  ∀ᵐ v ∂(stickInputs : Measure (ℕ → ℝ)), (∑' i, stickLengths v i) = 1

def poissonDirichletMassStatement : Prop :=
  (poissonDirichletOne : Measure LengthSequence) {a | (∑' i, a i) = 1} = 1

/-- The first piece has the uniform law and the unscaled tail allocation has the
original unsorted law, independently. Pointwise scaling reconstructs the tail. -/
def tailLawStatement : Prop :=
  (stickInputs : Measure (ℕ → ℝ)).map
      (fun v => (stickLengths v 0, stickLengths (fun i => v (i + 1)))) =
    (stickUniform : Measure ℝ).prod ((stickInputs : Measure (ℕ → ℝ)).map stickLengths) ∧
  ∀ (v : ℕ → ℝ) (i : ℕ),
    stickLengths v (i + 1) =
      (1 - stickLengths v 0) * stickLengths (fun j => v (j + 1)) i

/-- Order zero counts the empty tuple. -/
def tupleZeroStatement : Prop :=
  ∀ a f, tupleSum 0 a f = f (fun i => Fin.elim0 i)

/-- The mean tuple recursion, in nonnegative test form. The identity holds
without truncation, with infinite values allowed. -/
def tupleRecursionStatement : Prop :=
  ∀ (s : ℕ) (f : (Fin (s + 1) → ℝ) → ℝ≥0∞), Measurable f →
    (∫⁻ v, tupleSum (s + 1) (stickLengths v) f ∂(stickInputs : Measure (ℕ → ℝ))) =
      (∫⁻ t, ∫⁻ v,
        (tupleSum (s + 1) (fun i => (1 - t) * stickLengths v i) f +
          ∑ k : Fin (s + 1), tupleSum s (fun i => (1 - t) * stickLengths v i)
            (fun x => f (k.insertNth t x)))
        ∂(stickInputs : Measure (ℕ → ℝ)) ∂(stickUniform : Measure ℝ))

/-- For tests supported above the cutoff, unsorted sums compute the integrals
against the ranked factorial counting measure. -/
def rankedTupleStatement : Prop :=
  ∀ (δ : ℝ) (s : ℕ) (a : ℕ → ℝ) (f : (Fin s → ℝ) → ℝ≥0∞),
    0 < δ → Memℓp a 1 → (∀ i, 0 ≤ a i) → Measurable f →
    (∀ x, (∃ i, x i ≤ δ) → f x = 0) →
    (∫⁻ x, f x ∂lengthTupleMeasure δ s (rankedLengths a)) = tupleSum s a f

end

end ShiftLimits.StickLawSpec
