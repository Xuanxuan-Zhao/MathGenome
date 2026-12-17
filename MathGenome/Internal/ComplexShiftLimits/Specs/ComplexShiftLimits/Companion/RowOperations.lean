import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws

open MeasureTheory OrdinaryV89 ProbabilityTheory
open CodingModelSpec (PrefixData Cutoff)
open CodingRowsSpec (rowAverage rowIndices phase phaseAverage divisibilityWeight primeWeight)

namespace ComplexShiftLimits.Companion.RowOperationsSpec

noncomputable section

/-- The normalization by the expected row length gives mean one under each prefix. -/
def rowMean : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (A : PrefixData Ω) (c : Cutoff)
      (L s : ℕ) [NeZero L] [NeZero s],
    (∫ x, rowAverage ℝ L s (A.z x) (fun _ => 1) ∂A.M c) = 1

/-- Restricting a row by a coprime second divisibility condition. -/
def rowIntersection : Prop :=
  ∀ (K : Type) [Field K] (L s t : ℕ) [NeZero L] [NeZero s] [NeZero t],
    s.Coprime t → ∀ (z : ProfiniteInt) (f : Fin L → K),
      rowAverage K L (s * t) z f =
        rowAverage K L s z (fun i => divisibilityWeight K t z i.val * f i)

/-- The starting point of the row is the representative of `-z mod s`. -/
def rowAverageAtPhase : Prop :=
  ∀ (K : Type*) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
      (z : ProfiniteInt) (f : Fin L → K),
    rowAverage K L s z f = phaseAverage K L (phase s z) f

/-- The unnormalized intersection count has expectation `L / (s * t)`. -/
def rowIntersectionCountMean : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (A : PrefixData Ω) (c : Cutoff)
      (L s t : ℕ) [NeZero L] [NeZero s] [NeZero t],
    s.Coprime t →
      (∫ x, ((rowIndices L s (A.z x) ∩ rowIndices L t (A.z x)).card : ℝ) ∂A.M c) =
        (L : ℝ) / ((s : ℝ) * t)

/-- If both prime steps are comparable to `P`, the mean is comparable to `N / P`. -/
def primeRowIntersectionBounds : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (A : PrefixData Ω) (c : Cutoff)
      (N P : ℕ) [NeZero N] [NeZero P] (s t : Nat.Primes) (a b : ℝ),
    s ≠ t → 0 < a →
    a * P ≤ (s.val : ℝ) → (s.val : ℝ) ≤ b * P →
    a * P ≤ (t.val : ℝ) → (t.val : ℝ) ≤ b * P →
    let m := ∫ x, ((rowIndices (N * P) s.val (A.z x) ∩
                    rowIndices (N * P) t.val (A.z x)).card : ℝ) ∂A.M c
    ((N : ℝ) / P) / b ^ 2 ≤ m ∧ m ≤ ((N : ℝ) / P) / a ^ 2

def primeWeightMean : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty),
    (∫ z, primeWeight ℝ F hF z ∂ProfiniteInt.haar) = 1

def primeWeightSecondMoment : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty),
    (∫ z, primeWeight ℝ F hF z ^ 2 ∂ProfiniteInt.haar) ≤
      1 + ((F.sup (fun p => p.val) : ℕ) : ℝ) / F.card

def primeWeightsIndependent : Prop :=
  ∀ {ι : Type} (F : ι → Finset Nat.Primes) (hF : ∀ i, (F i).Nonempty),
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    iIndepFun (fun i => primeWeight ℝ (F i) (hF i)) ProfiniteInt.haar

end

end ComplexShiftLimits.Companion.RowOperationsSpec
