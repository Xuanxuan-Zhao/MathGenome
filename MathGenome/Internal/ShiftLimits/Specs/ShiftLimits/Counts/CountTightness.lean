import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Measure.Tight

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.CountTightnessSpec

open MarksSpec

noncomputable section

/-- Expectation for the uniform sample on the positive prefix. -/
def prefixMean (N : ℕ+) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ), f n) / (N : ℕ)

def selectedPrimeProduct {r : ℕ} {B : Fin r → Finset ℕ} {l : Fin r → ℕ}
    (q : ∀ a, Fin (l a) ↪ ↥(B a)) : ℕ :=
  ∏ a, ∏ i, (q a i : ℕ)

def countLaw {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) :
    ProbabilityMeasure (PrimeCountVector r) :=
  (ProcessSpec.uniformPrefix N).map (countVector B)

def mixedCountFactorialStatement : Prop := by
  classical
  exact ∀ {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (l : Fin r → ℕ),
    Pairwise (fun a b => Disjoint (B a) (B b)) →
    (∀ a p, p ∈ B a → Nat.Prime p) →
    prefixMean N (fun n => ∏ a, ((primeCount (B a) n).descFactorial (l a) : ℝ)) =
      ∑ q : (∀ a, Fin (l a) ↪ ↥(B a)),
        (((N : ℕ) / selectedPrimeProduct q : ℕ) : ℝ) / (N : ℕ)

def totalCountFactorialBoundStatement : Prop :=
  ∀ {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (C : ℝ),
    Pairwise (fun a b => Disjoint (B a) (B b)) →
    (∀ a p, p ∈ B a → Nat.Prime p) →
    reciprocalPrimeMass (countBinsUnion B) ≤ C →
    ∀ j : ℕ, prefixMean N (fun n => ((totalPrimeCount (countVector B n)).descFactorial j : ℝ))
      ≤ C ^ j

def totalCountExponentialBoundStatement : Prop :=
  ∀ {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (C : ℝ),
    Pairwise (fun a b => Disjoint (B a) (B b)) →
    (∀ a p, p ∈ B a → Nat.Prime p) →
    reciprocalPrimeMass (countBinsUnion B) ≤ C →
    ∀ s : ℝ, 0 ≤ s →
      prefixMean N (fun n => (1 + s) ^ totalPrimeCount (countVector B n)) ≤ Real.exp (C * s)

def countLawsTightStatement : Prop :=
  ∀ {r : ℕ} {N : ℕ → ℕ+} (data : CountData N r),
    IsTightMeasureSet (Set.range (fun j => (countLaw (N j) (data.bins j) : Measure (PrimeCountVector r))))

def countLawSubsequenceStatement : Prop :=
  ∀ {r : ℕ} {N : ℕ → ℕ+} (data : CountData N r),
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure (PrimeCountVector r)),
      StrictMono φ ∧ ProcessSpec.WeakConverges atTop (fun j => countLaw (N (φ j)) (data.bins (φ j))) ρ

end

end ShiftLimits.CountTightnessSpec
