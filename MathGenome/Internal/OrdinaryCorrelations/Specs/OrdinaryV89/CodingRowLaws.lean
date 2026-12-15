import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRows
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingRowLawsSpec

open CodingRowsSpec

noncomputable section

/-- The normalization gives mean one on every positive-length interval,
for any law whose profinite marginal is Haar. -/
def rowMeanStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (z : Ω → ProfiniteInt),
    MeasurePreserving z μ ProfiniteInt.haar →
    ∀ (L s : ℕ) [NeZero L] [NeZero s],
      (∫ ω, rowAverage ℝ L s (z ω) (fun _ => 1) ∂μ) = 1

def rowBoundStatement : Prop :=
  ∀ (L s : ℕ) [NeZero L] [NeZero s] (z : ProfiniteInt),
    rowAverage ℝ L s z (fun _ => 1) ≤ 1 + (s : ℝ) / L

def rowIntersectionStatement : Prop :=
  ∀ (K : Type) [Field K] (L s t : ℕ) [NeZero L] [NeZero s] [NeZero t],
    s.Coprime t → ∀ (z : ProfiniteInt) (f : Fin L → K),
      rowAverage K L (s * t) z f =
        rowAverage K L s z (fun i => divisibilityWeight K t z i.val * f i)

def primeWeightMeanStatement : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty),
    (∫ z, primeWeight ℝ F hF z ∂ProfiniteInt.haar) = 1

def primeWeightSecondMomentStatement : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty),
    (∫ z, primeWeight ℝ F hF z ^ 2 ∂ProfiniteInt.haar) ≤
      1 + ((F.sup (fun p => p.val) : ℕ) : ℝ) / F.card

/-- Disjoint prime supports give joint independence for measurable observations
of their full local coordinates. -/
def primeBlocksIndependentStatement : Prop :=
  ∀ {ι : Type} (S : ι → Set Nat.Primes)
    {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    (f : (i : ι) → ((p : S i) → PrimeIntegers p.val) → Y i),
    Pairwise (fun i j => Disjoint (S i) (S j)) →
    (∀ i, Measurable (f i)) →
    iIndepFun (fun i z => f i (fun p => z p.val)) ProfiniteInt.haar

def primeWeightsIndependentStatement : Prop :=
  ∀ {ι : Type} (F : ι → Finset Nat.Primes) (hF : ∀ i, (F i).Nonempty),
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    iIndepFun (fun i => primeWeight ℝ (F i) (hF i)) ProfiniteInt.haar

def primeWeightIndependentOfValuationsStatement : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty) (S : Set Nat.Primes),
    Disjoint (F : Set Nat.Primes) S →
    IndepFun (primeWeight ℝ F hF)
      (fun (z : ProfiniteInt) (p : S) =>
        LocalUniformity.Compatible.valuation p.val.val (z p.val))
      ProfiniteInt.haar

end

end OrdinaryV89.CodingRowLawsSpec
