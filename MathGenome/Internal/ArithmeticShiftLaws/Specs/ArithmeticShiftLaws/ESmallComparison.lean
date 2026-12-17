import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SmallPrimeComparison

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.ESmallComparisonSpec

open EDataSpec (CompletePhase roughCutoff)
open ShiftLimits.SmallPrimeModel (modelMean comparisonError)
open ShiftLimits.SmallPrimeIndependence (dyadicMean localDifference)
open ComplexShiftLimits.Companion.SmallPrimeComparisonSpec (observation)

/-- The dyadic mean uses the actual number of integers in `(X, 2X]`.
The model averages at each prime over the residues modulo
`p ^ ⌊log R / log p⌋₊`, then multiplies those averages. The error
includes the valuation cap, the endpoint error up to depth
`⌊√(log X / log R)⌋₊`, and the factorial remainder. -/
def comparisonBoundStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ), Function.Injective b →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧
      ∀ (X : ℝ), X₀ ≤ X →
        ∀ (w : Fin r → CompletePhase),
          (∀ i (p : ℕ), p.Prime → roughCutoff X < (p : ℝ) → w i p = 1) →
          ‖dyadicMean X (fun n ↦ ∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
            modelMean (roughCutoff X) b w‖ ≤ C * comparisonError r X

def errorTendsToZeroStatement : Prop :=
  ∀ r : ℕ, Tendsto (comparisonError r) atTop (𝓝 0)

def comparisonStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → CompletePhase),
    Function.Injective b → Tendsto X atTop atTop →
    (∀ k i (p : ℕ), p.Prime → roughCutoff (X k) < (p : ℝ) → w k i p = 1) →
    Tendsto (fun k ↦
      dyadicMean (X k) (fun n ↦ ∏ i, (w k i).zeroExtend ((n : ℤ) + b i)) -
        modelMean (roughCutoff (X k)) b (w k)) atTop (𝓝 0)

/-- The same comparison for each single-site marginal. -/
def marginalComparisonStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → CompletePhase),
    Tendsto X atTop atTop →
    (∀ k i (p : ℕ), p.Prime → roughCutoff (X k) < (p : ℝ) → w k i p = 1) →
    ∀ i, Tendsto (fun k ↦
      dyadicMean (X k) (fun n ↦ (w k i).zeroExtend ((n : ℤ) + b i)) -
        modelMean (roughCutoff (X k)) (fun _ : Fin 1 ↦ b i) (fun _ ↦ w k i)) atTop (𝓝 0)

def localBoundStatement : Prop :=
  ∀ (r p l : ℕ) (b : Fin r → ℤ) (w : Fin r → CompletePhase), p.Prime →
    (∀ i j, i ≠ j → ¬ (p : ℤ) ∣ b i - b j) →
    ‖localDifference p l b w‖ ≤ (2 * (r : ℝ)) ^ 2 / (p : ℝ) ^ 2

def fixedPrimeStatement : Prop :=
  ∀ (r p : ℕ) (b : Fin r → ℤ) (w : ℕ → Fin r → CompletePhase) (l : ℕ → ℕ),
    p.Prime → (∀ i, Tendsto (fun k ↦ w k i p) atTop (𝓝 (1 : Circle))) →
    Tendsto (fun k ↦ localDifference p (l k) b (w k)) atTop (𝓝 0)

/-- Factorization of the normalized shifted means along arbitrary diverging scales,
with an independent choice of conjugation at each site. -/
def independenceStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → CompletePhase)
    (conjugate : Fin r → Bool), Function.Injective b → Tendsto X atTop atTop →
    (∀ k i (p : ℕ), p.Prime → roughCutoff (X k) < (p : ℝ) → w k i p = 1) →
    (∀ i (p : ℕ), p.Prime → Tendsto (fun k ↦ w k i p) atTop (𝓝 (1 : Circle))) →
    Tendsto (fun k ↦
      dyadicMean (X k) (fun n ↦ ∏ i, observation b (w k) conjugate i n) -
        ∏ i, dyadicMean (X k) (observation b (w k) conjugate i)) atTop (𝓝 0)

def independenceAtTopStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (w : ℝ → Fin r → CompletePhase)
    (conjugate : Fin r → Bool), Function.Injective b →
    (∀ X i (p : ℕ), p.Prime → roughCutoff X < (p : ℝ) → w X i p = 1) →
    (∀ i (p : ℕ), p.Prime → Tendsto (fun X ↦ w X i p) atTop (𝓝 (1 : Circle))) →
    Tendsto (fun X ↦
      dyadicMean X (fun n ↦ ∏ i, observation b (w X) conjugate i n) -
        ∏ i, dyadicMean X (observation b (w X) conjugate i)) atTop (𝓝 0)

end ArithmeticShiftLaws.ESmallComparisonSpec
