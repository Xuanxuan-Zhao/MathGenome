import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallPrimeIndependence

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.SmallPrimeComparisonSpec

open ShiftLimits
open ShiftLimits.SmallPrimeModel
open ShiftLimits.SmallPrimeIndependence

noncomputable section

/-- Signed sampling of a phase, with an independent choice of conjugation at each site. -/
def observation {r : ℕ} (b : Fin r → ℤ) (w : Fin r → Phase)
    (conjugate : Fin r → Bool) (i : Fin r) (n : ℕ) : ℂ :=
  if conjugate i then star ((w i).zeroExtend ((n : ℤ) + b i))
  else (w i).zeroExtend ((n : ℤ) + b i)

/-- Comparison with the product of uniform local expectations modulo
(p^{l_p}), with the three errors for truncation, endpoints and stopping. -/
def comparisonBoundStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ), Function.Injective b →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧
      ∀ (X : ℝ), X₀ ≤ X →
        ∀ (w : Fin r → Phase),
          (∀ i (p : ℕ), p.Prime → cutoff X < (p : ℝ) → w i p = 1) →
          ‖intervalMean X (fun n ↦ ∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
            modelMean (cutoff X) b w‖ ≤ C * comparisonError r X

/-- The full error bound tends to zero at the prescribed real scales. -/
def errorTendsToZeroStatement : Prop :=
  ∀ r, Tendsto (comparisonError r) atTop (𝓝 0)

def comparisonStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ), Function.Injective b →
    ∀ (X : ℕ → ℝ) (w : ℕ → Fin r → Phase), Tendsto X atTop atTop →
      (∀ k i (p : ℕ), p.Prime → cutoff (X k) < (p : ℝ) → w k i p = 1) →
      Tendsto (fun k ↦
        intervalMean (X k) (fun n ↦ ∏ i, (w k i).zeroExtend ((n : ℤ) + b i)) -
          modelMean (cutoff (X k)) b (w k)) atTop (𝓝 0)

def marginalComparisonStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → Phase),
    Tendsto X atTop atTop →
    (∀ k i (p : ℕ), p.Prime → cutoff (X k) < (p : ℝ) → w k i p = 1) →
    ∀ i, Tendsto (fun k ↦
      intervalMean (X k) (fun n ↦ (w k i).zeroExtend ((n : ℤ) + b i)) -
        modelMean (cutoff (X k)) (fun _ : Fin 1 ↦ b i) (fun _ ↦ w k i))
      atTop (𝓝 0)

/-- The two normalizations of the same real-endpoint sum differ by at most (1/X). -/
def normalizationBoundStatement : Prop :=
  ∀ (X : ℝ), 1 ≤ X → ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
    ‖intervalMean X f - dyadicMean X f‖ ≤ 1 / X

def localBoundStatement : Prop :=
  ∀ (r p l : ℕ) (b : Fin r → ℤ) (w : Fin r → Phase), p.Prime →
    (∀ i j, i ≠ j → ¬ (p : ℤ) ∣ b i - b j) →
    ‖localDifference p l b w‖ ≤ (2 * (r : ℝ)) ^ 2 / (p : ℝ) ^ 2

/-- The local discrepancy tends to zero even at an exceptional prime
and for an arbitrary sequence of valuation caps. -/
def fixedPrimeStatement : Prop :=
  ∀ (r p : ℕ) (b : Fin r → ℤ) (w : ℕ → Fin r → Phase) (l : ℕ → ℕ),
    p.Prime → (∀ i, Tendsto (fun k ↦ w k i p) atTop (𝓝 (1 : Circle))) →
    Tendsto (fun k ↦ localDifference p (l k) b (w k)) atTop (𝓝 0)

/-- Equation (small) on any sequence of real scales tending to infinity. -/
def independenceStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → Phase)
    (conjugate : Fin r → Bool), Function.Injective b → Tendsto X atTop atTop →
    (∀ k i (p : ℕ), p.Prime → cutoff (X k) < (p : ℝ) → w k i p = 1) →
    (∀ i, Phase.PrimeConvergence (fun k ↦ w k i)) →
    Tendsto (fun k ↦
      dyadicMean (X k) (fun n ↦ ∏ i, observation b (w k) conjugate i n) -
        ∏ i, dyadicMean (X k) (observation b (w k) conjugate i)) atTop (𝓝 0)

/-- Equation (small) for rows indexed directly by a real scale. -/
def independenceAtTopStatement : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (w : ℝ → Fin r → Phase)
    (conjugate : Fin r → Bool), Function.Injective b →
    (∀ X i (p : ℕ), p.Prime → cutoff X < (p : ℝ) → w X i p = 1) →
    (∀ i (p : ℕ), p.Prime → Tendsto (fun X ↦ w X i p) atTop (𝓝 (1 : Circle))) →
    Tendsto (fun X ↦
      dyadicMean X (fun n ↦ ∏ i, observation b (w X) conjugate i n) -
        ∏ i, dyadicMean X (observation b (w X) conjugate i)) atTop (𝓝 0)

end

end ComplexShiftLimits.Companion.SmallPrimeComparisonSpec
