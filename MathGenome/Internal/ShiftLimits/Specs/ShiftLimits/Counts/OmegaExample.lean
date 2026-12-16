import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Thresholds
import Mathlib.Probability.CDF

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ShiftLimits.OmegaExampleSpec

open MarksSpec

noncomputable section

def logLog (N : ℕ+) : ℝ := Real.log (Real.log (N : ℝ))

def omegaMarks (N : ℕ+) (_ : ℕ) : MarkVector 1 :=
  WithLp.toLp 2 (fun _ => (Real.sqrt (logLog N))⁻¹)

def omegaCovariance : MarkCovariance 1 := Matrix.of (fun _ _ => 1)

def normalizedOmega (N : ℕ+) (n : ℕ) : ℝ :=
  ((distinctPrimeCount n : ℝ) - logLog N) / Real.sqrt (logLog N)

/-- The small marks have limiting covariance one, and recentering is negligible. -/
def omegaScalingStatement : Prop :=
  ∀ (N : ℕ → ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => maxPrimeMarkNorm (N j) (omegaMarks (N j))) atTop (𝓝 0) ∧
    (∀ i k, Tendsto (fun j => primeMarkSecondMoment (N j) (omegaMarks (N j)) i k)
      atTop (𝓝 (omegaCovariance i k))) ∧
    Tendsto (fun j => (reciprocalPrimeMass (primesUpTo (N j)) - logLog (N j)) /
      Real.sqrt (logLog (N j))) atTop (𝓝 0)

/-- The sites in H test for no large divisor and the sites in K test
the fluctuation. An out-of-range site can be declared false to discard that sample. -/
def omegaEvent (N : ℕ+) (H K : Finset ℤ) (x : K → ℝ)
    (outside : ℤ → ℤ → Prop) : Set ℕ :=
  {n | ∀ h : (H ∪ K : Finset ℤ), let m := (n : ℤ) + h
    if 1 ≤ m ∧ m ≤ ((N : ℕ) : ℤ) then
      ((h : ℤ) ∈ H → (largestPrimeFactor m.toNat : ℝ) ≤ Real.sqrt (N : ℝ)) ∧
      (∀ hk : (h : ℤ) ∈ K, normalizedOmega N m.toNat ≤ x ⟨h, hk⟩)
    else outside h m}

def omegaLimit (H K : Finset ℤ) (x : K → ℝ) : ℝ :=
  (1 - Real.log 2) ^ H.card * ∏ h : K, cdf (gaussianReal 0 1) (x h)

def omegaExampleStatement : Prop :=
  ∀ (N : ℕ → ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ (H K : Finset ℤ) (x : K → ℝ) (outside : ℕ → ℤ → ℤ → Prop),
      Tendsto (fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real
        (omegaEvent (N j) H K x (outside j))) atTop (𝓝 (omegaLimit H K x))

end

end ShiftLimits.OmegaExampleSpec
