import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace ComplexShiftLimits.EulerDistanceSpec

noncomputable section

def sigma (x : ℝ) : ℝ := 1 + (Real.log x)⁻¹

def primeWeight (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s)

def twistedValue (v : ShiftSpec.Phase) (t : ℝ) (n : ℕ) : ℂ :=
  (↑(v n) : ℂ) / (↑(ShiftSpec.twist t n) : ℂ)

/-- The Dirichlet series over positive integers, with the twist expressed
using the same circle phase as in the prime distance. -/
def phaseSeries (v : ShiftSpec.Phase) (s t : ℝ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else twistedValue v t n * (primeWeight s n : ℂ)

def primeDefect (v : ShiftSpec.Phase) (s t : ℝ) (p : Nat.Primes) : ℝ :=
  (1 - (twistedValue v t p).re) * primeWeight s p

def logarithmicEulerEstimateStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ), 3 ≤ x → ∀ (v : ShiftSpec.Phase) (t : ℝ),
    phaseSeries v (sigma x) t ≠ 0 ∧
    Summable (primeDefect v (sigma x) t) ∧
    |Real.log ((riemannZeta (sigma x : ℂ)).re / ‖phaseSeries v (sigma x) t‖) -
      (∑' p : Nat.Primes, primeDefect v (sigma x) t p)| ≤ C

def zetaComparisonStatement : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, 3 ≤ x →
    Real.log x ≤ (riemannZeta (sigma x : ℂ)).re ∧
    (riemannZeta (sigma x : ℂ)).re ≤ b * Real.log x

def primeTailStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
    (∑' p : Nat.Primes, if x < ((p : ℕ) : ℝ) then primeWeight (sigma x) p else 0) ≤ C

/-- Both implications are uniform in the cutoff, the phase, and the frequency.
The lower-bound constant may depend on the distance bound, and conversely. -/
def distanceSeriesComparisonStatement : Prop :=
  (∀ D : ℝ, 0 ≤ D → ∃ c : ℝ, 0 < c ∧
    ∀ x : ℝ, 3 ≤ x → ∀ (v : ShiftSpec.Phase) (t : ℝ),
      ShiftSpec.delta ⌊x⌋₊ v (ShiftSpec.twist t) ≤ D →
      c * Real.log x ≤ ‖phaseSeries v (sigma x) t‖) ∧
  (∀ c : ℝ, 0 < c → ∃ D : ℝ, 0 ≤ D ∧
    ∀ x : ℝ, 3 ≤ x → ∀ (v : ShiftSpec.Phase) (t : ℝ),
      c * Real.log x ≤ ‖phaseSeries v (sigma x) t‖ →
      ShiftSpec.delta ⌊x⌋₊ v (ShiftSpec.twist t) ≤ D)

end
end ComplexShiftLimits.EulerDistanceSpec
