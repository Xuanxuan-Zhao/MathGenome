import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Factorial.Basic

open scoped BigOperators

namespace ComplexShiftLimits.ProbeSpec

noncomputable section

/-- The masked phase harmonic `B_b` for signed nonzero `b`.
The same formula also gives a total extension to `b = 0`. -/
def phaseHarmonic (b : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (z / (‖z‖ : ℂ)) ^ b

/-- The frequency and periodic multiplier allowed at order `J` and cutoff `N`.
A multiplier on the positive integers of period `J!` extends to zero by
taking its value at `J!`. -/
def IsProbeTest (J N : ShiftSpec.Positive) (t : ℝ) (ψ : ℕ → ℂ) : Prop :=
  |t| ≤ ((N : ℕ) : ℝ) ^ (J : ℕ) ∧
    Function.Periodic ψ (Nat.factorial (J : ℕ)) ∧ ∀ n, ‖ψ n‖ ≤ 1

/-- The modulus of the mean on `1, …, N` against a single test. -/
def probeScore (b : ℤ) (f : ShiftSpec.Positive → ℂ) (N : ShiftSpec.Positive)
    (t : ℝ) (ψ : ℕ → ℂ) : ℝ :=
  ‖((N : ℕ) : ℂ)⁻¹ *
    ∑ k ∈ Finset.range (N : ℕ),
      phaseHarmonic b (f k.succPNat) * ψ (k + 1) *
        ((ShiftSpec.twist (-t)) (k + 1) : ℂ)‖

/-- The supremum in equation (probe) of the source. -/
def harmonicProbe (b : ℤ) (J : ShiftSpec.Positive) (f : ShiftSpec.Positive → ℂ)
    (N : ShiftSpec.Positive) : ℝ :=
  sSup {x | ∃ t ψ, IsProbeTest J N t ψ ∧ x = probeScore b f N t ψ}

def harmonicProbeMonotoneStatement : Prop :=
  ∀ (b : ℤ) (f : ShiftSpec.Positive → ℂ) (N : ShiftSpec.Positive),
    Monotone (fun J => harmonicProbe b J f N)

def harmonicProbeLeOneStatement : Prop :=
  ∀ (b : ℤ) (J : ShiftSpec.Positive) (f : ShiftSpec.Positive → ℂ) (N : ShiftSpec.Positive),
    harmonicProbe b J f N ≤ 1

abbrev phaseHarmonicType := type_of% @phaseHarmonic
abbrev IsProbeTestType := type_of% @IsProbeTest
abbrev probeScoreType := type_of% @probeScore
abbrev harmonicProbeType := type_of% @harmonicProbe

end
end ComplexShiftLimits.ProbeSpec
