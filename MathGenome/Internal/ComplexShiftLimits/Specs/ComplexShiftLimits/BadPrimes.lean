import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.BadPrimesSpec

open ShiftSpec

noncomputable section

/-- The reciprocal weights are summed over the primes where the function vanishes. -/
def DivergentBadPrimes (f : Positive → ℂ) : Prop :=
  ¬ Summable (fun p : Nat.Primes => if f ⟨p.val, p.property.pos⟩ = 0 then (p.val : ℝ)⁻¹ else 0)

/-- Probability that at least one site in the window is nonzero, with the
ordinary shift convention also at nonpositive arguments. -/
def windowSupportMass (f : Positive → ℂ) (H : Finset ℤ) (N : Positive) : ℝ :=
  (uniformPrefix N : Measure ℕ).real
    {n | ∃ h ∈ H, extend f ((n : ℤ) + h) ≠ 0}

def zeroLaw : ProcessLaw ℂ := ⟨Measure.dirac (0 : Path ℂ), inferInstance⟩

def finiteSupportBound : Prop :=
  ∀ (f : Positive → ℂ), IsMultiplicative f →
    ∀ B : Finset Nat.Primes, (∀ p ∈ B, f ⟨p.val, p.property.pos⟩ = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in (atTop : Filter Positive),
        windowSupportMass f {0} N ≤
          (∏ p ∈ B, (1 - (p.val : ℝ)⁻¹ + ((p.val : ℝ)^2)⁻¹)) + ε

def finiteSupportBoundComplete : Prop :=
  ∀ (f : Positive → ℂ), IsCompletelyMultiplicative f →
    ∀ B : Finset Nat.Primes, (∀ p ∈ B, f ⟨p.val, p.property.pos⟩ = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in (atTop : Filter Positive),
        windowSupportMass f {0} N ≤ (∏ p ∈ B, (1 - (p.val : ℝ)⁻¹)) + ε

def vanishingWindowSupport : Prop :=
  ∀ (f : Positive → ℂ), IsMultiplicative f → DivergentBadPrimes f →
    ∀ H : Finset ℤ, Tendsto (windowSupportMass f H) atTop (𝓝 0)

def fullZeroLimit : Prop :=
  ∀ (f : Positive → ℂ), IsMultiplicative f → DivergentBadPrimes f →
    IsFullShiftLimit (extend f) zeroLaw

def identicallyZeroLimit : Prop :=
  (∀ H : Finset ℤ, Tendsto (windowSupportMass (fun _ => 0) H) atTop (𝓝 0)) ∧
    IsFullShiftLimit (extend (fun _ => 0)) zeroLaw

end
end ComplexShiftLimits.BadPrimesSpec
