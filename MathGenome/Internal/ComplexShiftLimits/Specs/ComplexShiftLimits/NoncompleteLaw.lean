import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralRadius
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoncompleteRealization

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.NoncompleteLawSpec

open ShiftSpec PowerCorrectionSpec PhaseModelSpec GeneralModulusSpec
open Classical

/-- A nonzero limit retains the canonical prime data of the original function.
The real centre converges on the original cutoffs, while the phase and the
observations can be represented on a common further subsequence. -/
def necessityStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    IsMultiplicative f → IsOrdinaryShiftLimitAlong f N μ → μ ≠ BadPrimesSpec.zeroLaw →
    ∃ (d : PowerCorrectionModelData) (s : ℕ → ℕ),
      f 1 = 1 ∧ d.bad = badPrimes f ∧ d.logWeight = canonicalLogWeight f ∧
      d.correction = canonicalCorrection f ∧ StrictMono s ∧ IsAdmissiblePowerCorrectionModel d ∧
      Tendsto (fun j => correctionCentre d.logWeight (N j)) atTop (𝓝 d.drift) ∧
      IsMarkedShiftLimitAlong (fun _ => (canonicalPhase f).circleExtend)
        (N ∘ s) (phaseModelMarkedLaw d.phase) ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) (N ∘ s) (powerCorrectionMarkedLaw d) ∧
      μ = powerCorrectionLaw d ∧
      match d.phase with
      | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N (s j))) atTop (𝓝 η)
      | .haar | .moving .. => True

/-- Any admissible model is realized by one multiplicative function and one
completely multiplicative phase along the same cutoffs, including both marks.
The original phase on bad primes reappears in the canonical correction. -/
def sufficiencyStatement : Prop :=
  ∀ d : PowerCorrectionModelData, IsAdmissiblePowerCorrectionModel d →
    ∃ (g : Phase) (N : ℕ → Positive),
      Tendsto (fun j => correctionCentre d.logWeight (N j)) atTop (𝓝 d.drift) ∧
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw d.phase) ∧
      (match d.phase with
       | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)
       | .haar | .moving .. => True) ∧
      let f := fromCorrection d.correction d.logWeight g
      f 1 = 1 ∧ IsMultiplicative f ∧ badPrimes f = d.bad ∧
      (∀ (p : Nat.Primes) (ν : ℕ),
        f (⟨p.val, p.property.pos⟩ ^ ν) =
          d.correction p ν * radialPhasePower d.logWeight g p ν) ∧
      canonicalLogWeight f = d.logWeight ∧
      (∀ p : Nat.Primes, canonicalPhase f p.val = if p ∈ d.bad then 1 else g p.val) ∧
      (∀ (p : Nat.Primes) (ν : ℕ), canonicalCorrection f p ν =
        d.correction p ν * (if p ∈ d.bad then (g p.val : ℂ)^ν else 1)) ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) N (powerCorrectionMarkedLaw d) ∧
      IsOrdinaryShiftLimitAlong f N (powerCorrectionLaw d) ∧
      powerCorrectionLaw d ≠ BadPrimesSpec.zeroLaw

/-- For every allowed model the live probability is the strictly positive
Euler product from the prime-power table. -/
def liveProbabilityStatement : Prop :=
  ∀ d : PowerCorrectionModelData, IsAdmissiblePowerCorrectionModel d →
    0 < correctionDensity d.correction ∧ ∀ h : ℤ,
      (powerCorrectionLaw d : Measure (Path ℂ)).real {x | x h ≠ 0} =
        correctionDensity d.correction

end ComplexShiftLimits.NoncompleteLawSpec
