import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralModulus
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.NoncompleteRealizationSpec

open ShiftSpec ResidueSpec PowerCorrectionSpec PhaseModelSpec GeneralModulusSpec

noncomputable section
open Classical

/-- Realize the model along a subsequence of any cutoffs witnessing the required
centre limits, keeping the phase path and both actual sampling marks. -/
def realizationStatement : Prop :=
  ∀ (d : PowerCorrectionModelData) (N : ℕ → Positive),
    IsAdmissiblePowerCorrectionModel d →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => correctionCentre d.logWeight (N j)) atTop (𝓝 d.drift) →
    (match d.phase with
      | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)
      | .haar | .moving .. => True) →
    ∃ (g : Phase) (s : ℕ → ℕ), StrictMono s ∧
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) (N ∘ s)
        (phaseModelMarkedLaw d.phase) ∧
      let f := fromCorrection d.correction d.logWeight g
      f 1 = 1 ∧ IsMultiplicative f ∧ badPrimes f = d.bad ∧
      (∀ (p : Nat.Primes) (ν : ℕ),
        f (⟨p.val, p.property.pos⟩ ^ ν) =
          d.correction p ν * radialPhasePower d.logWeight g p ν) ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) (N ∘ s) (powerCorrectionMarkedLaw d)

/-- Normalizing the phase at bad primes transfers the removed phase to the
correction, both in the arithmetic function and in the residue multiplier. -/
def normalizeBadPrimesStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable) (a : Nat.Primes → ℝ) (g : Phase),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∃ g₀ : Phase,
      (∀ p : Nat.Primes, g₀ p.val = if p ∈ B then 1 else g p.val) ∧
      let T : PrimePowerTable := fun p ν => if p ∈ B then (g p.val : ℂ)^ν else 1
      let J₀ : PrimePowerTable := fun p ν => J p ν * T p ν
      IsPowerCorrection B J₀ ∧
      fromCorrection J₀ a g₀ = fromCorrection J a g ∧
      (∀ᵐ z ∂residueHaar, ∀ h : ℤ,
        residueCorrection J₀ (translate h z) =
          residueCorrection J (translate h z) * residueCorrection T (translate h z) ∧
        ‖residueCorrection T (translate h z)‖ = 1)

end
end ComplexShiftLimits.NoncompleteRealizationSpec
