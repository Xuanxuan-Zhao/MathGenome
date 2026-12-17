import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoncompleteLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralPrediction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralFull

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.NoncompleteSpec

open ShiftSpec PowerCorrectionSpec PhaseModelSpec GeneralPredictionSpec

/-- The system conclusions use the live Euler product of the same model as
the arithmetic classification. -/
def ModelConclusions (d : PowerCorrectionModelData) : Prop :=
  0 < correctionDensity d.correction ∧
  (∀ h : ℤ, (powerCorrectionLaw d : Measure (Path ℂ)).real {x | x h ≠ 0} =
    correctionDensity d.correction) ∧
  match d.phase with
  | .haar => HaarConclusions d
  | .fixed r χ w t η => RootedConclusions d r χ w (.fixed t η) LiveKernelSpec.pointOne
  | .moving r χ w k β ρ => RootedConclusions d r χ w (.moving k β) ρ

/-- For a prescribed function and cutoffs, identify its observed limit and
retain the canonical arithmetic data, with both marked limits on one
further subsequence. The real drift converges on the original cutoffs. -/
def ordinaryLimitStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    IsMultiplicative f → IsOrdinaryShiftLimitAlong f N μ →
    (μ = BadPrimesSpec.zeroLaw ∧ GeneralPredictionSpec.Zero) ∨
    ∃ (d : PowerCorrectionModelData) (s : ℕ → ℕ),
      f 1 = 1 ∧ d.bad = badPrimes f ∧ d.logWeight = canonicalLogWeight f ∧
      d.correction = canonicalCorrection f ∧ StrictMono s ∧ IsAdmissiblePowerCorrectionModel d ∧
      Tendsto (fun j => correctionCentre d.logWeight (N j)) atTop (𝓝 d.drift) ∧
      IsMarkedShiftLimitAlong (fun _ => (canonicalPhase f).circleExtend)
        (N ∘ s) (phaseModelMarkedLaw d.phase) ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) (N ∘ s) (powerCorrectionMarkedLaw d) ∧
      μ = powerCorrectionLaw d ∧ μ ≠ BadPrimesSpec.zeroLaw ∧
      (match d.phase with
       | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N (s j))) atTop (𝓝 η)
       | .haar | .moving .. => True) ∧
      ModelConclusions d

/-- Every admissible model has a single-function realization, including the
marked phase, the prescribed prime-power values and their canonical data. -/
def realizationStatement : Prop := NoncompleteLawSpec.sufficiencyStatement

def modelConclusionsStatement : Prop :=
  ∀ d : PowerCorrectionModelData, IsAdmissiblePowerCorrectionModel d → ModelConclusions d

/-- The admissible list is exactly the set of nonzero finite ordinary laws
as the multiplicative function and cutoff sequence vary. -/
def classificationStatement : Prop :=
  ∀ μ : ProcessLaw ℂ,
    (μ ≠ BadPrimesSpec.zeroLaw ∧ ∃ (f : Positive → ℂ) (N : ℕ → Positive),
      IsMultiplicative f ∧ IsOrdinaryShiftLimitAlong f N μ) ↔
    ∃ d : PowerCorrectionModelData, IsAdmissiblePowerCorrectionModel d ∧ μ = powerCorrectionLaw d

def fullErgodicStatement : Prop := GeneralFullSpec.fullErgodicStatement

end ComplexShiftLimits.NoncompleteSpec
