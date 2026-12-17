import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskComparison
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskPrediction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RadialSeries

open MeasureTheory ProbabilityTheory
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

namespace ComplexShiftLimits.GeneralPredictionSpec

open AbstractMaskSpec EntropySpec ErgodicComponents.Specs MaskAdmissibilitySpec
  MaskNecessitySpec MaskPredictionSpec PhaseModelSpec PowerCorrectionSpec ResidueSpec ShiftSpec
open scoped ENNReal

noncomputable section

/-- Unit part, extended by one at zero. -/
def unitPart (c : ℂ) : Circle :=
  if hc : c = 0 then 1 else
    ⟨c / (‖c‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hc))⟩

def HasRadius (d : PowerCorrectionModelData) (M : ResidueMask) : Prop :=
  ∀ z, (M.radius z : ℝ) =
    Real.exp d.drift * ‖residueCorrection d.correction z‖ *
      RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) z

def HasSignal (d : PowerCorrectionModelData) (M : ResidueMask)
    (r : Positive) (χ : ModelCharacter) (w : Phase) : Prop :=
  ∀ z, ∀ hz : 0 < M.radius z,
    M.livePhase ⟨z, hz⟩ = localFactor χ w z * unitPart (residueCorrection d.correction z) ^ (r : ℕ)

def AtomDichotomy (ν : ProcessLaw ℂ) : Prop :=
  ∀ {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
    (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ],
    GeneratesInvariant (ν : Measure (Path ℂ)) shift v →
    Disintegrates (ν : Measure (Path ℂ)) v id κ →
    (hasAtomValue shift (componentDistributionValue ν v κ) ↔ Ergodic shift (ν : Measure (Path ℂ)))

def HaarConclusions (d : PowerCorrectionModelData) : Prop :=
  ∃ M : ResidueMask, HasRadius d M ∧
    Conclusions ((haarMaskJointLaw M).map haarPath) (haarK M) (powerCorrectionLaw d) ∧
    processEntropy (powerCorrectionLaw d) = ⊤ ∧
    Ergodic shift (powerCorrectionLaw d : Measure (Path ℂ)) ∧
    GeneratesInvariant (powerCorrectionLaw d : Measure (Path ℂ)) shift (fun _ => ()) ∧
    AtomDichotomy (powerCorrectionLaw d)

def RootedConclusions (d : PowerCorrectionModelData) (r : Positive) (χ : ModelCharacter)
    (w : Phase) (u : TopLawSpec.PhaseModel) (ρ : ProbabilityMeasure Circle) : Prop :=
  ∃ (M : ResidueMask) (noise : MaskNoise), noise.val = ρ ∧ HasRadius d M ∧ HasSignal d M r χ w ∧
    let top := classifiedTop u
    let joint := maskJointLaw M r noise u.degree top
    let ν := powerCorrectionLaw d
    Conclusions (joint.map (rootedPath ∘ Prod.snd)) (rootedK M r noise) ν ∧
    processEntropy ν = ENNReal.ofReal (correctionDensity d.correction) *
      (ENNReal.ofReal (Real.logb 2 (r : ℕ)) + atomicEntropy ρ) ∧
    (Ergodic shift (ν : Measure (Path ℂ)) ↔ ∃ η : Circle, u = .fixed 0 η) ∧
    AtomDichotomy ν ∧
    ∃ f : Path ℂ → Circle, Measurable f ∧
      (∀ᵐ p ∂(joint : Measure (Circle × (MaskBackground × Path ℂ))), f p.2.2 = p.1 ^ (maskLeadingSet u.degree M M).ncard) ∧
      GeneratesInvariant (ν : Measure (Path ℂ)) shift f

def Prediction : Prop :=
  ∀ d : PowerCorrectionModelData, IsAdmissiblePowerCorrectionModel d →
    match d.phase with
    | .haar => HaarConclusions d
    | .fixed r χ w t η => RootedConclusions d r χ w (.fixed t η) LiveKernelSpec.pointOne
    | .moving r χ w k β ρ => RootedConclusions d r χ w (.moving k β) ρ

def zeroLaw : ProcessLaw ℂ :=
  ⟨Measure.dirac (fun _ : ℤ => (0 : ℂ)), inferInstance⟩

def Zero : Prop :=
  let joint : ProcessLaw (Unit × ℂ) := ⟨Measure.dirac (fun _ : ℤ => ((), (0 : ℂ))), inferInstance⟩
  let K : Path (Unit × ℂ) → Path (ProbabilityMeasure ℂ) :=
    fun _ _ => ⟨Measure.dirac 0, inferInstance⟩
  Conclusions joint K zeroLaw ∧ processEntropy zeroLaw = 0 ∧
    Ergodic shift (zeroLaw : Measure (Path ℂ)) ∧
    GeneratesInvariant (zeroLaw : Measure (Path ℂ)) shift (fun _ => ()) ∧ AtomDichotomy zeroLaw

end
end ComplexShiftLimits.GeneralPredictionSpec
