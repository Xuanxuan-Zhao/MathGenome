import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralRadius

open Filter MeasureTheory
open scoped Topology
set_option synthInstance.maxSize 512

namespace ComplexShiftLimits.MaskedNecessitySpec

open ShiftSpec ResidueSpec NoiseSpec PowerCorrectionSpec GeneralModulusSpec
open JointMaskedSpec JointModelSpec

noncomputable section
open Classical

/-- Coordinates whose entire marginal word is different from the zero word. -/
abbrev Retained {s : ℕ} (X : ProcessLaw (Fin s → ℂ)) :=
  {j : Fin s // processMarginal j X ≠ BadPrimesSpec.zeroLaw}

/-- Insert the retained coordinates and fill the discarded coordinates with zero. -/
def restoreMaskedWord {s k : ℕ} {X : ProcessLaw (Fin s → ℂ)}
    (e : Fin k ≃ Retained X) (w : Path (Fin k → ℂ)) : Path (Fin s → ℂ) :=
  fun h j => if hj : j ∈ {i | processMarginal i X ≠ BadPrimesSpec.zeroLaw}
    then w h (e.symm ⟨j, hj⟩) else 0

/-- Necessity for joint masked limits, retaining the common arithmetic sampling
marks and all the correction, normalized modulus, and live observations. -/
def maskedNecessityStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ) (N : ℕ → Positive)
    (X : ProcessLaw (Fin s → ℂ)),
    (∀ j, IsMultiplicative (f j)) →
    IsOrdinaryShiftLimitAlong (fun n j => f j n) N X →
    ∃ (k b l : ℕ) (e : Fin k ≃ Retained X) (σ : ℕ → ℕ)
      (d : JointMaskedModelData k b l),
      StrictMono σ ∧ IsAdmissibleJointMaskedModel d ∧
      (∀ j : Fin k,
        let g := f (e j).val
        let a := d.coordinate j
        a.bad = badPrimes g ∧ a.logWeight = canonicalLogWeight g ∧
        a.correction = canonicalCorrection g ∧
        Tendsto (fun i => correctionCentre (canonicalLogWeight g) (N i))
          atTop (𝓝 a.drift) ∧
        (IsCompletelyMultiplicative g → IsCompletePowerCorrection a.correction) ∧
        Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
          ((n : ProfiniteInt), integerObservation g a.correction a.logWeight (N i) n))
          atTop (𝓝 (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)
            fun z => (z, residueObservation a.correction a.logWeight z)))) ∧
      Tendsto (fun i => jointMaskedCentre d (N (σ i))) atTop
        (𝓝 ((fun j => (d.coordinate j).drift), d.phase.η)) ∧
      IsMarkedShiftLimitAlong
        (fun _ => jointRow (fun j n => canonicalPhase (f (e j).val) (n : ℕ))) (N ∘ σ)
        (jointModelMarkedLaw d.phase) ∧
      Tendsto (fun i => (uniformPrefix (N (σ i))).map fun n : ℕ =>
        (((n : ProfiniteInt), (n : ℝ) / ((N (σ i) : ℕ) : ℝ),
          ShiftLimits.ProcessSpec.shiftedRow
            (jointRow (fun j m => canonicalPhase (f (e j).val) (m : ℕ))) n),
          fun j => integerObservation (f (e j).val) (d.coordinate j).correction
            (d.coordinate j).logWeight (N (σ i)) n))
        atTop (𝓝 ((jointModelMarkedLaw d.phase).map fun x =>
          (x, fun j => residueObservation (d.coordinate j).correction
            (d.coordinate j).logWeight x.1))) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow f) (N ∘ σ)
        ((jointMaskedMarkedLaw d).map fun x => (x.1, x.2.1, restoreMaskedWord e x.2.2)) ∧
      (jointMaskedLaw d).map (restoreMaskedWord e) = X

end
end ComplexShiftLimits.MaskedNecessitySpec
