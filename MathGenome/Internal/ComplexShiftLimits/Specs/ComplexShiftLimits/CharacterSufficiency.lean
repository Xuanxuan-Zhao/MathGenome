import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FullLattice
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactVectors
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralRadius
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling

open Filter MeasureTheory Module
open scoped Topology

namespace ComplexShiftLimits.CharacterSufficiencySpec

open ShiftSpec JointTestSpec NoiseSpec LatticeSpec LatticeKernelSpec
open ResidueSpec ResidueSamplingSpec ExactVectorSpec PowerCorrectionSpec

noncomputable section

/-- The law of the actual residue, position and phase word. The projection in
the chosen basis is a residue word and each site is sampled with its own Haar tag. -/
def characterLiftLaw {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (W : ProfiniteInt → Path (Torus m)) : MarkedLaw (Torus s) :=
  ProbabilityMeasure.map (⟨(residuePositionLaw : Measure _).prod
    (ShiftLimits.ProcessSpec.iid (torusKernelHaar B) : Measure _), inferInstance⟩ :
      ProbabilityMeasure ((ProfiniteInt × ℝ) × Path (torusKernel B)))
    (fun p => (p.1.1, p.1.2, fun h => torusSection B (W p.1.1 h) * (p.2 h : Torus s)))

abbrev characterLiftLawType := type_of% @characterLiftLaw

/-- Every basis of the fixed exact lattice gives the full marked limit.
The formula uses arbitrary choices of the exact factorizations for that basis. -/
def characterPhaseSufficiencyStatement : Prop :=
  ∀ {s m : ℕ} (g : Fin s → Phase) {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L),
    (∀ v, v ∈ L ↔ HasExactCharacterCentre (phaseCharacter g v)) →
    (∀ v, HasExactCharacterCentre (phaseCharacter g v) ∨
      StronglyAperiodicPhase (phaseCharacter g v)) →
    ∀ (χ : Fin m → ModelCharacter) (w : Fin m → Phase) (η : Fin m → Circle),
      (∀ i, phaseCharacter g (B i : ExponentVector s) = characterStar (χ i) * w i) →
      (∀ i, AdmissiblePhase (w i)) →
      (∀ i, Tendsto (fun N : Positive => centreRotation (w i) N.val) atTop (𝓝 (η i))) →
      Tendsto (markedEmpiricalLaw (jointRow (fun i n => g i n.val))) atTop
        (𝓝 (characterLiftLaw B (fun z h i => exactResidueWord (χ i) (w i) (η i) z h)))

/-- The full limit after restoring all complex coordinates, including those
whose modulus word tends to zero, exists and is ergodic. -/
def characterSufficiencyStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ),
    (∀ j, IsMultiplicative (f j)) →
    FullModulusWords f → JointPrimeCharacterTests f →
    ∃ μ : ProcessLaw (Fin s → ℂ), IsFullShiftLimit (jointRow f) μ ∧
      Ergodic ShiftSpec.shift (μ : Measure (Path (Fin s → ℂ)))

end
end ComplexShiftLimits.CharacterSufficiencySpec
