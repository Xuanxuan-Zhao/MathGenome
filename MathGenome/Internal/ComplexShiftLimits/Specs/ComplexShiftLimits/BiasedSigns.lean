import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpRealization
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.SharedSignLaw

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.BiasedSignsSpec

noncomputable section

/-- The parameter is the probability of the sign −1. -/
def signLaw (a : unitInterval) : ProbabilityMeasure Circle :=
  ⟨bernoulliMeasure (-1) 1 a, inferInstance⟩

/-- Use a single Haar phase, independent of the entire iid sign path. -/
def sharedSignLaw (a : unitInterval) : ShiftSpec.ProcessLaw Circle :=
  ShiftLimits.StructureSpec.representedLaw
    (ShiftLimits.SharedSignLawSpec.constantPhaseLaw ShiftLimits.ProcessSpec.circleHaar)
    (signLaw a)

def signChangeRate (a : unitInterval) : NNReal :=
  Real.toNNReal (-Real.log (1 - 2 * (a : ℝ)) / 2)

def phasePoint (z : Circle) : ProbabilityMeasure Circle :=
  ⟨Measure.dirac z, inferInstance⟩

def halfBias : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

def trivialCharacter : ResidueSpec.ModelCharacter :=
  ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

def reflectBias (a : unitInterval) : unitInterval :=
  ⟨1 - (a : ℝ), ⟨sub_nonneg.mpr a.2.2, sub_le_self _ a.2.1⟩⟩

def poissonSignStatement : Prop :=
  ∀ a : unitInterval, (a : ℝ) < 1 / 2 →
    (signChangeRate a : ℝ) = -Real.log (1 - 2 * (a : ℝ)) / 2 ∧
    JumpRealizationSpec.compoundPoisson (signChangeRate a) (phasePoint (-1)) = signLaw a ∧
    ShiftLimits.MomentsSpec.fourierMoment
      (JumpRealizationSpec.compoundPoisson (signChangeRate a) (phasePoint (-1))) 1 =
        ((1 - 2 * (a : ℝ) : ℝ) : ℂ)

def rotatedSignStatement : Prop :=
  ∀ a : unitInterval, NoiseSpec.rotateLaw (-1) (signLaw (reflectBias a)) = signLaw a

def fairSignModelStatement : Prop :=
  PhaseModelSpec.phaseModelLaw (.moving 2 trivialCharacter 1 1 0 (phasePoint 1)) =
    sharedSignLaw halfBias

def biasedSignsStatement : Prop :=
  ∀ a : unitInterval, ∃ (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive),
    StrictMono N ∧ ShiftSpec.IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) N (sharedSignLaw a)

def biasedSignsComplexStatement : Prop :=
  ∀ a : unitInterval, ∃ (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive),
    StrictMono N ∧ ShiftSpec.IsOrdinaryShiftLimitAlong (fun n => (f (n : ℕ) : ℂ)) N
      ((sharedSignLaw a).map (fun x h => (x h : ℂ)))

end
end ComplexShiftLimits.BiasedSignsSpec
