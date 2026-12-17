import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open MeasureTheory

namespace ComplexShiftLimits.ComplexModelSpec

noncomputable section

/-- Parameters for the complex model. A finite radial centre is present
in each of the three nonzero branches. -/
inductive ComplexModelData where
  | zero
  | nonzero (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
      (ℓ : ℝ) (phase : PhaseModelSpec.PhaseModelData)

/-- Along a single sequence of cutoffs, record both the radial drift and
the full rotation in the fixed-frequency branch. -/
def complexCentrePair (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (w : ShiftSpec.Phase) (t : ℝ) (N : ShiftSpec.Positive) : ℝ × Circle :=
  (RadialSpec.radialCentre B a N, PhaseModelSpec.fixedPhaseCentre w t N)

def complexPhaseParameters (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ℓ : ℝ) : PhaseModelSpec.PhaseModelData → Prop
  | .haar =>
      ℓ ∈ ShiftSpec.cutoffClusterSet (fun N => RadialSpec.radialCentre B a N)
  | .fixed _ _ w t η =>
      ResidueSpec.AdmissiblePhase w ∧
        (ℓ, η) ∈ ShiftSpec.cutoffClusterSet (complexCentrePair B a w t) ∧
        (∀ p ∈ B, w p.val = 1)
  | .moving _ _ w _ _ ρ =>
      (ResidueSpec.AdmissiblePhase w ∧
        ρ ∈ NoiseSpec.circleNoise ∧ NoiseSpec.stabilizer ρ = {1}) ∧
        ℓ ∈ ShiftSpec.cutoffClusterSet (fun N => RadialSpec.radialCentre B a N) ∧
        (∀ p ∈ B, w p.val = 1)

def IsAdmissibleComplexModel : ComplexModelData → Prop
  | .zero => True
  | .nonzero B a ℓ phase => RadialSpec.AdmissibleRadial B a ∧ complexPhaseParameters B a ℓ phase

/-- Use the residue from the phase sample to evaluate every translated radius. -/
def complexWord (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ℓ : ℝ) (z : ResidueSpec.ProfiniteInt) (y : ShiftSpec.Path Circle) : ShiftSpec.Path ℂ :=
  fun h => ((Real.exp ℓ * RadialSpec.radialRadiusPath B a z h : ℝ) : ℂ) * (y h : ℂ)

/-- Apply the radial factor while retaining the phase sample's two marks. -/
def complexMarkedWord (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ℓ : ℝ) (x : PhaseModelSpec.MarkedPhaseSample) :
    ResidueSpec.ProfiniteInt × ℝ × ShiftSpec.Path ℂ :=
  (x.1, x.2.1, complexWord B a ℓ x.1 x.2.2)

/-- The same radial transformation applies to any marked phase law. -/
def radialPhaseMarkedLaw (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ℓ : ℝ) (μ : ShiftSpec.MarkedLaw Circle) : ShiftSpec.MarkedLaw ℂ :=
  μ.map (complexMarkedWord B a ℓ)

def zeroComplexLaw : ShiftSpec.ProcessLaw ℂ :=
  ⟨Measure.dirac (0 : ShiftSpec.Path ℂ), inferInstance⟩

/-- The observed law is defined for raw parameters, before imposing the
summability, cluster, and normalization conditions. -/
def complexModelLaw : ComplexModelData → ShiftSpec.ProcessLaw ℂ
  | .zero => zeroComplexLaw
  | .nonzero B a ℓ phase =>
      (radialPhaseMarkedLaw B a ℓ (PhaseModelSpec.phaseModelMarkedLaw phase)).map (fun x => x.2.2)

def measurableComplexMarkedWordStatement : Prop :=
  ∀ B a ℓ, Measurable (complexMarkedWord B a ℓ)

def radialPhaseMarkedLawMarksStatement : Prop :=
  ∀ B a ℓ μ, (radialPhaseMarkedLaw B a ℓ μ).map (fun x => (x.1, x.2.1)) =
    μ.map (fun x => (x.1, x.2.1))

def complexPhaseParametersAdmissibleStatement : Prop :=
  ∀ B a ℓ phase, complexPhaseParameters B a ℓ phase →
    PhaseModelSpec.IsAdmissiblePhaseModel phase

def complexWordNormStatement : Prop :=
  ∀ B a ℓ z y h, ‖complexWord B a ℓ z y h‖ =
    Real.exp ℓ * RadialSpec.radialRadiusPath B a z h

def complexWordNeZeroIffStatement : Prop :=
  ∀ B a ℓ z y h, complexWord B a ℓ z y h ≠ 0 ↔
    ResidueSpec.translate h z ∈ RadialSpec.radialLiveSet B

abbrev ComplexModelDataType := type_of% ComplexModelData
abbrev complexModelDataValue : Type := ComplexModelData
abbrev complexCentrePairType := type_of% @complexCentrePair
abbrev complexPhaseParametersType := type_of% @complexPhaseParameters
abbrev IsAdmissibleComplexModelType := type_of% @IsAdmissibleComplexModel
abbrev complexWordType := type_of% @complexWord
abbrev complexMarkedWordType := type_of% @complexMarkedWord
abbrev radialPhaseMarkedLawType := type_of% @radialPhaseMarkedLaw
abbrev zeroComplexLawType := type_of% @zeroComplexLaw
abbrev complexModelLawType := type_of% @complexModelLaw

end
end ComplexShiftLimits.ComplexModelSpec
