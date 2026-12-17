import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCorrection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel

open MeasureTheory

namespace ComplexShiftLimits.JointMaskedSpec

noncomputable section

open ShiftSpec (Positive Path MarkedLaw ProcessLaw cutoffClusterSet)
open ResidueSpec (ProfiniteInt translate)
open PowerCorrectionSpec (PrimePowerTable IsPowerCorrection correctionCentre correctionMultiplier)
open JointModelSpec (JointModelData JointLowerAngles jointFixedCentre IsAdmissibleJointModel
  jointModelMarkedLaw jointSignalWord jointNoiseLaw)
open NoiseSpec (Torus)
open LatticeKernelSpec (torusSection torusKernelHaar)
open LatticeSpec (torusKernel)

/-- Radial and prime-power data of a retained coordinate. -/
structure JointMaskCoordinate where
  bad : Set Nat.Primes
  logWeight : Nat.Primes → ℝ
  correction : PrimePowerTable
  drift : ℝ

def IsAdmissibleJointMaskCoordinate (d : JointMaskCoordinate) : Prop :=
  Summable (fun p : d.bad => 1 / (p.val.val : ℝ)) ∧
  Summable (fun p : {p : Nat.Primes // p ∉ d.bad} =>
    min 1 ((d.logWeight p.val)^2) / (p.val.val : ℝ)) ∧
  (∀ p ∈ d.bad, d.logWeight p = 0) ∧ IsPowerCorrection d.bad d.correction

/-- Impose this on each retained coordinate required to be completely multiplicative. -/
def IsCompletePowerCorrection (J : PrimePowerTable) : Prop :=
  ∀ (p : Nat.Primes) (ν : ℕ), J p ν = (J p 1)^ν

/-- The index set consists of the coordinates left after discarding zero words. -/
structure JointMaskedModelData (s b l : ℕ) where
  phase : JointModelData s b l
  coordinate : Fin s → JointMaskCoordinate

variable {s b l : ℕ}

def jointMaskedCentre (d : JointMaskedModelData s b l) (N : Positive) :
    (Fin s → ℝ) × Torus b :=
  (fun j => correctionCentre (d.coordinate j).logWeight N, jointFixedCentre d.phase N)

def IsAdmissibleJointMaskedModel (d : JointMaskedModelData s b l) : Prop :=
  (∀ j, IsAdmissibleJointMaskCoordinate (d.coordinate j)) ∧
  IsAdmissibleJointModel d.phase ∧
  ((fun j => (d.coordinate j).drift), d.phase.η) ∈ cutoffClusterSet (jointMaskedCentre d)

def IsAdmissibleCompleteJointMaskedModel (d : JointMaskedModelData s b l) : Prop :=
  IsAdmissibleJointMaskedModel d ∧
    ∀ j, IsCompletePowerCorrection (d.coordinate j).correction

def jointMaskedMultiplier (d : JointMaskedModelData s b l) (z : ProfiniteInt)
    (j : Fin s) : ℂ :=
  let a := d.coordinate j
  correctionMultiplier a.logWeight a.correction a.drift z

def jointMaskedRadius (d : JointMaskedModelData s b l) (z : ProfiniteInt) (j : Fin s) : ℝ :=
  ‖jointMaskedMultiplier d z j‖

/-- The unit part of a complex number, with value one at zero. -/
def unitPart (x : ℂ) : Circle :=
  Circle.exp (Complex.arg x)

def jointMaskedPhase (d : JointMaskedModelData s b l) (z : ProfiniteInt) : Torus s :=
  fun j => unitPart (jointMaskedMultiplier d z j)

def jointMaskedLive (d : JointMaskedModelData s b l) (z : ProfiniteInt) : Set (Fin s) :=
  {j | 0 < jointMaskedRadius d z j}

def jointMaskedLetter (d : JointMaskedModelData s b l) (z : ProfiniteInt)
    (y : Torus s) : Fin s → ℂ :=
  fun j => jointMaskedMultiplier d z j * (y j : ℂ)

def jointMaskedWord (d : JointMaskedModelData s b l) (z : ProfiniteInt)
    (Y : Path (Torus s)) : Path (Fin s → ℂ) :=
  fun h => jointMaskedLetter d (translate h z) (Y h)

def jointMaskedSample (d : JointMaskedModelData s b l)
    (x : ProfiniteInt × ℝ × Path (Torus s)) : ProfiniteInt × ℝ × Path (Fin s → ℂ) :=
  (x.1, x.2.1, jointMaskedWord d x.1 x.2.2)

def jointMaskedMarkedLaw (d : JointMaskedModelData s b l) : MarkedLaw (Fin s → ℂ) :=
  (jointModelMarkedLaw d.phase).map (jointMaskedSample d)

def jointMaskedLaw (d : JointMaskedModelData s b l) : ProcessLaw (Fin s → ℂ) :=
  (jointMaskedMarkedLaw d).map (fun x => x.2.2)

/-- The residue, shared position and lower angles specify the whole signal. -/
abbrev JointMaskedBackground (d : JointMaskedModelData s b l) :=
  ProfiniteInt × ℝ × JointLowerAngles d.phase

def jointMaskedSignal (d : JointMaskedModelData s b l) (x : JointMaskedBackground d) :
    Path (Torus (b + l)) :=
  jointSignalWord d.phase x.1 x.2.1 x.2.2

/-- One innovation vector and one independent Haar tag for the lift at a site. -/
abbrev JointMaskedSiteNoise (d : JointMaskedModelData s b l) :=
  Torus (b + l) × torusKernel d.phase.basis

def jointMaskedSiteNoiseLaw (d : JointMaskedModelData s b l) :
    ProbabilityMeasure (JointMaskedSiteNoise d) :=
  ⟨(jointNoiseLaw d.phase : Measure _).prod (torusKernelHaar d.phase.basis : Measure _),
    inferInstance⟩

def jointMaskedSiteSample (d : JointMaskedModelData s b l) (h : ℤ)
    (x : JointMaskedBackground d) (g : JointMaskedSiteNoise d) : Fin s → ℂ :=
  jointMaskedLetter d (translate h x.1)
    (torusSection d.phase.basis (jointMaskedSignal d x h * g.1) * (g.2 : Torus s))

/-- The conditional site law with radii included. -/
def jointMaskedSiteLaw (d : JointMaskedModelData s b l) (h : ℤ)
    (x : JointMaskedBackground d) : ProbabilityMeasure (Fin s → ℂ) :=
  (jointMaskedSiteNoiseLaw d).map (jointMaskedSiteSample d h x)

/-- The live phase law, represented in the ambient torus with one at erased coordinates. -/
def jointMaskedPhaseSiteLaw (d : JointMaskedModelData s b l) (h : ℤ)
    (x : JointMaskedBackground d) : ProbabilityMeasure (Torus s) :=
  (jointMaskedSiteLaw d h x).map (fun w j => unitPart (w j))

def unitPartMeasurableStatement : Prop := Measurable unitPart

def unitPartDecompositionStatement : Prop :=
  ∀ x : ℂ, (‖x‖ : ℂ) * (unitPart x : ℂ) = x

def jointMaskedLetterRadiusStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) z y j,
    ‖jointMaskedLetter d z y j‖ = jointMaskedRadius d z j

open Classical in
def jointMaskedLetterPhaseStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) z y j,
    unitPart (jointMaskedLetter d z y j) =
      if j ∈ jointMaskedLive d z then jointMaskedPhase d z j * y j else 1

def jointMaskedSampleMeasurableStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l), Measurable (jointMaskedSample d)

def jointMaskedMarkedLawMarksStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l),
    (jointMaskedMarkedLaw d).map (fun x => (x.1, x.2.1)) =
      (jointModelMarkedLaw d.phase).map (fun x => (x.1, x.2.1))

def jointMaskedSiteLawMeasurableStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) h,
    Measurable (fun x => (jointMaskedSiteLaw d h x : Measure (Fin s → ℂ)))

def jointMaskedPhaseSiteLawMeasurableStatement : Prop :=
  ∀ {s b l} (d : JointMaskedModelData s b l) h,
    Measurable (fun x => (jointMaskedPhaseSiteLaw d h x : Measure (Torus s)))

abbrev JointMaskCoordinateType := type_of% @JointMaskCoordinate
abbrev jointMaskCoordinateValue : Type := JointMaskCoordinate
abbrev IsAdmissibleJointMaskCoordinateType := type_of% @IsAdmissibleJointMaskCoordinate
abbrev IsCompletePowerCorrectionType := type_of% @IsCompletePowerCorrection
abbrev JointMaskedModelDataType := type_of% @JointMaskedModelData
abbrev jointMaskedModelDataValue : ℕ → ℕ → ℕ → Type := JointMaskedModelData
abbrev jointMaskedCentreType := type_of% @jointMaskedCentre
abbrev IsAdmissibleJointMaskedModelType := type_of% @IsAdmissibleJointMaskedModel
abbrev IsAdmissibleCompleteJointMaskedModelType := type_of% @IsAdmissibleCompleteJointMaskedModel
abbrev jointMaskedMultiplierType := type_of% @jointMaskedMultiplier
abbrev jointMaskedRadiusType := type_of% @jointMaskedRadius
abbrev unitPartType := type_of% @unitPart
abbrev jointMaskedPhaseType := type_of% @jointMaskedPhase
abbrev jointMaskedLiveType := type_of% @jointMaskedLive
abbrev jointMaskedLetterType := type_of% @jointMaskedLetter
abbrev jointMaskedWordType := type_of% @jointMaskedWord
abbrev jointMaskedSampleType := type_of% @jointMaskedSample
abbrev jointMaskedMarkedLawType := type_of% @jointMaskedMarkedLaw
abbrev jointMaskedLawType := type_of% @jointMaskedLaw
abbrev JointMaskedBackgroundType := type_of% @JointMaskedBackground
abbrev jointMaskedSignalType := type_of% @jointMaskedSignal
abbrev JointMaskedSiteNoiseType := type_of% @JointMaskedSiteNoise
abbrev jointMaskedSiteNoiseLawType := type_of% @jointMaskedSiteNoiseLaw
abbrev jointMaskedSiteSampleType := type_of% @jointMaskedSiteSample
abbrev jointMaskedSiteLawType := type_of% @jointMaskedSiteLaw
abbrev jointMaskedPhaseSiteLawType := type_of% @jointMaskedPhaseSiteLaw

end
end ComplexShiftLimits.JointMaskedSpec
