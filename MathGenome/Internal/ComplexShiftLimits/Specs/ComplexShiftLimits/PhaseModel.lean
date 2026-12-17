import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.PhaseModelSpec

noncomputable section

/-- The model parameters before imposing the arithmetic and noise conditions. -/
inductive PhaseModelData where
  | haar
  | fixed (r : ShiftSpec.Positive) (χ : ResidueSpec.ModelCharacter)
      (w : ShiftSpec.Phase) (t : ℝ) (η : Circle)
  | moving (r : ShiftSpec.Positive) (χ : ResidueSpec.ModelCharacter)
      (w : ShiftSpec.Phase) (d : ShiftSpec.Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle)

/-- Zero denotes the independent Haar branch. -/
def phaseModelRootOrder : PhaseModelData → ℕ
  | .haar => 0
  | .fixed r .. => r
  | .moving r .. => r

/-- The complete rotation at a positive cutoff in the fixed-frequency branch. -/
def fixedPhaseCentre (w : ShiftSpec.Phase) (t : ℝ) (N : ShiftSpec.Positive) : Circle :=
  ResidueSpec.centreRotation w N * ShiftSpec.twist t N

/-- Exactly the parameter conditions in the circle model list. Primitivity of
the character and positivity of the degrees and root orders are in the types. -/
def IsAdmissiblePhaseModel : PhaseModelData → Prop
  | .haar => True
  | .fixed _ _ w t η =>
      ResidueSpec.AdmissiblePhase w ∧ η ∈ ShiftSpec.cutoffClusterSet (fixedPhaseCentre w t)
  | .moving _ _ w _ _ ρ =>
      ResidueSpec.AdmissiblePhase w ∧
        ρ ∈ NoiseSpec.circleNoise ∧ NoiseSpec.stabilizer ρ = {1}

abbrev PhasePath := ShiftSpec.Path Circle
abbrev MarkedPhaseSample := ResidueSpec.ProfiniteInt × ℝ × PhasePath

/-- The powered word evaluated with a single residue and two phase paths. -/
def poweredPhaseWord (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (z : ResidueSpec.ProfiniteInt) (P G : PhasePath) : PhasePath :=
  fun h => ResidueSpec.localFactorPath χ w z h * P h * G h

/-- The input law samples the residue, the joint position and phase, and the
iid noise independently. The output retains the residue and that same position. -/
def poweredPhaseMarkedLaw (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) :
    ShiftSpec.MarkedLaw Circle :=
  let μ : ProbabilityMeasure (ResidueSpec.ProfiniteInt × ((ℝ × PhasePath) × PhasePath)) :=
    ⟨ResidueSpec.residueHaar.prod ((ν : Measure _).prod
      (ShiftLimits.ProcessSpec.iid ρ : Measure PhasePath)), inferInstance⟩
  μ.map fun x => (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)

/-- Preserve the two marks while independently drawing roots conditional on the
powered word. -/
def liftMarkedPhase (r : ShiftSpec.Positive) (μ : ShiftSpec.MarkedLaw Circle) :
    ShiftSpec.MarkedLaw Circle :=
  let marks := Kernel.deterministic (fun x : MarkedPhaseSample => (x.1, x.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let roots := (NoiseSpec.rootProcessKernel r).comap
    (fun x : MarkedPhaseSample => x.2.2) (measurable_snd.comp measurable_snd)
  let attach := (marks ×ₖ roots).map
    (fun x : (ResidueSpec.ProfiniteInt × ℝ) × PhasePath => (x.1.1, x.1.2, x.2))
  have _hattach : IsMarkovKernel attach :=
    Kernel.IsMarkovKernel.map _ ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  ⟨attach ∘ₘ (μ : Measure MarkedPhaseSample), inferInstance⟩

/-- Haar observations are independent of both sampling marks. The fixed
branch uses point mass at one, and the moving branch uses the given noise. -/
def phaseModelMarkedLaw : PhaseModelData → ShiftSpec.MarkedLaw Circle
  | .haar =>
      ⟨ResidueSpec.residueHaar.prod
        ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
          (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar : Measure PhasePath)),
        inferInstance⟩
  | .fixed r χ w t η =>
      liftMarkedPhase r (poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η)
        ⟨Measure.dirac 1, inferInstance⟩)
  | .moving r χ w d β ρ =>
      liftMarkedPhase r (poweredPhaseMarkedLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ)

/-- Forget just the sampling marks. -/
def phaseModelLaw (a : PhaseModelData) : ShiftSpec.ProcessLaw Circle :=
  (phaseModelMarkedLaw a).map (fun x => x.2.2)

def measurablePoweredPhaseSampleStatement : Prop :=
  ∀ χ w, Measurable (fun x : ResidueSpec.ProfiniteInt × ((ℝ × PhasePath) × PhasePath) =>
    (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2))

def liftMarkedPhaseMarksStatement : Prop :=
  ∀ r μ, (liftMarkedPhase r μ).map (fun x => (x.1, x.2.1)) =
    μ.map (fun x => (x.1, x.2.1))

def liftMarkedPhaseObservedStatement : Prop :=
  ∀ r μ, (liftMarkedPhase r μ).map (fun x => x.2.2) =
    NoiseSpec.liftProcessLaw r (μ.map (fun x => x.2.2))

abbrev PhaseModelDataType := type_of% PhaseModelData
abbrev phaseModelDataValue : Type := PhaseModelData
abbrev phaseModelRootOrderType := type_of% @phaseModelRootOrder
abbrev fixedPhaseCentreType := type_of% @fixedPhaseCentre
abbrev IsAdmissiblePhaseModelType := type_of% @IsAdmissiblePhaseModel
abbrev poweredPhaseWordType := type_of% @poweredPhaseWord
abbrev poweredPhaseMarkedLawType := type_of% @poweredPhaseMarkedLaw
abbrev liftMarkedPhaseType := type_of% @liftMarkedPhase
abbrev phaseModelMarkedLawType := type_of% @phaseModelMarkedLaw
abbrev phaseModelLawType := type_of% @phaseModelLaw

end
end ComplexShiftLimits.PhaseModelSpec
