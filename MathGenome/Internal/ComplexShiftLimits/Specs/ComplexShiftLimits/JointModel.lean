import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeKernel

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.JointModelSpec

noncomputable section

/-- The rank is `b + l`, with the first `b` rows fixed-frequency and the last
`l` moving. The basis is ordered by this same indexing. -/
structure JointModelData (s b l : ℕ) where
  lattice : Submodule ℤ (LatticeSpec.ExponentVector s)
  basis : Module.Basis (Fin (b + l)) ℤ lattice
  χ : Fin (b + l) → ResidueSpec.ModelCharacter
  w : Fin (b + l) → ShiftSpec.Phase
  t : Fin b → ℝ
  η : NoiseSpec.Torus b
  degree : Fin l → ShiftSpec.Positive
  β : Fin l → ℝ
  ρ : ProbabilityMeasure (NoiseSpec.Torus l)

/-- All fixed rotations are evaluated at a common cutoff. -/
def jointFixedCentre {s b l : ℕ} (a : JointModelData s b l) (N : ShiftSpec.Positive) :
    NoiseSpec.Torus b :=
  fun i => PhaseModelSpec.fixedPhaseCentre (a.w (Fin.castAdd l i)) (a.t i) N

/-- Conditions for the model used when reading the law from prime values.
Zero leading coefficients do not enter the independence requirement. -/
def IsUnnormalizedJointModel {s b l : ℕ} (a : JointModelData s b l) : Prop :=
  (∀ i, ResidueSpec.AdmissiblePhase (a.w i)) ∧
  a.η ∈ ShiftSpec.cutoffClusterSet (jointFixedCentre a) ∧
  (∀ d : ShiftSpec.Positive,
    LinearIndependent ℚ (fun i : {i : Fin l // a.degree i = d ∧ a.β i ≠ 0} =>
      a.β i.val)) ∧
  a.ρ ∈ NoiseSpec.torusNoise l

/-- The normalized model from the joint phase classification. -/
def IsAdmissibleJointModel {s b l : ℕ} (a : JointModelData s b l) : Prop :=
  IsUnnormalizedJointModel a ∧ NoiseSpec.torusStabilizer a.ρ = {1}

abbrev JointLowerAngles {s b l : ℕ} (a : JointModelData s b l) :=
  (i : Fin l) → Fin (a.degree i : ℕ) → ℝ

/-- One independent collection of uniform lower coefficients per moving row. -/
def jointLowerAngleLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProbabilityMeasure (JointLowerAngles a) :=
  ⟨Measure.pi (fun i => (PolynomialSpec.lowerAngleLaw (a.degree i) : Measure _)), inferInstance⟩

/-- The fixed coordinates of one noise vector are all one. -/
def jointNoiseEmbedding (b : ℕ) {l : ℕ} (g : NoiseSpec.Torus l) : NoiseSpec.Torus (b + l) :=
  Fin.append (1 : NoiseSpec.Torus b) g

def jointNoiseLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProbabilityMeasure (NoiseSpec.Torus (b + l)) :=
  a.ρ.map (jointNoiseEmbedding b)

/-- Evaluate both families of phases at the shared position. -/
def jointPhaseWord {s b l : ℕ} (a : JointModelData s b l) (u : ℝ)
    (θ : JointLowerAngles a) : ShiftSpec.Path (NoiseSpec.Torus (b + l)) :=
  fun h => Fin.append
    (fun i => PolynomialSpec.fixedPhasePath (a.t i) (a.η i) u h)
    (fun i => PolynomialSpec.polynomialPhasePath (a.degree i) (a.β i) u (θ i) h)

/-- The residue and phase contributions at every signed site. -/
def jointSignalWord {s b l : ℕ} (a : JointModelData s b l) (z : ResidueSpec.ProfiniteInt)
    (u : ℝ) (θ : JointLowerAngles a) : ShiftSpec.Path (NoiseSpec.Torus (b + l)) :=
  fun h i => ResidueSpec.localFactorPath (a.χ i) (a.w i) z h * jointPhaseWord a u θ h i

abbrev JointModelSample {s b l : ℕ} (a : JointModelData s b l) :=
  ResidueSpec.ProfiniteInt × (ℝ × JointLowerAngles a) × ShiftSpec.Path (NoiseSpec.Torus (b + l))

/-- Sample the residue, shared position, lower angles and iid vector noise
from their product law. -/
def jointModelInputLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProbabilityMeasure (JointModelSample a) :=
  ⟨ResidueSpec.residueHaar.prod
    (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (jointLowerAngleLaw a : Measure _)).prod
      (ShiftLimits.ProcessSpec.iid (jointNoiseLaw a) : Measure _)), inferInstance⟩

def jointProjectedSample {s b l : ℕ} (a : JointModelData s b l) (x : JointModelSample a) :
    ResidueSpec.ProfiniteInt × ℝ × ShiftSpec.Path (NoiseSpec.Torus (b + l)) :=
  (x.1, x.2.1.1, jointSignalWord a x.1 x.2.1.1 x.2.1.2 * x.2.2)

/-- The law of `W` together with its residue and position marks. -/
def jointProjectedMarkedLaw {s b l : ℕ} (a : JointModelData s b l) :
    ShiftSpec.MarkedLaw (NoiseSpec.Torus (b + l)) :=
  (jointModelInputLaw a).map (jointProjectedSample a)

private def samplingMarks {m : ℕ}
    (x : ResidueSpec.ProfiniteInt × ℝ × ShiftSpec.Path (NoiseSpec.Torus m)) :
    ResidueSpec.ProfiniteInt × ℝ :=
  (x.1, x.2.1)

private theorem measurableSamplingMarks {m : ℕ} : Measurable (@samplingMarks m) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private def attachWord {s : ℕ}
    (x : (ResidueSpec.ProfiniteInt × ℝ) × ShiftSpec.Path (NoiseSpec.Torus s)) :
    ResidueSpec.ProfiniteInt × ℝ × ShiftSpec.Path (NoiseSpec.Torus s) :=
  (x.1.1, x.1.2, x.2)

private theorem measurableAttachWord {s : ℕ} : Measurable (@attachWord s) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- Lift the projected word by independent Haar tags using the canonical
torus lift kernel, keeping the original sampling marks. -/
def liftJointMarked {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (basis : Module.Basis (Fin m) ℤ Λ) (μ : ShiftSpec.MarkedLaw (NoiseSpec.Torus m)) :
    ShiftSpec.MarkedLaw (NoiseSpec.Torus s) :=
  let marks := Kernel.deterministic (@samplingMarks m) measurableSamplingMarks
  let words := (LatticeKernelSpec.torusLiftKernel basis).comap
    (fun x : ResidueSpec.ProfiniteInt × ℝ × ShiftSpec.Path (NoiseSpec.Torus m) => x.2.2)
    (measurable_snd.comp measurable_snd)
  let lift := (marks ×ₖ words).map (@attachWord s)
  have _ : IsMarkovKernel lift := Kernel.IsMarkovKernel.map _ measurableAttachWord
  ⟨lift ∘ₘ (μ : Measure _), inferInstance⟩

def jointModelMarkedLaw {s b l : ℕ} (a : JointModelData s b l) :
    ShiftSpec.MarkedLaw (NoiseSpec.Torus s) :=
  liftJointMarked a.basis (jointProjectedMarkedLaw a)

/-- The observed word law, with the sampling marks forgotten. -/
def jointModelLaw {s b l : ℕ} (a : JointModelData s b l) :
    ShiftSpec.ProcessLaw (NoiseSpec.Torus s) :=
  (jointModelMarkedLaw a).map (fun x => x.2.2)

def measurableJointNoiseEmbeddingStatement : Prop :=
  ∀ b l, Measurable (jointNoiseEmbedding b (l := l))

def measurableJointProjectedSampleStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l), Measurable (jointProjectedSample a)

def liftJointMarkedMarksStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (basis : Module.Basis (Fin m) ℤ Λ) (μ : ShiftSpec.MarkedLaw (NoiseSpec.Torus m)),
    (liftJointMarked basis μ).map (fun x => (x.1, x.2.1)) =
      μ.map (fun x => (x.1, x.2.1))

def liftJointMarkedObservedStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (basis : Module.Basis (Fin m) ℤ Λ) (μ : ShiftSpec.MarkedLaw (NoiseSpec.Torus m)),
    (liftJointMarked basis μ).map (fun x => x.2.2) =
      LatticeKernelSpec.torusLiftLaw basis (μ.map (fun x => x.2.2))

abbrev JointModelDataType := type_of% JointModelData
abbrev jointModelDataValue : ℕ → ℕ → ℕ → Type := JointModelData
abbrev jointFixedCentreType := type_of% @jointFixedCentre
abbrev IsUnnormalizedJointModelType := type_of% @IsUnnormalizedJointModel
abbrev IsAdmissibleJointModelType := type_of% @IsAdmissibleJointModel
abbrev JointLowerAnglesType := type_of% @JointLowerAngles
abbrev jointLowerAngleLawType := type_of% @jointLowerAngleLaw
abbrev jointNoiseEmbeddingType := type_of% @jointNoiseEmbedding
abbrev jointNoiseLawType := type_of% @jointNoiseLaw
abbrev jointPhaseWordType := type_of% @jointPhaseWord
abbrev jointSignalWordType := type_of% @jointSignalWord
abbrev JointModelSampleType := type_of% @JointModelSample
abbrev jointModelInputLawType := type_of% @jointModelInputLaw
abbrev jointProjectedSampleType := type_of% @jointProjectedSample
abbrev jointProjectedMarkedLawType := type_of% @jointProjectedMarkedLaw
abbrev liftJointMarkedType := type_of% @liftJointMarked
abbrev jointModelMarkedLawType := type_of% @jointModelMarkedLaw
abbrev jointModelLawType := type_of% @jointModelLaw

end

end ComplexShiftLimits.JointModelSpec
