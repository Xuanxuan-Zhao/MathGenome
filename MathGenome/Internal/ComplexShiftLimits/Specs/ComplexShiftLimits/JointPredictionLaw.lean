import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Recovery

open MeasureTheory
open scoped ENNReal
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary firstProcessMarginal secondProcessMarginal iid)

namespace ComplexShiftLimits.JointPredictionLawSpec

open JointModelSpec NoiseSpec LatticeKernelSpec EntropySpec

noncomputable section

/-- The local residue factors and polynomial phases evaluated using the common
position and residue draws in the joint model. -/
def signalLaw {s b l : ℕ} (a : JointModelData s b l) : ProcessLaw (Torus (b + l)) :=
  let ν : ProbabilityMeasure (ResidueSpec.ProfiniteInt × ℝ × JointLowerAngles a) :=
    ⟨ResidueSpec.residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (jointLowerAngleLaw a : Measure _)), inferInstance⟩
  ν.map (fun x => jointSignalWord a x.1 x.2.1 x.2.2)

abbrev Innovation {s b l : ℕ} (a : JointModelData s b l) :=
  Torus (b + l) × LatticeSpec.torusKernel a.basis

/-- One vector noise and one Haar tag at a site, independently sampled. -/
def innovationLaw {s b l : ℕ} (a : JointModelData s b l) : ProbabilityMeasure (Innovation a) :=
  ⟨(jointNoiseLaw a : Measure _).prod (torusKernelHaar a.basis : Measure _), inferInstance⟩

def observe {s b l : ℕ} (a : JointModelData s b l)
    (y : Torus (b + l)) (e : Innovation a) : Torus s :=
  torusSection a.basis (y * e.1) * (e.2 : Torus s)

/-- One-site law given the signal, obtained by the same noise and Haar lift
as for the complete path. -/
def siteLaw {s b l : ℕ} (a : JointModelData s b l) (y : Torus (b + l)) :
    ProbabilityMeasure (Torus s) :=
  (innovationLaw a).map (observe a y)

/-- Joint law of the signal and the lifted observations. The innovation
sequence is independent of the whole signal and uses fresh samples at each site. -/
def signalObservationLaw {s b l : ℕ} (a : JointModelData s b l) :
    ProcessLaw (Torus (b + l) × Torus s) :=
  let ν : ProbabilityMeasure (Path (Torus (b + l)) × Path (Innovation a)) :=
    ⟨(signalLaw a : Measure _).prod (iid (innovationLaw a) : Measure _), inferInstance⟩
  ν.map (fun x h => (x.1 h, observe a (x.1 h) (x.2 h)))

def siteLaws {s b l : ℕ} (a : JointModelData s b l) :
    Path (Torus (b + l) × Torus s) → Path (ProbabilityMeasure (Torus s)) :=
  fun x h => siteLaw a (x h).1

def entropyValue {s b l : ℕ} (a : JointModelData s b l) : ℝ≥0∞ :=
  if b + l < s then ⊤
  else ENNReal.ofReal (Real.logb 2 a.lattice.toAddSubgroup.index) + atomicEntropy a.ρ

def backgroundStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    Stationary (signalLaw a) ∧ processEntropy (signalLaw a) = 0

def observedLawStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    secondProcessMarginal (signalObservationLaw a) = jointModelLaw a

def conditionalProductStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    RecoveryHypotheses (signalObservationLaw a) (siteLaws a)

def predictionStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    let μ := signalObservationLaw a
    let P : Measure (Path (Torus (b + l) × Torus s)) := μ
    let X : Path (Torus (b + l) × Torus s) → Path (Torus s) := fun x h => (x h).2
    let K := siteLaws a
    kernelField P K = remotePast P X ∧
      kernelField P K = remoteFuture P X ∧
      kernelField P K = twoSidedTail P X ∧
      IsPinskerField μ (MeasurableSpace.comap X inferInstance) (kernelField P K) ∧
      (∀ J : Finset ℤ,
        IsConditionalLaw P (observedField P X (↑J : Set ℤ)ᶜ)
          (fun x (j : J) => X x j) (finiteKernelProduct K J)) ∧
      (∀ (J : Finset ℤ) (hJ : J.Nonempty),
        IsConditionalLaw P (observedField P X {i | i < J.min' hJ})
          (fun x (j : J) => X x j) (finiteKernelProduct K J))

def siteEntropyStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l) (y : Torus (b + l)),
    atomicEntropy (siteLaw a y) = entropyValue a

def processEntropyStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    processEntropy (jointModelLaw a) = entropyValue a

end

end ComplexShiftLimits.JointPredictionLawSpec
