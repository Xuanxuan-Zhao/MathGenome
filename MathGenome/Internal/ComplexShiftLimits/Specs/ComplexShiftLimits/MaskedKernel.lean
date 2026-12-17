import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionOnKernel

open MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.MaskedKernelSpec

noncomputable section

open ShiftSpec (Path ProcessLaw)
open ShiftLimits.ProcessSpec (iid secondProcessMarginal)
open JointMaskedSpec
open NoiseSpec (Torus torusCharacter torusFourierMoment)
open LatticeSpec (ExponentVector latticeRowMap)
open EntropySpec

variable {s b l : ℕ}

/-- Extend a character on the live coordinates by zero exponents. -/
def SupportedOn (I : Set (Fin s)) (v : ExponentVector s) : Prop :=
  ∀ j ∉ I, v j = 0

def liveFourierStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l) (h : ℤ)
    (x : JointMaskedBackground d) (v : ExponentVector s),
    let z := ResidueSpec.translate h x.1
    SupportedOn (jointMaskedLive d z) v →
    (∀ u : ExponentVector (b + l), latticeRowMap d.phase.basis u = v →
      torusFourierMoment (jointMaskedPhaseSiteLaw d h x) v =
        (torusCharacter v (jointMaskedPhase d z) : ℂ) *
        (torusCharacter u (jointMaskedSignal d x h) : ℂ) *
        torusFourierMoment (JointModelSpec.jointNoiseLaw d.phase) u) ∧
    (v ∉ d.phase.lattice → torusFourierMoment (jointMaskedPhaseSiteLaw d h x) v = 0)

/-- The radii and the Fourier coefficients on the live coordinates determine
the complex letter law, including the erased coordinates. -/
def determinedByLiveFourierStatement : Prop :=
  ∀ {s : ℕ} (A : Fin s → ℝ) (μ ν : ProbabilityMeasure (Fin s → ℂ)),
    (∀ᵐ w ∂(μ : Measure (Fin s → ℂ)), ∀ j, ‖w j‖ = A j) →
    (∀ᵐ w ∂(ν : Measure (Fin s → ℂ)), ∀ j, ‖w j‖ = A j) →
    (∀ v, SupportedOn {j | 0 < A j} v →
      torusFourierMoment (μ.map (fun w j => unitPart (w j))) v =
      torusFourierMoment (ν.map (fun w j => unitPart (w j))) v) →
    μ = ν

/-- An unshifted lift of the full one-site noise law projected to a live set. -/
def liveNoiseLaw (d : JointMaskedModelData s b l) (I : Set (Fin s)) :
    ProbabilityMeasure (I → Circle) :=
  (jointMaskedSiteNoiseLaw d).map
    (fun g j => (LatticeKernelSpec.torusSection d.phase.basis g.1 *
      (g.2 : Torus s)) j.val)

def siteEntropyStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l) (h : ℤ)
    (x : JointMaskedBackground d),
    atomicEntropy (jointMaskedSiteLaw d h x) =
      atomicEntropy (liveNoiseLaw d (jointMaskedLive d (ResidueSpec.translate h x.1)))

/-- The background records the actual residue, the common position and the signal. -/
abbrev BackgroundLetter (b l : ℕ) := ResidueSpec.ProfiniteInt × ℝ × Torus (b + l)

def siteObservation (d : JointMaskedModelData s b l)
    (a : BackgroundLetter b l) (e : JointMaskedSiteNoise d) : Fin s → ℂ :=
  jointMaskedLetter d a.1
    (LatticeKernelSpec.torusSection d.phase.basis (a.2.2 * e.1) * (e.2 : Torus s))

def siteLaw (d : JointMaskedModelData s b l) (a : BackgroundLetter b l) :
    ProbabilityMeasure (Fin s → ℂ) :=
  (jointMaskedSiteNoiseLaw d).map (siteObservation d a)

def backgroundLaw (d : JointMaskedModelData s b l) : ProcessLaw (BackgroundLetter b l) :=
  let base : ProbabilityMeasure (JointMaskedBackground d) :=
    ⟨ResidueSpec.residueHaar.prod
      ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
        (JointModelSpec.jointLowerAngleLaw d.phase : Measure _)), inferInstance⟩
  base.map (fun x h => (ResidueSpec.translate h x.1, x.2.1, jointMaskedSignal d x h))

def jointLaw (d : JointMaskedModelData s b l) :
    ProcessLaw (BackgroundLetter b l × (Fin s → ℂ)) :=
  let input : ProbabilityMeasure (Path (BackgroundLetter b l) × Path (JointMaskedSiteNoise d)) :=
    ⟨(backgroundLaw d : Measure _).prod (iid (jointMaskedSiteNoiseLaw d) : Measure _),
      inferInstance⟩
  input.map (fun x h => (x.1 h, siteObservation d (x.1 h) (x.2 h)))

def kernelPath (d : JointMaskedModelData s b l)
    (x : Path (BackgroundLetter b l × (Fin s → ℂ))) :
    Path (ProbabilityMeasure (Fin s → ℂ)) :=
  fun h => siteLaw d (x h).1

def markedMarginalStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l),
    (jointLaw d).map (fun x => ((x 0).1.1, (x 0).1.2.1, fun h => (x h).2)) =
      jointMaskedMarkedLaw d

def recoveryHypothesesStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l),
    IsAdmissibleJointMaskedModel d → RecoveryHypotheses (jointLaw d) (kernelPath d)

def recoveryStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    let μ := jointLaw d
    let P : Measure (Path (BackgroundLetter b l × (Fin s → ℂ))) := μ
    let X : Path (BackgroundLetter b l × (Fin s → ℂ)) → Path (Fin s → ℂ) :=
      fun x h => (x h).2
    let K := kernelPath d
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

/-- Conditioning on the recovered kernel path gives a product on the entire observed path. -/
def conditionalPathStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    let P : Measure (Path (BackgroundLetter b l × (Fin s → ℂ))) := jointLaw d
    IsConditionalLaw P (kernelField P (kernelPath d))
      (fun x h => (x h).2) (ConditionOnKernel.Specs.pathProduct (kernelPath d))

open Classical in
def entropyStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    processEntropy (jointMaskedLaw d) =
      ∑ I : Set (Fin s), ResidueSpec.residueHaar {z | jointMaskedLive d z = I} *
        atomicEntropy (liveNoiseLaw d I)

end
end ComplexShiftLimits.MaskedKernelSpec
