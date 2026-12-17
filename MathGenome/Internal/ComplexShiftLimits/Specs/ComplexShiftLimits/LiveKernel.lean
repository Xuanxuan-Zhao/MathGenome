import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskPrediction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StationaryCoupling
import Mathlib.Probability.Kernel.CondDistrib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ComplexShiftLimits.LiveKernelSpec

open AbstractMaskSpec MaskStationarySpec ResidueSpec
open ShiftSpec (Path ProcessLaw)
open ShiftLimits.ProcessSpec (circleHaar)

noncomputable section

def pointOne : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩

/-- The observed phase at nonzero values, extended by one at zero. -/
def unitPhase (x : ℂ) : Circle :=
  if hx : x = 0 then 1 else ⟨x / (‖x‖ : ℂ), by
    change x / (‖x‖ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hx)]⟩

def normalized (μ : ProbabilityMeasure ℂ) : ProbabilityMeasure Circle := μ.map unitPhase

def liveSignal (M : ResidueMask) (b : MaskBackground) (h : ℤ) : Circle :=
  maskPhase M (translate h b.1) * b.2 h

/-- All conditional models, including the conditional laws at a specified top. -/
inductive Branch where
  | haar
  | rooted (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle)
  | frozen (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle)

abbrev Branch.Sample : Branch → Type
  | .haar => ProfiniteInt × Path ℂ
  | .rooted .. => Circle × (MaskBackground × Path ℂ)
  | .frozen .. => MaskBackground × Path ℂ

instance (B : Branch) : MeasurableSpace B.Sample := by cases B <;> infer_instance

def Branch.joint (B : Branch) (M : ResidueMask) : ProbabilityMeasure B.Sample :=
  match B with
  | .haar => haarMaskJointLaw M
  | .rooted r ρ k τ => maskJointLaw M r ρ k τ
  | .frozen r ρ k t => ⟨frozenMaskJointKernel M r ρ k t, inferInstance⟩

def Branch.observedLaw (B : Branch) (M : ResidueMask) : ProcessLaw ℂ :=
  match B with
  | .haar => haarMaskLaw M
  | .rooted r ρ k τ => maskLaw M r ρ k τ
  | .frozen r ρ k t => frozenMaskLaw M r ρ k t

def Branch.observe (B : Branch) : B.Sample → Path ℂ :=
  match B with
  | .haar => Prod.snd
  | .rooted .. => Prod.snd ∘ Prod.snd
  | .frozen .. => Prod.snd

def Branch.step (B : Branch) : B.Sample → B.Sample :=
  match B with
  | .haar => haarJointStep
  | .rooted .. => Prod.map id jointStep
  | .frozen .. => jointStep

def Branch.residue (B : Branch) : B.Sample → ProfiniteInt :=
  match B with
  | .haar => Prod.fst
  | .rooted .. => fun x => x.2.1.1
  | .frozen .. => fun x => x.1.1

def Branch.signal (B : Branch) (M : ResidueMask) (x : B.Sample) (h : ℤ) : Unit ⊕ Circle :=
  if 0 < M.radius (translate h (B.residue x)) then
    match B, x with
    | .haar, _ => Sum.inl ()
    | .rooted .., x => Sum.inr (liveSignal M x.2.1 h)
    | .frozen .., x => Sum.inr (liveSignal M x.1 h)
  else Sum.inl ()

def Branch.site (B : Branch) (M : ResidueMask) (x : B.Sample) (h : ℤ) :
    ProbabilityMeasure ℂ :=
  match B, x with
  | .haar, x => ⟨haarMaskSiteKernel M h x.1, inferInstance⟩
  | .rooted r ρ _ _, x => ⟨maskSiteKernel M r ρ h x.2.1, inferInstance⟩
  | .frozen r ρ _ _, x => ⟨maskSiteKernel M r ρ h x.1, inferInstance⟩

def Branch.power : Branch → ℕ
  | .haar => 0
  | .rooted r .. | .frozen r .. => r

def Branch.noise : Branch → ProbabilityMeasure Circle
  | .haar => circleHaar
  | .rooted _ ρ _ _ | .frozen _ ρ _ _ => ρ.val

/-- The site law conditional on all other observed sites. -/
def observedKernel (ν : ProcessLaw ℂ) (y : Path ℂ) (h : ℤ) : ProbabilityMeasure ℂ :=
  let K := condDistrib (fun x : Path ℂ => x h)
    (fun (x : Path ℂ) (i : {i : ℤ // i ≠ h}) => x i) (ν : Measure (Path ℂ))
  ⟨K (fun i => y i), inferInstance⟩

def Recovery : Prop :=
  ∀ (B : Branch) (M : ResidueMask),
    (∀ᵐ x ∂(B.joint M : Measure B.Sample), ∀ h,
      ‖B.observe x h‖ = (M.radius (translate h (B.residue x)) : ℝ) ∧
      B.site M x h = observedKernel (B.observedLaw M) (B.observe x) h) ∧
    ∃ decode : Path ℂ → Path (Unit ⊕ Circle), Measurable decode ∧
      ∀ᵐ x ∂(B.joint M : Measure B.Sample), ∀ h, decode (B.observe x) h = B.signal M x h

def LiveSite : Prop :=
  ∀ (B : Branch) (M : ResidueMask) (x : B.Sample) (h : ℤ),
    0 < M.radius (translate h (B.residue x)) →
    NoiseSpec.stabilizer (normalized (B.site M x h)) = {v | v ^ B.power = 1} ∧
    ∀ s : Circle, B.signal M x h = Sum.inr s → (normalized (B.site M x h)).map
      (fun w => w ^ B.power) = NoiseSpec.rotateLaw s B.noise

/-- Couple independent conditional samples of the full latent descriptions,
and compare them over their common observed path. -/
def Comparison : Prop :=
  ∀ (B C : Branch) (M N : ResidueMask),
    B.observedLaw M = C.observedLaw N →
    let μ : Measure B.Sample := B.joint M
    let ν : Measure C.Sample := C.joint N
    ∃ (κ : Kernel (Path ℂ) B.Sample) (η : Kernel (Path ℂ) C.Sample),
      IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      StationaryCoupling.Specs.HasRelativeProduct μ ν B.observe C.observe κ η ∧
      let π := StationaryCoupling.Specs.relativeProduct (μ.map B.observe) κ η
      MeasurePreserving (Prod.map B.step C.step) π π ∧
      (∀ᵐ p ∂π, ∀ h,
        M.radius (translate h (B.residue p.1)) = N.radius (translate h (C.residue p.2)) ∧
        B.site M p.1 h = C.site N p.2 h) ∧
      B.power = C.power ∧
      (0 < B.power → ∃ v : Circle, C.noise = NoiseSpec.rotateLaw v B.noise) ∧
      (B.noise = C.noise → ∀ᵐ p ∂π, ∀ h, B.signal M p.1 h = C.signal N p.2 h)

def rotateNoise (v : Circle) (ρ : MaskNoise)
    (h : NoiseSpec.stabilizer (NoiseSpec.rotateLaw v ρ.val) = {1}) : MaskNoise :=
  ⟨NoiseSpec.rotateLaw v ρ.val, h⟩

/-- Change the representative by v and multiply the constant coefficient by v⁻¹. -/
def Absorption : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (v : Circle),
    ∃ hv : NoiseSpec.stabilizer (NoiseSpec.rotateLaw v ρ.val) = {1},
    let ρ' := rotateNoise v ρ hv
    (∀ (k : ℕ) (t : Circle),
      frozenMaskLaw M r ρ' (k+1) t = frozenMaskLaw M r ρ (k+1) t) ∧
    (∀ (k : ℕ) (τ : ProbabilityMeasure Circle),
      maskLaw M r ρ' (k+1) τ = maskLaw M r ρ (k+1) τ) ∧
    (∀ t, frozenMaskLaw M r ρ' 0 (v⁻¹ * t) = frozenMaskLaw M r ρ 0 t) ∧
    maskLaw M r ρ' 0 circleHaar = maskLaw M r ρ 0 circleHaar

/-- Rotating the point representative preserves its fixed-branch convention only at one. -/
def FixedRepresentative : Prop :=
  NoiseSpec.stabilizer pointOne = {1} ∧
    ∀ v, NoiseSpec.rotateLaw v pointOne = pointOne ↔ v = 1

end
end ComplexShiftLimits.LiveKernelSpec
