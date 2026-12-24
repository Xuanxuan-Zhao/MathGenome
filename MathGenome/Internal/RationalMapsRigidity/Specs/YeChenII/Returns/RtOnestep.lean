import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowBounds

noncomputable section

open Filter Set Metric
open scoped Topology

namespace YeChenII.RtOnestepSpec

open RtFlowDataSpec RtFlowBoundsSpec

/-- Lifted time along the straight displacement segment up to parameter `t`. -/
def flowStepTime (η : ℝ) (Δ : ℂ → ℂ) (w z : ℂ) (t : ℝ) : ℂ :=
  w + ∫ s : ℝ in (0 : ℝ)..t, flowTimeForm η Δ (flowSegment Δ z s) * Δ z

abbrev flowStepTime_type := type_of% (@flowStepTime)

/-- A holomorphic time parametrization with values at regular points of the
disk or the cylinder lift. -/
def RegularTimeChart (D : FlowDomain) (η : ℝ) (R : Set ℂ) (Φ : ℂ → ℂ) : Prop :=
  ∀ w ∈ R, Φ w ∈ D.omegaLift ∧ D.Δ (Φ w) ≠ 0 ∧
    HasDerivAt Φ (flowField η D.Δ (Φ w)) w

/-- Uniformity over all time parameters with the same fixed positive margin.
The open ball condition applies to the entire lifted time path. -/
def FlowOneStep {ι : Type*} (l : Filter ι) (D : ι → FlowDomain) (η : ι → ℝ)
    (R : ι → Set ℂ) (Φ : ι → ℂ → ℂ) : Prop :=
  ∀ ρ > 0, ∀ᶠ i in l, ∀ w : ℂ, ball w ρ ⊆ R i →
    let z := Φ i w
    let γ := flowStepTime (η i) (D i).Δ w z
    z ∈ flowStepErrorDomain (D i) ∧
    MapsTo γ (Icc 0 1) (ball w (2 * η i)) ∧
    ball w (2 * η i) ⊆ R i ∧
    (∀ t ∈ Icc 0 1, Φ i (γ t) = flowSegment (D i).Δ z t) ∧
    (D i).lift z = Φ i (w + (η i : ℂ) + flowStepError (η i) (D i).Δ z)

def flowOneStep_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (D : ι → FlowDomain) (η : ι → ℝ)
    (R : ι → Set ℂ) (Φ : ι → ℂ → ℂ),
    positiveFlowSteps l η → FlowBounds l D η →
    (∀ᶠ i in l, AnalyticOnNhd ℂ (D i).Δ (D i).displacementDomain) →
    (∀ᶠ i in l, RegularTimeChart (D i) (η i) (R i) (Φ i)) →
    FlowOneStep l D η R Φ

def diskFlowOneStep_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
    (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ)
    (R : ι → Set ℂ) (Φ : ι → ℂ → ℂ),
    DiskFlowInput l f h W Δ η →
    (∀ᶠ i in l, RegularTimeChart (.disk (W i) (Δ i)) (η i) (R i) (Φ i)) →
    FlowOneStep l (fun i => .disk (W i) (Δ i)) η R Φ

def cylinderFlowOneStep_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (r : ι → RtCylDataSpec.CylinderReturn)
    (C : ι → RtCylDataSpec.CylinderData) (η : ι → ℝ) (mStar : ℝ → ℝ)
    (R : ι → Set ℂ) (Φ : ι → ℂ → ℂ),
    CylinderFlowInput l r C η mStar →
    (∀ᶠ i in l, RegularTimeChart (.cylinder (C i)) (η i) (R i) (Φ i)) →
    FlowOneStep l (fun i => .cylinder (C i)) η R Φ

end YeChenII.RtOnestepSpec
