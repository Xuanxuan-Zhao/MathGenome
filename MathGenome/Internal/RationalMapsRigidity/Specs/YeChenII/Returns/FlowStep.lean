import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowBounds

noncomputable section

open Filter Set

namespace YeChenII.FlowStepSpec

open RtFlowDataSpec (FlowDomain DiskFlowInput CylinderFlowInput flowStepError flowStepErrorDomain)

/-- The single-step error, extended in the disk or in the exponential
coordinate of the cylinder. The latter includes the origin at a filled end. -/
def HasFlowStepExtension (D : FlowDomain) (η C : ℝ) : Prop :=
  {z ∈ D.omegaLift | D.Δ z ≠ 0} ⊆ flowStepErrorDomain D ∧
  ∃ error : ℂ → ℂ,
    DiskSpec.HolomorphicOn (D.omega ∪ D.filledPoints) error ∧
    (∀ z ∈ flowStepErrorDomain D, error (D.project z) = flowStepError η D.Δ z) ∧
    (match D with
    | .disk .. => True
    | .cylinder _ => ∀ z ∈ D.omegaLift, error (D.project (z + 1)) = error (D.project z)) ∧
    ∀ z ∈ D.omegaLift,
      ‖error (D.project z)‖ ≤ C * η * D.τ * D.derivativeWeight z * ‖D.Δ z‖ ^ 2

def diskFlowStep_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
      (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ),
    DiskFlowInput l f h W Δ η →
    ∃ C > 0, ∀ᶠ i in l, HasFlowStepExtension (.disk (W i) (Δ i)) (η i) C

def cylinderFlowStep_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (r : ι → RtCylDataSpec.CylinderReturn)
      (D : ι → RtCylDataSpec.CylinderData) (η : ι → ℝ) (mStar : ℝ → ℝ),
    CylinderFlowInput l r D η mStar →
    ∃ C > 0, ∀ᶠ i in l, HasFlowStepExtension (.cylinder (D i)) (η i) C

end YeChenII.FlowStepSpec
