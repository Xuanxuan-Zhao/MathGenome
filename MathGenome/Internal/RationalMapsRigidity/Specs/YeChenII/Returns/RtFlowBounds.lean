import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowData

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace YeChenII.RtFlowBoundsSpec

open RtFlowDataSpec (FlowDomain DiskFlowInput CylinderFlowInput)

def flowCollar (D : FlowDomain) : Set ℂ :=
  match D with
  | .disk .. => Metric.ball 0 (5 / 4)
  | .cylinder C => C.truncatedHeights.strip (1 / 4)

/-- The cap integral uses flat arclength in the lift. -/
def displacementCapIntegral (D : FlowDomain) (η : ℝ) (c : Option RtCylDataSpec.CylinderEnd) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, (η / ‖D.Δ (D.capLift c t)‖) * ‖deriv (D.capLift c) t‖

def FlowBounds {ι : Type*} (l : Filter ι) (D : ι → FlowDomain) (η : ι → ℝ) : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ c ∈ (D i).capIndices,
    |displacementCapIntegral (D i) (η i) c| < ε) ∧
  Tendsto (fun i => (D i).τ) l (𝓝 0) ∧
  (∃ K > (0 : ℝ), ∀ᶠ i in l,
    (D i).capIndices.Nonempty ∧
    (D i).omegaLift ⊆ flowCollar (D i) ∧
    (∀ c ∈ (D i).capIndices,
      (∀ t ∈ Icc (0 : ℝ) 1, (D i).capLift c t ∈ flowCollar (D i)) ∧
      IntervalIntegrable (fun t => (η i / ‖(D i).Δ ((D i).capLift c t)‖) *
        ‖deriv ((D i).capLift c) t‖) volume 0 1) ∧
    (∀ z ∈ flowCollar (D i),
      closedBall z (1 / 4) ⊆ (D i).displacementDomain ∧
      ‖(D i).Δ z‖ + ‖deriv (D i).Δ z‖ ≤ K * (D i).τ ∧
      ‖iteratedDeriv 2 (D i).Δ z‖ + ‖iteratedDeriv 3 (D i).Δ z‖ ≤
        K * (D i).τ * (D i).derivativeWeight z) ∧
    (∫⁻ z in (D i).flatRepresentatives, ENNReal.ofReal ((D i).derivativeWeight z)
      ∂DiskSpec.planeArea) ≤ ENNReal.ofReal K)

def flowDerivativeWeightComparison_type : Prop :=
  ∀ (D : FlowDomain) (z w : ℂ) (R : ℝ), dist z w ≤ R →
    0 < D.derivativeWeight z ∧ D.derivativeWeight z ≤ 1 ∧
    D.derivativeWeight z ≤ (1 + R)^2 * D.derivativeWeight w

def diskFlowBounds_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
      (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ),
    DiskFlowInput l f h W Δ η → FlowBounds l (fun i => .disk (W i) (Δ i)) η

def cylinderFlowBounds_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (r : ι → RtCylDataSpec.CylinderReturn)
      (C : ι → RtCylDataSpec.CylinderData) (η : ι → ℝ) (mStar : ℝ → ℝ),
    CylinderFlowInput l r C η mStar →
    FlowBounds l (fun i => .cylinder (C i)) η ∧
    Tendsto (fun i => (C i).truncatedHeights.lower) l (𝓝 ⊥) ∧
    Tendsto (fun i => (C i).truncatedHeights.upper) l (𝓝 ⊤)

abbrev flowCollar_type := type_of% (@flowCollar)
abbrev displacementCapIntegral_type := type_of% (@displacementCapIntegral)
abbrev FlowBounds_type := type_of% (@FlowBounds)

end YeChenII.RtFlowBoundsSpec
