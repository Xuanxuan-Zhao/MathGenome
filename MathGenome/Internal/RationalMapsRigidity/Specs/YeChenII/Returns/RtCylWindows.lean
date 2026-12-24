import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtImprove
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCap

open Filter
open scoped Topology

namespace YeChenII.RtCylWindowsSpec

open RtCylDataSpec RtTwoSpec LimitSpec

/-- The cylinder through the finite-cap stage of Proposition 6.1. The stopped
trajectory and its bounds are retained for the analysis of infinite ends. -/
def WindowConstruction {ι : Type} (l : Filter ι) (r : ι → CylinderReturn)
    (θ : ι → ℝ) : Prop :=
  ∃ α > (0 : ℝ), ∃ (mStar : ℝ → ℝ) (C : ι → CylinderData),
    CylinderPartOne l r C ∧ ImprovedCylinderBounds l r C ∧
    (∀ᶠ i in l,
      StoppedCylinderCurve (r i) α (C i).τ (C i).trajectory ∧
      CylinderStopEndpoints (r i) α (C i).τ (C i).trajectory ∧
      RtImproveSpec.StoppedWindowBounds (r i) (C i) α ∧
      CylinderCaps (C i) (mStar (C i).τ)) ∧
    ScaleIsLittleO l θ (fun i => mStar (C i).τ)

def rtCylWindowsFixed_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (θ : ℕ → ℝ),
    (∀ i, (r i).affineMap = f) →
    FixedReturnSetup f u (fun i => (r i).h) →
    CylinderInput (fixedReturnFilter u) r →
    (∀ᶠ i in fixedReturnFilter u, 0 < θ i) →
    Tendsto θ (fixedReturnFilter u) (𝓝 0) →
    WindowConstruction (fixedReturnFilter u) r θ

def rtCylWindows_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (θ : ℕ × ℕ → ℝ),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun j n => (r (j, n)).h) →
    CylinderInput (successiveReturnFilter outer inner) r →
    (∀ᶠ i in successiveReturnFilter outer inner, 0 < θ i) →
    Tendsto θ (successiveReturnFilter outer inner) (𝓝 0) →
    WindowConstruction (successiveReturnFilter outer inner) r θ

end YeChenII.RtCylWindowsSpec
