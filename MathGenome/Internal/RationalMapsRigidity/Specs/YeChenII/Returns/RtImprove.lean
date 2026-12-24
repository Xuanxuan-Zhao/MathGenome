import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPropagate

open Filter Set Metric
open scoped Topology

namespace YeChenII.RtImproveSpec

open DiskSpec (sphereFinite)
open IsolationSpec (IsolatedUpTo)
open LimitSpec (FreeUltrafilter)
open RtTwoSpec
open RtCylDataSpec
open RtPropagateSpec (NoShortReturn)

/-- The fixed-error graph and windows, with the weak stopping bounds at
all heights, including finite ends. -/
def StoppedWindowBounds (r : CylinderReturn) (C : CylinderData) (α : ℝ) : Prop :=
  0 < C.τ ∧ CylinderGraph r C ∧ FixedCylinderWindows r C α ∧
    ∀ y ∈ C.heights.withEnds,
      ‖C.step r y‖ ≤ α * r.radius (C.center y) ∧
      ‖deriv r.displacement (C.center y)‖ ≤ α ∧
      CylinderStopLongReturnBound r C.τ (C.center y)

/-- The uniform improvement in the exact displacement charts. The radius
and derivative conclusions use physical radii and physical derivatives. -/
def CylinderImprovement {ι : Type} (l : Filter ι)
    (r : ι → CylinderReturn) (C : ι → CylinderData) : Prop :=
  (∃ δ > (0 : ℝ), ∀ᶠ i in l,
    (∀ y ∈ (C i).heights.withEnds, NoShortReturn (r i) (C i) y δ) ∧
    CylinderEarlierReturnMargin (r i) (C i) δ ∧
    ∀ y ∈ (C i).heights.withEnds,
      IsolatedUpTo (r i).affineMap.map.val (r i).h
        ((sphereFinite ∘ (C i).chart (r i) y) '' ball (0 : ℂ) (δ / 3))) ∧
  CylinderReturnConvergence l r C (fun i => (r i).h) id ∧
  CylinderReturnConvergence l r C (fun i => (r i).k) (fun u => u + 1) ∧
  ImprovedCylinderBounds l r C

def rtImproveFixed_type : Prop :=
  ∃ α > (0 : ℝ), ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (C : ℕ → CylinderData),
    (∀ i, (r i).affineMap = f) →
    FixedReturnSetup f u (fun i => (r i).h) →
    CylinderInput (fixedReturnFilter u) r →
    Tendsto (fun i => (C i).τ) (fixedReturnFilter u) (𝓝 0) →
    (∀ᶠ i in fixedReturnFilter u, StoppedWindowBounds (r i) (C i) α) →
    CylinderImprovement (fixedReturnFilter u) r C

def rtImprove_type : Prop :=
  ∃ α > (0 : ℝ), ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (C : ℕ × ℕ → CylinderData),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun l n => (r (l, n)).h) →
    CylinderInput (successiveReturnFilter outer inner) r →
    Tendsto (fun i => (C i).τ) (successiveReturnFilter outer inner) (𝓝 0) →
    (∀ᶠ i in successiveReturnFilter outer inner, StoppedWindowBounds (r i) (C i) α) →
    CylinderImprovement (successiveReturnFilter outer inner) r C

end YeChenII.RtImproveSpec
