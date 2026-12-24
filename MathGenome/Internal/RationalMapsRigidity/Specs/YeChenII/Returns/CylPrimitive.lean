import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylWindows

open Filter
open scoped Topology

namespace YeChenII.CylPrimitiveSpec

open LimitSpec RtCylDataSpec RtImproveSpec RtTwoSpec

/-- The full cylinder, keeping the stopped trajectory and its bounds on the
same data used for the caps, infinite ends, and zeros. -/
def PrimitiveCylinder {ι : Type} (l : Filter ι) (r : ι → CylinderReturn)
    (θ : ι → ℝ) : Prop :=
  ∃ (mStar : ℝ → ℝ) (C : ι → CylinderData),
    CylinderOutput l r θ mStar C ∧ ImprovedCylinderBounds l r C ∧
    ∃ α > (0 : ℝ), ∀ᶠ i in l,
      StoppedCylinderCurve (r i) α (C i).τ (C i).trajectory ∧
      CylinderStopEndpoints (r i) α (C i).τ (C i).trajectory ∧
      StoppedWindowBounds (r i) (C i) α

/-- Proposition 6.1 in the fixed-map limit, ordinary or along a free ultrafilter. -/
def cylPrimitiveFixed_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (θ : ℕ → ℝ),
    (∀ i, (r i).affineMap = f) →
    FixedReturnSetup f u (fun i => (r i).h) →
    CylinderInput (fixedReturnFilter u) r →
    (∀ᶠ i in fixedReturnFilter u, 0 < θ i) →
    Tendsto θ (fixedReturnFilter u) (𝓝 0) →
    PrimitiveCylinder (fixedReturnFilter u) r θ

/-- Proposition 6.1 in the successive limits, with the map fixed in each inner limit. -/
def cylPrimitive_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (θ : ℕ × ℕ → ℝ),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun j n => (r (j, n)).h) →
    CylinderInput (successiveReturnFilter outer inner) r →
    (∀ᶠ i in successiveReturnFilter outer inner, 0 < θ i) →
    Tendsto θ (successiveReturnFilter outer inner) (𝓝 0) →
    PrimitiveCylinder (successiveReturnFilter outer inner) r θ

end YeChenII.CylPrimitiveSpec
