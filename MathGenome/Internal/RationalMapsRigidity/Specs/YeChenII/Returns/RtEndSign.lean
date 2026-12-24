import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData

noncomputable section

open Filter
open scoped Topology

namespace YeChenII.RtEndSignSpec

open RtCylDataSpec RtTwoSpec LimitSpec

/-- The derivative of the short-return displacement at the finite end point. -/
def endGamma (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd) : ℂ :=
  deriv r.displacement (C.endPoint s)

/-- The multiplier of the long return in the finite affine coordinate. -/
def endLambda (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd) : ℂ :=
  deriv (r.finiteIterate r.h) (C.endPoint s)

def endDirection : CylinderEnd → ℝ
  | .lower => -1
  | .upper => 1

/-- Joint estimates, restricted to those directions that have an infinite end
at the actual index. The point used in the estimates is the ordinary limit
of the physical centers along that end. -/
def InfiniteEndMultipliers {ι : Type*} (l : Filter ι)
    (r : ι → CylinderReturn) (C : ι → CylinderData) : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ s, (C i).heights.infinite s →
    ‖endGamma (r i) (C i) s‖ < ε) ∧
  ∀ᶠ i in l, ∀ s, (C i).heights.infinite s →
    let γ := endGamma (r i) (C i) s
    let lam := endLambda (r i) (C i) s
    ‖lam - 1‖ ≤ (C i).τ * ‖γ‖ ∧ γ ≠ 0 ∧ 0 < endDirection s * γ.im ∧
      1 ≤ ‖lam‖ ∧ lam ≠ 1

def fixed_infinite_end_multipliers_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter) (r : ℕ → CylinderReturn)
    (θ : ℕ → ℝ) (mStar : ℝ → ℝ) (C : ℕ → CylinderData),
    (∀ n, (r n).affineMap = f) →
    FixedReturnSetup f u (fun n => (r n).h) →
    CylinderOutput (fixedReturnFilter u) r θ mStar C →
    InfiniteEndMultipliers (fixedReturnFilter u) r C

def successive_infinite_end_multipliers_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (θ : ℕ × ℕ → ℝ) (mStar : ℝ → ℝ)
    (C : ℕ × ℕ → CylinderData),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun l n => (r (l, n)).h) →
    CylinderOutput (successiveReturnFilter outer inner) r θ mStar C →
    InfiniteEndMultipliers (successiveReturnFilter outer inner) r C

end YeChenII.RtEndSignSpec
