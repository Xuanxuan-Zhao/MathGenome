import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTwo
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData

open Filter Set
open scoped Topology

namespace YeChenII.CylIntegralSpec

open LimitSpec RtTwoSpec RtCylDataSpec

/-- The first-order term of the long return in the initial displacement chart.
The compact-domain condition for the normalized iterate is in `CylinderInput`. -/
def SmallLongReturn {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (η : ι → ℝ) (v : ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ K,
    ‖(normalizedReturn (r i).affineMap.map.val (r i).h (r i).p
      (returnStep (r i).affineMap.map.val (r i).k (r i).p) z - z) / (η i : ℂ) - v‖ < ε

/-- Direction of a small step in the fixed-map convention. -/
def cylIntegralFixed_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter) (r : ℕ → CylinderReturn)
    (η : ℕ → ℝ) (v : ℂ),
    (∀ i, (r i).affineMap = f) →
    FixedReturnSetup f u (fun i => (r i).h) →
    CylinderInput (fixedReturnFilter u) r →
    (∀ᶠ i in fixedReturnFilter u, 0 < η i) →
    Tendsto η (fixedReturnFilter u) (𝓝 0) →
    SmallLongReturn (fixedReturnFilter u) r η v →
    v ≠ 0 → (1 / v).im = 0

/-- Direction of a small step in the successive-limit convention. -/
def cylIntegral_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (η : ℕ × ℕ → ℝ) (v : ℂ),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun j n => (r (j, n)).h) →
    CylinderInput (successiveReturnFilter outer inner) r →
    (∀ᶠ i in successiveReturnFilter outer inner, 0 < η i) →
    Tendsto η (successiveReturnFilter outer inner) (𝓝 0) →
    SmallLongReturn (successiveReturnFilter outer inner) r η v →
    v ≠ 0 → (1 / v).im = 0

end YeChenII.CylIntegralSpec
