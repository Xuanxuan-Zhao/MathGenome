import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData

open Filter

namespace YeChenII.RtCylZerosSpec

open DiskSpec (sphereFinite)
open RtCylDataSpec
open RtTwoSpec
open LimitSpec (FreeUltrafilter)

/-- Each graph representative of a zero corresponds to a point of exact long period. -/
def cylinderZeroExactPeriod_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn) (C : ι → CylinderData),
    CylinderPartOne l r C →
    ∀ᶠ i in l, ∀ z : ℂ, z.im ∈ (C i).heights.interior → (C i).Δ z = 0 →
      0 ≤ z.re - (C i).x₀ z.im → z.re - (C i).x₀ z.im < 1 →
      Function.minimalPeriod (r i).affineMap.map.val (sphereFinite ((C i).W z)) =
        (r i).h

/-- The zero and multiplier conclusions in a fixed map, for either fixed-map filter. -/
def cylinderZerosFixed_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (C : ℕ → CylinderData),
    (∀ n, (r n).affineMap = f) →
    FixedReturnSetup f u (fun n => (r n).h) →
    CylinderPartOne (fixedReturnFilter u) r C →
    ∀ᶠ n in fixedReturnFilter u, CylinderZeros (r n) (C n)

/-- The same conclusions in successive limits, with each affine map fixed
throughout its inner limit. -/
def cylinderZerosSuccessive_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (C : ℕ × ℕ → CylinderData),
    (∀ l n, (r (l, n)).affineMap = f l) →
    SuccessiveReturnSetup f outer inner (fun l n => (r (l, n)).h) →
    CylinderPartOne (successiveReturnFilter outer inner) r C →
    ∀ᶠ i in successiveReturnFilter outer inner, CylinderZeros (r i) (C i)

end YeChenII.RtCylZerosSpec
