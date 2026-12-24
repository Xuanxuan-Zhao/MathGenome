import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEndSign
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEndChart
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section

open Filter
open scoped Topology

namespace YeChenII.CylEndSpec

open RtCylDataSpec RtEndSignSpec RtTwoSpec LimitSpec

def upperEnd : CylinderEnd → Bool
  | .lower => false
  | .upper => true

/-- The displacement has an ordinary limit in the directed end at each actual
index. The principal logarithms agree with the small branches eventually. -/
def InfiniteEndDisplacement {ι : Type*} (l : Filter ι)
    (r : ι → CylinderReturn) (C : ι → CylinderData) : Prop :=
  ∀ᶠ i in l, ∀ s, (C i).heights.infinite s →
    ∃ A : ℂ,
      Tendsto (C i).Δ (comap (RtEndChartSpec.height (upperEnd s)) atTop) (𝓝 A) ∧
      Complex.log (endLambda (r i) (C i) s) =
        A * Complex.log (1 + endGamma (r i) (C i) s) ∧
      A ≠ 0 ∧ endDirection s * A.im ≤ 0

def fixed_infinite_end_displacement_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter) (r : ℕ → CylinderReturn)
    (θ : ℕ → ℝ) (mStar : ℝ → ℝ) (C : ℕ → CylinderData),
    (∀ n, (r n).affineMap = f) →
    FixedReturnSetup f u (fun n => (r n).h) →
    CylinderOutput (fixedReturnFilter u) r θ mStar C →
    InfiniteEndDisplacement (fixedReturnFilter u) r C

def successive_infinite_end_displacement_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (θ : ℕ × ℕ → ℝ) (mStar : ℝ → ℝ)
    (C : ℕ × ℕ → CylinderData),
    (∀ i, (r i).affineMap = f i.1) →
    SuccessiveReturnSetup f outer inner (fun l n => (r (l, n)).h) →
    CylinderOutput (successiveReturnFilter outer inner) r θ mStar C →
    InfiniteEndDisplacement (successiveReturnFilter outer inner) r C

end YeChenII.CylEndSpec
