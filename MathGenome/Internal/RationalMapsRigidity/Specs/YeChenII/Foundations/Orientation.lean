import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Chart
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Winding
import Mathlib.LinearAlgebra.Determinant

open Set Filter Metric
open scoped Topology
open D12Complex.Mobius
open YeChenII.DiskSpec
open YeChenII.WindingSpec

noncomputable section

namespace YeChenII.OrientationSpec

/-- The source chart is the inverse coordinate, centered at the image of zero.
The target coordinate is defined off the preimage of infinity under `N`. -/
abbrev orientationCoordinate_type := (S → S) → Coefficients → Coefficients → ℂ → ℂ

def orientationCoordinate : orientationCoordinate_type := fun f M N z =>
  finiteChart (mobiusMap N (f (mobiusMap M (sphereFinite z))))

abbrev PositiveLocalWinding_type := (S → S) → Coefficients → Coefficients → Prop

/-- In the indicated coordinates every sufficiently small positive circle has
index one about the image of its center. The entire closed disk lies in
the coordinate domains. -/
def PositiveLocalWinding : PositiveLocalWinding_type := fun f M N =>
  ∃ R > (0 : ℝ),
    (∀ z ∈ closedBall (0 : ℂ) R,
      mobiusMap N (f (mobiusMap M (sphereFinite z))) ≠ sphereInfty) ∧
    ∀ r : ℝ, ∀ hr : 0 < r, r ≤ R →
      ∃ h : ContinuousOn (orientationCoordinate f M N) (closedBall 0 r),
        ∃ ha : Avoids
          (circleImageLoop _ _ h 0 r (circleParam_mem_closedBall 0 (le_of_lt hr)))
          (orientationCoordinate f M N 0),
        windingNumber _ _ ha = 1

abbrev OrientationPreserving_type := (S ≃ₜ S) → Prop

def OrientationPreserving : OrientationPreserving_type := fun f =>
  ∀ x : S, ∃ M N : Coefficients, Regular M ∧ Regular N ∧
    mobiusMap M (sphereFinite 0) = x ∧ PositiveLocalWinding f M N

def positiveLocalWinding_chartIndependent_type : Prop :=
  ∀ (f : S ≃ₜ S) (M N P Q : Coefficients),
    Regular M → Regular N → Regular P → Regular Q →
    mobiusMap M (sphereFinite 0) = mobiusMap P (sphereFinite 0) →
    mobiusMap N (f (mobiusMap M (sphereFinite 0))) ≠ sphereInfty →
    mobiusMap Q (f (mobiusMap P (sphereFinite 0))) ≠ sphereInfty →
    (PositiveLocalWinding f M N ↔ PositiveLocalWinding f P Q)

def orientationPreserving_of_positiveJacobian_type : Prop :=
  ∀ (f : S ≃ₜ S),
    (∀ x : S, ∃ (M N : Coefficients) (L : ℂ →L[ℝ] ℂ),
      Regular M ∧ Regular N ∧ mobiusMap M (sphereFinite 0) = x ∧
      mobiusMap N (f x) ≠ sphereInfty ∧
      HasFDerivAt (orientationCoordinate f M N) L 0 ∧
      0 < LinearMap.det L.toLinearMap) →
    OrientationPreserving f

def orientationPreserving_of_uniformLimit_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (f : ι → S ≃ₜ S) (g : S ≃ₜ S),
    (∀ᶠ i in l, OrientationPreserving (f i)) →
    (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x : S, sphericalDist (f i x) (g x) < ε) →
    OrientationPreserving g

def surjective_of_sphericalDist_lt_type : Prop :=
  ∃ ε > (0 : ℝ), ∀ f : S → S, Continuous f →
    (∀ x : S, sphericalDist (f x) x < ε) → Function.Surjective f

end YeChenII.OrientationSpec
