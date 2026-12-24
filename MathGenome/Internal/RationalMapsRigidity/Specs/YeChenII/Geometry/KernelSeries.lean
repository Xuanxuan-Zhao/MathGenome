import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Harmonic
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Set Filter Metric D12Complex
open scoped Topology BigOperators
open YeChenII.DiskSpec (S unitDisk)
open YeChenII.CoverdefsSpec (IsPlaneSphereHolomorphicCover)
open YeChenII.GreenSpec

namespace YeChenII.KernelSeriesSpec

/-- The fiber is taken in the open disk, where the covering is defined. -/
def PoleFiber (p : ℂ → S) (x : S) := {a : ℂ // a ∈ unitDisk ∧ p a = x}

abbrev PoleFiber_type := (ℂ → S) → S → Type

/-- A majorant has the normalized log pole and is nonnegative off it. -/
def IsLogPoleMajorant (U : Set S) (x : S) (u : S → ℝ) : Prop :=
  SphereHarmonicOn (U \ {x}) u ∧ HasSphereLogPole U x u ∧
    ∀ y ∈ U \ {x}, 0 ≤ u y

abbrev IsLogPoleMajorant_type := Set S → S → (S → ℝ) → Prop

/-- The lifted majorant dominates every finite collection of pole terms. -/
def finiteSum_le_majorant : Prop :=
  ∀ {U : Set S} {x : S} {p : ℂ → S} {u : S → ℝ},
    x ∈ U → IsPlaneSphereHolomorphicCover unitDisk U p →
    IsLogPoleMajorant U x u →
    ∀ s : Finset (PoleFiber p x), ∀ v ∈ unitDisk, p v ≠ x →
      (∑ a ∈ s, diskGreen a.val v) ≤ u (p v)

/-- Uniform convergence on compact subsets off the fiber, and of the regular
part on compact subsets of a disk about each lift of the pole. -/
def kernel_convergence : Prop :=
  ∀ {U : Set S} {x : S} {p : ℂ → S} {u : S → ℝ},
    x ∈ U → IsPlaneSphereHolomorphicCover unitDisk U p →
    IsLogPoleMajorant U x u →
    let V := unitDisk \ p ⁻¹' {x}
    let G := fun v => ∑' a : PoleFiber p x, diskGreen a.val v
    (∀ v ∈ V, Summable fun a : PoleFiber p x => diskGreen a.val v) ∧
    HarmonicOn V G ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ V →
      TendstoUniformlyOn
        (fun s : Finset (PoleFiber p x) => fun v => ∑ a ∈ s, diskGreen a.val v)
        G atTop K) ∧
    ∀ a : PoleFiber p x, ∃ r : ℝ, 0 < r ∧ ball a.val r ⊆ unitDisk ∧
      ball a.val r \ {a.val} ⊆ V ∧
      ∃ h : ℂ → ℝ, HarmonicOn (ball a.val r) h ∧
        EqOn h (fun v => G v - diskGreen a.val v) (ball a.val r \ {a.val}) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ ball a.val r →
          TendstoUniformlyOn
            (fun s : Finset {b : PoleFiber p x // b ≠ a} =>
              fun v => ∑ b ∈ s, diskGreen b.val.val v)
            h atTop K

/-- The sum is constant along fibers and gives the least positive Green
function on the covered domain. -/
def green_eq_fiber_sum : Prop :=
  ∀ {U : Set S} {x : S} {p : ℂ → S} {u : S → ℝ},
    IsConnected U → x ∈ U → IsPlaneSphereHolomorphicCover unitDisk U p →
    IsLogPoleMajorant U x u →
    HasSphereGreen U x ∧
    IsSphereLeastPositiveGreen U x (sphereGreen U x) ∧
    ∀ v ∈ unitDisk, p v ≠ x →
      sphereGreen U x (p v) = ∑' a : PoleFiber p x, diskGreen a.val v

end YeChenII.KernelSeriesSpec
