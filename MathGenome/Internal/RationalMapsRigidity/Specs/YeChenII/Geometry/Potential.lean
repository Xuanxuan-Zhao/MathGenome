import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.KernelSeries
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Set Filter
open YeChenII.DiskSpec YeChenII.CoverdefsSpec YeChenII.GreenSpec
open scoped Topology

namespace YeChenII.PotentialSpec

def sphereGreenUnique : Prop :=
  ∀ {U : Set S} {x : S} {g h : S → ℝ},
    IsSphereLeastPositiveGreen U x g → IsSphereLeastPositiveGreen U x h →
    EqOn g h (U \ {x})

def sphereGreenSymmetric : Prop :=
  ∀ {U : Set S} {x y : S}, IsHyperbolic U → x ∈ U → y ∈ U →
    HasSphereGreen U x →
    (y ∈ connectedComponentIn U x → HasSphereGreen U y) ∧
    sphereGreen U x y = sphereGreen U y x

def sphereGreenMonotone : Prop :=
  ∀ {U V : Set S} {x : S}, IsHyperbolic U → U ⊆ V → x ∈ U →
    HasSphereGreen V x →
    HasSphereGreen U x ∧ ∀ y : S, sphereGreen U x y ≤ sphereGreen V x y

def sphereGreenMonotoneOfAmbient : Prop :=
  ∀ {U V : Set S} {x : S}, IsOpen U → IsHyperbolic V → U ⊆ V → x ∈ U →
    HasSphereGreen V x →
    HasSphereGreen U x ∧ ∀ y : S, sphereGreen U x y ≤ sphereGreen V x y

def sphereGreenInDisk : Prop :=
  ∀ {U : Set S} {a x : S} {r : ℝ}, IsOpen U →
    0 < r → r < Real.pi / 2 → U ⊆ sphericalDisk a r → x ∈ U →
    HasSphereGreen U x

def sphericalDiskGreen : Prop :=
  ∀ (a : S) (r : ℝ), 0 < r → r < Real.pi / 2 →
    HasSphereGreen (sphericalDisk a r) a ∧
    ∀ y ∈ sphericalDisk a r \ {a},
      sphereGreen (sphericalDisk a r) a y =
        Real.log (Real.tan r / Real.tan (sphericalDist a y))

def sphereGreenExhaustion : Prop :=
  ∀ (U : ℕ → Set S) (x : S), Monotone U → (∀ n, IsOpen (U n)) →
    IsHyperbolic (⋃ n, U n) →
    HasSphereGreen (⋃ n, U n) x →
    (∀ n, x ∈ U n → HasSphereGreen (U n) x) ∧
    (∀ y, Monotone (fun n => sphereGreen (U n) x y)) ∧
    TendstoLocallyUniformlyOn (fun n => sphereGreen (U n) x)
      (sphereGreen (⋃ n, U n) x) atTop (connectedComponentIn (⋃ n, U n) x \ {x})

def planeGreenCanonical : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, D12Complex.IsDomain U → Bornology.IsBounded U → x ∈ U →
    HasPlaneGreen U x ∧
    EqOn (planeGreen U x)
      (Specs.D12Complex.Ch14.CanonicalGreen.canonicalGreen_value U x) (U \ {x})

end YeChenII.PotentialSpec
