import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Topology.EMetricSpace.BoundedVariation

open Set MeasureTheory
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Chordal (chordal stereographic Euclidean3)
open YeChenII.DiskSpec

namespace YeChenII.SphereMetricSpec

def sphericalMetric_type : Prop :=
  ∃ m : MetricSpace S,
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S) ∧
    (∀ x y, @dist S m.toDist x y = sphericalDist x y) ∧
    @CompactSpace S m.toUniformSpace.toTopologicalSpace

def sphericalChordalBounds_type : Prop :=
  ∀ x y : S, chordal x y = Real.sin (sphericalDist x y) ∧
    2 / Real.pi * sphericalDist x y ≤ chordal x y ∧
    chordal x y ≤ sphericalDist x y

def sphericalDiameter_type : Prop :=
  sphericalDiam univ = Real.pi / 2

/-- Every pair of points is joined by an arc parametrized by spherical length. -/
def sphericalGeodesic_type : Prop :=
  ∀ x y : S, ∃ γ : ℝ → S, γ 0 = x ∧ γ (sphericalDist x y) = y ∧
    ∀ s ∈ Icc 0 (sphericalDist x y), ∀ t ∈ Icc 0 (sphericalDist x y),
      sphericalDist (γ s) (γ t) = |s - t|

/-- Distance is the minimum of the lengths of continuous paths between the endpoints. -/
def sphericalIntrinsicDistance_type : Prop :=
  ∀ (m : MetricSpace S) (_hm : ∀ x y, @dist S m.toDist x y = sphericalDist x y),
    ∀ x y, IsLeast
      {L : ℝ≥0∞ | ∃ γ : ℝ → S,
        @ContinuousOn ℝ S inferInstance m.toUniformSpace.toTopologicalSpace γ (Icc 0 1) ∧
        γ 0 = x ∧ γ 1 = y ∧ L =
          @eVariationOn ℝ inferInstance S m.toUniformSpace.toTopologicalSpace
            (@PseudoEMetricSpace.toWeakPseudoEMetricSpace S m.toPseudoMetricSpace.toPseudoEMetricSpace)
            γ (Icc 0 1)}
      (ENNReal.ofReal (sphericalDist x y))

/-- Spherical metric speed is half the Euclidean speed in the unit sphere. -/
def sphericalMetricSpeed_type : Prop :=
  ∀ (γ : ℝ → S) (a : ℝ) (v : Euclidean3),
    HasDerivAt (stereographic ∘ γ) v a →
      Filter.Tendsto (fun t : ℝ => sphericalDist (γ t) (γ a) / |t - a|)
        (𝓝[≠] a) (𝓝 (‖v‖ / 2))

/-- The two standard plane parametrizations have the same spherical length element.
The factor of two converts from the paper's metric to the unit sphere's speed. -/
def sphericalLineElement_type : Prop :=
  ∀ (w v : ℂ), ∀ P ∈ ({sphereFinite, D12Complex.infinityParametrization} : Set (ℂ → S)),
    ∃ V : Euclidean3,
      HasDerivAt (fun t : ℝ => stereographic (P (w + t • v))) V 0 ∧
      ‖V‖ / 2 = ‖v‖ / (1 + ‖w‖ ^ 2)

def rotationAt_isometry_type : Prop :=
  ∀ c u x, Function.Bijective (rotationAt c u x) ∧
    ∀ p q, sphericalDist (rotationAt c u x p) (rotationAt c u x q) = sphericalDist p q

def physicalChart_dist_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source →
    ∀ r : ℝ, 0 < r → ∀ Z, sphericalDist x (A c u x r Z) = Real.arctan (r * ‖Z‖)

/-- This also specifies the pullback length element for physical charts. -/
def physicalChart_lineElement_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source →
    ∀ r : ℝ, 0 < r → ∀ (Z V : ℂ),
      ∃ W : Euclidean3,
        HasDerivAt (fun t : ℝ => stereographic (A c u x r (Z + t • V))) W 0 ∧
        ‖W‖ / 2 = r * ‖V‖ / (1 + r ^ 2 * ‖Z‖ ^ 2)

def physicalChart_disk_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source →
    ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 ≤ t → t < Real.pi / 2 →
      A c u x r '' disk 0 (Real.tan t / r) = sphericalDisk x t

def physicalChart_area_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source →
    ∀ r : ℝ, 0 < r → ∀ U : Set ℂ, MeasurableSet U →
      sphericalArea (A c u x r '' U) =
        ∫⁻ Z in U, ENNReal.ofReal (r ^ 2 / (1 + r ^ 2 * ‖Z‖ ^ 2) ^ 2) ∂planeArea

/-- Spherical null sets in a physical chart are exactly the planar null sets. -/
def physicalChart_null_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source →
    ∀ r : ℝ, 0 < r → ∀ U : Set ℂ,
      sphericalArea (A c u x r '' U) = 0 ↔ planeArea U = 0

def sphericalArea_total_type : Prop :=
  sphericalArea univ = ENNReal.ofReal Real.pi

def sphericalArea_disk_type : Prop :=
  ∀ x t, 0 ≤ t → t ≤ Real.pi / 2 →
    sphericalArea (sphericalDisk x t) = ENNReal.ofReal (Real.pi * Real.sin t ^ 2)

/-- Change of variables for nonnegative integrands in physical charts. -/
def physicalChart_lintegral_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source →
    ∀ r : ℝ, 0 < r → ∀ U : Set ℂ, MeasurableSet U →
      ∀ f : S → ℝ≥0∞, Measurable f →
        (∫⁻ z in A c u x r '' U, f z ∂sphericalArea) =
          ∫⁻ Z in U,
            f (A c u x r Z) * ENNReal.ofReal (r ^ 2 / (1 + r ^ 2 * ‖Z‖ ^ 2) ^ 2) ∂planeArea

def sphericalArea_disk_bounds_type : Prop :=
  ∀ x t, 0 ≤ t → t ≤ Real.pi / 2 →
    ENNReal.ofReal ((4 / Real.pi) * t ^ 2) ≤ sphericalArea (sphericalDisk x t) ∧
      sphericalArea (sphericalDisk x t) ≤ ENNReal.ofReal (Real.pi * t ^ 2)

/-- Packing estimate for balls of equal radius with pairwise separated centers. -/
def sphericalPacking_type : Prop :=
  ∀ (x : S) (R ρ : ℝ) (centers : Finset S), 0 < ρ → 0 ≤ R → R + ρ ≤ Real.pi / 2 →
    (∀ y ∈ centers, y ∈ sphericalDisk x R) →
    (∀ y ∈ centers, ∀ z ∈ centers, y ≠ z → 2 * ρ ≤ sphericalDist y z) →
    (centers.card : ℝ) ≤ (Real.pi ^ 2 / 4) * ((R + ρ) / ρ) ^ 2

/-- Spherical metric speed for a real-parameter curve in either standard chart. -/
def sphericalChartSpeed_type : Prop :=
  ∀ P ∈ ({sphereFinite, D12Complex.infinityParametrization} : Set (ℂ → S)),
    ∀ (z : ℝ → ℂ) (a : ℝ) (v : ℂ), HasDerivAt z v a →
      Filter.Tendsto (fun t => sphericalDist (P (z t)) (P (z a)) / |t - a|)
        (𝓝[≠] a) (𝓝 (‖v‖ / (1 + ‖z a‖ ^ 2)))

/-- Spherical metric speed for a real-parameter curve in a physical chart. -/
def physicalChartSpeed_type : Prop :=
  ∀ c u x, x ∈ (sphereCoordinate c).source → ∀ r : ℝ, 0 < r →
    ∀ (z : ℝ → ℂ) (a : ℝ) (v : ℂ), HasDerivAt z v a →
      Filter.Tendsto (fun t => sphericalDist (A c u x r (z t)) (A c u x r (z a)) / |t - a|)
        (𝓝[≠] a) (𝓝 (r * ‖v‖ / (1 + r ^ 2 * ‖z a‖ ^ 2)))

end YeChenII.SphereMetricSpec
