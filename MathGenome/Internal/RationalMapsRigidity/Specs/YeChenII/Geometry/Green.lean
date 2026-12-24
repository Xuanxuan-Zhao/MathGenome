import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch14.CanonicalGreen
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory
open scoped ComplexConjugate ENNReal ContDiff
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian HarmonicOn
  HasNormalizedLogPole IsLeastPositiveGreen)
open YeChenII.DiskSpec (S planeArea sphericalDensity unitDisk)

noncomputable section

namespace YeChenII.GreenSpec

abbrev diskGreen_type := ℂ → ℂ → ℝ

/-- The disk kernel on the punctured disk, for a pole in the disk. -/
def diskGreen : diskGreen_type := fun a v =>
  Real.log ‖(1 - conj a * v) / (v - a)‖

abbrev diskGreenExtended_type := ℂ → ℂ → ℝ≥0∞

def diskGreenExtended : diskGreenExtended_type := by
  classical
  exact fun a v =>
    if a ∈ unitDisk ∧ v ∈ unitDisk then
      if v = a then ⊤ else ENNReal.ofReal (diskGreen a v)
    else 0

abbrev sphereChartRegion_type := SphereCoordinate → Set S → Set ℂ

/-- The part of an open set expressed in the indicated chart. -/
def sphereChartRegion : sphereChartRegion_type := fun c U =>
  (sphereCoordinate c).target ∩ (sphereCoordinate c).symm ⁻¹' U

abbrev SphereHarmonicOn_type := Set S → (S → ℝ) → Prop

def SphereHarmonicOn : SphereHarmonicOn_type := fun U u =>
  IsOpen U ∧ ∀ c : SphereCoordinate,
    HarmonicOn (sphereChartRegion c U) (u ∘ (sphereCoordinate c).symm)

abbrev HasSphereLogPole_type := Set S → S → (S → ℝ) → Prop

/-- In a chart containing the pole, subtract its coordinate to center the
chart. The sum with the logarithm extends harmonically across the pole. -/
def HasSphereLogPole : HasSphereLogPole_type := fun U x u =>
  ∃ c : SphereCoordinate, x ∈ (sphereCoordinate c).source ∧
    HasNormalizedLogPole (sphereChartRegion c U) (sphereCoordinate c x)
      (u ∘ (sphereCoordinate c).symm)

abbrev IsSpherePositiveGreen_type := Set S → S → (S → ℝ) → Prop

def IsSpherePositiveGreen : IsSpherePositiveGreen_type := fun U x u =>
  IsOpen U ∧ x ∈ U ∧
    SphereHarmonicOn (U \ {x}) u ∧ HasSphereLogPole U x u ∧
    ∀ y ∈ U \ {x}, 0 < u y

abbrev IsSphereLeastPositiveGreen_type := Set S → S → (S → ℝ) → Prop

def IsSphereLeastPositiveGreen : IsSphereLeastPositiveGreen_type := fun U x u =>
  IsSpherePositiveGreen U x u ∧
    ∀ v : S → ℝ, IsSpherePositiveGreen U x v → ∀ y ∈ U \ {x}, u y ≤ v y

abbrev HasSphereGreen_type := Set S → S → Prop

def HasSphereGreen : HasSphereGreen_type := fun U x =>
  IsOpen U ∧ x ∈ U ∧
    ∃ u : S → ℝ, IsSphereLeastPositiveGreen (connectedComponentIn U x) x u

abbrev HasPlaneGreen_type := Set ℂ → ℂ → Prop

def HasPlaneGreen : HasPlaneGreen_type := fun U x =>
  IsOpen U ∧ x ∈ U ∧
    ∃ u : ℂ → ℝ, IsLeastPositiveGreen (connectedComponentIn U x) x u

private def zeroExtendedGreen {X : Type} (punctured : Set X)
    (least : (X → ℝ) → Prop) : X → ℝ := by
  classical
  exact fun y =>
    if y ∈ punctured then
      if h : ∃ u, least u then Classical.choose h y else 0
    else 0

abbrev sphereGreen_type := Set S → S → S → ℝ

/-- The real representative of the least kernel, with zero filler at the
pole or when the kernel does not exist. -/
def sphereGreen : sphereGreen_type := fun U x y => by
  classical
  exact if IsOpen U then
    zeroExtendedGreen (connectedComponentIn U x \ {x})
      (IsSphereLeastPositiveGreen (connectedComponentIn U x) x) y
  else 0

abbrev planeGreen_type := Set ℂ → ℂ → ℂ → ℝ

/-- On the component of the pole this uses the canonical planar leastness
predicate. Values on the other components and off the open set are zero. -/
def planeGreen : planeGreen_type := fun U x y => by
  classical
  exact if IsOpen U then
    zeroExtendedGreen (connectedComponentIn U x \ {x})
      (IsLeastPositiveGreen (connectedComponentIn U x) x) y
  else 0

abbrev sphereGreenExtended_type := Set S → S → S → ℝ≥0∞

def sphereGreenExtended : sphereGreenExtended_type := by
  classical
  exact fun U x y =>
    if y = x ∧ HasSphereGreen U x then ⊤ else ENNReal.ofReal (sphereGreen U x y)

abbrev planeGreenExtended_type := Set ℂ → ℂ → ℂ → ℝ≥0∞

def planeGreenExtended : planeGreenExtended_type := by
  classical
  exact fun U x y =>
    if y = x ∧ HasPlaneGreen U x then ⊤ else ENNReal.ofReal (planeGreen U x y)

abbrev sphericalLaplacianIn_type := SphereCoordinate → (S → ℝ) → ℂ → ℝ

/-- The classical Laplace–Beltrami operator in a conformal coordinate
with length density (1 + |z|²)⁻¹. -/
def sphericalLaplacianIn : sphericalLaplacianIn_type := fun c u z =>
  (sphericalDensity z)⁻¹ ^ 2 * coordinateLaplacian (u ∘ (sphereCoordinate c).symm) z

abbrev HasPlaneGreenLaplacian_type := Set ℂ → ℂ → (ℂ → ℝ) → Prop

/-- The distributional identity −Δu = 2πδₓ restricted to U.
The right-hand side is zero if the coordinate region omits the pole. -/
def HasPlaneGreenLaplacian : HasPlaneGreenLaplacian_type := fun U x u => by
  classical
  exact LocallyIntegrableOn u U planeArea ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      -(∫ z in U, u z * coordinateLaplacian φ z ∂planeArea) =
        if x ∈ U then 2 * Real.pi * φ x else 0

abbrev HasSphereGreenLaplacian_type := Set S → S → (S → ℝ) → Prop

/-- In the distribution pairing the metric factors in Δ# and dA# cancel.
Test on each chart and include the mass only in a chart containing the pole. -/
def HasSphereGreenLaplacian : HasSphereGreenLaplacian_type := fun U x u => by
  classical
  exact ∀ c : SphereCoordinate,
    if x ∈ (sphereCoordinate c).source then
      HasPlaneGreenLaplacian (sphereChartRegion c U) (sphereCoordinate c x)
        (u ∘ (sphereCoordinate c).symm)
    else
      let V := sphereChartRegion c U
      let v := u ∘ (sphereCoordinate c).symm
      LocallyIntegrableOn v V planeArea ∧
        ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          -(∫ z in V, v z * coordinateLaplacian φ z ∂planeArea) = 0

end YeChenII.GreenSpec
