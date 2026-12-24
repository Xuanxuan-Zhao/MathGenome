import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace YeChenII.CoverdefsSpec

open DiskSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open Set

/-- The restriction to the two set subtypes is a surjective covering map. -/
def IsSurjectiveCoveringOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (p : X → Y) : Prop :=
  ∃ h : MapsTo p U V,
    Function.Surjective (fun x : U => (⟨p x, h x.property⟩ : V)) ∧
      IsCoveringMap (fun x : U => (⟨p x, h x.property⟩ : V))

/-- Around each source point there is a sheet with a holomorphic inverse. -/
def HasHolomorphicLocalInverses {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (holomorphicOn : Set Y → (Y → X) → Prop)
    (U : Set X) (V : Set Y) (p : X → Y) : Prop :=
  ∀ x ∈ U, ∃ (W : Set X) (Z : Set Y) (g : Y → X),
    IsOpen W ∧ IsOpen Z ∧ x ∈ W ∧ p x ∈ Z ∧ W ⊆ U ∧ Z ⊆ V ∧
    MapsTo p W Z ∧ MapsTo g Z W ∧ LeftInvOn g p W ∧ RightInvOn g p Z ∧
    holomorphicOn Z g

abbrev IsUnbranchedHolomorphicCover_type := Set S → Set S → (S → S) → Prop

def IsUnbranchedHolomorphicCover (U V : Set S) (p : S → S) : Prop :=
  SphereHolomorphicOn U p ∧ IsOpen V ∧ IsSurjectiveCoveringOn U V p ∧
    HasHolomorphicLocalInverses SphereHolomorphicOn U V p

abbrev IsPlaneSphereHolomorphicCover_type := Set ℂ → Set S → (ℂ → S) → Prop

def IsPlaneSphereHolomorphicCover (U : Set ℂ) (V : Set S) (p : ℂ → S) : Prop :=
  PlaneSphereHolomorphicOn U p ∧ IsOpen V ∧ IsSurjectiveCoveringOn U V p ∧
    HasHolomorphicLocalInverses SpherePlaneHolomorphicOn U V p

abbrev IsSpherePlaneHolomorphicCover_type := Set S → Set ℂ → (S → ℂ) → Prop

def IsSpherePlaneHolomorphicCover (U : Set S) (V : Set ℂ) (p : S → ℂ) : Prop :=
  SpherePlaneHolomorphicOn U p ∧ IsOpen V ∧ IsSurjectiveCoveringOn U V p ∧
    HasHolomorphicLocalInverses PlaneSphereHolomorphicOn U V p

abbrev IsPlaneHolomorphicCover_type := Set ℂ → Set ℂ → (ℂ → ℂ) → Prop

def IsPlaneHolomorphicCover (U V : Set ℂ) (p : ℂ → ℂ) : Prop :=
  HolomorphicOn U p ∧ IsOpen V ∧ IsSurjectiveCoveringOn U V p ∧
    HasHolomorphicLocalInverses HolomorphicOn U V p

abbrev IsPointedDiskCover_type := Set S → S → (ℂ → S) → Prop

/-- A cover of the component containing x, with the specified value at zero. -/
def IsPointedDiskCover (U : Set S) (x : S) (p : ℂ → S) : Prop :=
  x ∈ U ∧ IsPlaneSphereHolomorphicCover unitDisk (connectedComponentIn U x) p ∧
    p 0 = x

abbrev IsPlanePointedDiskCover_type := Set ℂ → ℂ → (ℂ → ℂ) → Prop

def IsPlanePointedDiskCover (U : Set ℂ) (x : ℂ) (p : ℂ → ℂ) : Prop :=
  x ∈ U ∧ IsPlaneHolomorphicCover unitDisk (connectedComponentIn U x) p ∧ p 0 = x

abbrev IsHyperbolic_type := Set S → Prop

def IsHyperbolic (U : Set S) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∃ p, IsPointedDiskCover U x p

abbrev IsPlaneHyperbolic_type := Set ℂ → Prop

def IsPlaneHyperbolic (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, ∃ p, IsPlanePointedDiskCover U x p

abbrev coveringRadius_type := Set S → S → ℝ

/-- The spherical covering radius, with value zero where a pointed cover does not exist. -/
def coveringRadius (U : Set S) (x : S) : ℝ := by
  classical
  exact if h : ∃ p, IsPointedDiskCover U x p then planeSphericalDeriv h.choose 0 else 0

abbrev planeCoveringRadius_type := Set ℂ → ℂ → ℝ

/-- The covering radius measured in Euclidean length on a plane domain. -/
def planeCoveringRadius (U : Set ℂ) (x : ℂ) : ℝ := by
  classical
  exact if h : ∃ p, IsPlanePointedDiskCover U x p then ‖deriv h.choose 0‖ else 0

abbrev hyperbolicDensity_type := Set S → S → ℝ

def hyperbolicDensity (U : Set S) (x : S) : ℝ :=
  2 / coveringRadius U x

abbrev planeHyperbolicDensity_type := Set ℂ → ℂ → ℝ

def planeHyperbolicDensity (U : Set ℂ) (x : ℂ) : ℝ :=
  2 / planeCoveringRadius U x

abbrev coveringRadiusIn_type := SphereCoordinate → Set S → ℂ → ℝ

/-- The covering radius in the Euclidean length of the indicated spherical coordinate. -/
def coveringRadiusIn (c : SphereCoordinate) (U : Set S) (z : ℂ) : ℝ :=
  coveringRadius U ((sphereCoordinate c).symm z) / sphericalDensity z

abbrev hyperbolicDensityIn_type := SphereCoordinate → Set S → ℂ → ℝ

/-- Density in the Euclidean length of the indicated spherical coordinate. -/
def hyperbolicDensityIn (c : SphereCoordinate) (U : Set S) (z : ℂ) : ℝ :=
  hyperbolicDensity U ((sphereCoordinate c).symm z) * sphericalDensity z

abbrev boundaryDistance_type := Set S → S → ℝ

def boundaryDistance (U : Set S) (x : S) : ℝ :=
  sphericalDistToSet x Uᶜ

abbrev planeBoundaryDistance_type := Set ℂ → ℂ → ℝ

def planeBoundaryDistance (U : Set ℂ) (x : ℂ) : ℝ :=
  Metric.infDist x Uᶜ

/-- Each step is a C¹ arc in one coordinate. The second entry accumulates weighted length. -/
def ChartLengthStep {X I : Type*} (U : Set X) (chartDomain : I → Set ℂ)
    (chartInv : I → ℂ → X) (density : I → ℂ → ℝ)
    (a b : X × ℝ≥0∞) : Prop :=
  ∃ (c : I) (γ : ℝ → ℂ),
    ContDiffOn ℝ 1 γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) (chartDomain c) ∧
    MapsTo (chartInv c ∘ γ) (Icc 0 1) U ∧
    a.1 = chartInv c (γ 0) ∧ b.1 = chartInv c (γ 1) ∧
    b.2 = a.2 + ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (density c (γ t) * ‖derivWithin γ (Icc 0 1) t‖)

/-- Infimum over piecewise C¹ paths, allowing a finite change of coordinates along the path. -/
def chartLengthDistance {X I : Type*} [TopologicalSpace X]
    (U : Set X) (chartDomain : I → Set ℂ) (chartInv : I → ℂ → X)
    (density : I → ℂ → ℝ) (x y : X) : ℝ≥0∞ := by
  classical
  exact if y ∈ connectedComponentIn U x then
    sInf {L | Relation.ReflTransGen (ChartLengthStep U chartDomain chartInv density)
      (x, 0) (y, L)}
  else ⊤

abbrev hyperbolicDistance_type := Set S → S → S → ℝ≥0∞

def hyperbolicDistance (U : Set S) (x y : S) : ℝ≥0∞ :=
  chartLengthDistance U (fun c => (sphereCoordinate c).target)
    (fun c z => (sphereCoordinate c).symm z) (fun c => hyperbolicDensityIn c U) x y

abbrev planeHyperbolicDistance_type := Set ℂ → ℂ → ℂ → ℝ≥0∞

def planeHyperbolicDistance (U : Set ℂ) (x y : ℂ) : ℝ≥0∞ :=
  chartLengthDistance U (fun _ : Unit => univ) (fun _ => id)
    (fun _ => planeHyperbolicDensity U) x y

abbrev hyperbolicArea_type := Set S → Measure S

def hyperbolicArea (U : Set S) : Measure S :=
  sphericalArea.withDensity (fun x => ENNReal.ofReal ((hyperbolicDensity U x) ^ 2))

abbrev planeHyperbolicArea_type := Set ℂ → Measure ℂ

def planeHyperbolicArea (U : Set ℂ) : Measure ℂ :=
  planeArea.withDensity (fun x => ENNReal.ofReal ((planeHyperbolicDensity U x) ^ 2))

abbrev hyperbolicAreaIn_type := SphereCoordinate → Set S → Measure ℂ

def hyperbolicAreaIn (c : SphereCoordinate) (U : Set S) : Measure ℂ :=
  (planeArea.restrict (sphereCoordinate c).target).withDensity
    (fun z => ENNReal.ofReal ((hyperbolicDensityIn c U z) ^ 2))

abbrev HasSeparatedComplementTriples_type := Set (Set S) → Prop

def HasSeparatedComplementTriples (𝒰 : Set (Set S)) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ U ∈ 𝒰, ∃ a ∈ Uᶜ, ∃ b ∈ Uᶜ, ∃ c ∈ Uᶜ,
    σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c

abbrev IsUniformlyThick_type := Set (Set S) → Prop

def IsUniformlyThick (𝒰 : Set (Set S)) : Prop :=
  HasSeparatedComplementTriples 𝒰 ∧
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ ∀ U ∈ 𝒰, IsOpen U ∧ ∀ x ∈ U,
      l * coveringRadius U x ≤ boundaryDistance U x ∧
        boundaryDistance U x ≤ h * coveringRadius U x

abbrev IsUniformlyPerfect_type := Set (Set S) → Prop

def IsUniformlyPerfect (ℰ : Set (Set S)) : Prop :=
  ∃ θ r₀ : ℝ, 0 < θ ∧ 0 < r₀ ∧ ∀ E ∈ ℰ, IsCompact E ∧
    ∀ a ∈ E, ∀ r : ℝ, 0 < r → r < r₀ → ∃ b ∈ E,
      θ * r ≤ sphericalDist a b ∧ sphericalDist a b ≤ r

end YeChenII.CoverdefsSpec
