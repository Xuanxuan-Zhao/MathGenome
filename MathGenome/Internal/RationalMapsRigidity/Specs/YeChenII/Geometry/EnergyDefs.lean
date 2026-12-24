import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs
import Mathlib.MeasureTheory.VectorMeasure.Integral

open Set MeasureTheory
open scoped ENNReal ContDiff
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian)

noncomputable section

namespace YeChenII.EnergySpec

open DiskSpec (S planeArea)
open GreenSpec (sphereChartRegion HasSphereGreen sphereGreen sphereGreenExtended)

/-- Transfer a plane test to the sphere, extending it by zero outside the chart. -/
abbrev sphereChartTest_type := SphereCoordinate → (ℂ → ℝ) → S → ℝ

def sphereChartTest : sphereChartTest_type := fun c φ =>
  (sphereCoordinate c).source.indicator (φ ∘ sphereCoordinate c)

abbrev HasSphereChargeOn_type := Set S → (S → ℝ) → SignedMeasure S → Prop

/-- Distributional charge, normalized as `-Δu/(2π)`. The conformal
factors in the spherical Laplacian and the spherical area cancel. -/
def HasSphereChargeOn : HasSphereChargeOn_type := fun U u ν =>
  IsOpen U ∧ ∀ c : SphereCoordinate,
    let V := sphereChartRegion c U
    let v := u ∘ (sphereCoordinate c).symm
    LocallyIntegrableOn v V planeArea ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      -(∫ z in V, v z * coordinateLaplacian φ z ∂planeArea) / (2 * Real.pi) =
        ∫ᵛ p, sphereChartTest c φ p ∂<•ν

abbrev HasSphereCharge_type := (S → ℝ) → SignedMeasure S → Prop

def HasSphereCharge : HasSphereCharge_type := HasSphereChargeOn univ

abbrev SphereWeakGradient_type := (S → ℝ) →
  (SphereCoordinate → ℂ → ℝ) → (SphereCoordinate → ℂ → ℝ) → Prop

def SphereWeakGradient : SphereWeakGradient_type := fun u dx dy =>
  ∀ c : SphereCoordinate,
    QcSpec.HasW12Derivatives (sphereChartRegion c univ)
      (u ∘ (sphereCoordinate c).symm) (dx c) (dy c)

abbrev HasFiniteDirichletEnergy_type := (S → ℝ) → Prop

def HasFiniteDirichletEnergy : HasFiniteDirichletEnergy_type := fun u =>
  Continuous u ∧ ∃ dx dy, SphereWeakGradient u dx dy ∧
    MemLp (dx .finite) 2 planeArea ∧ MemLp (dy .finite) 2 planeArea

abbrev dirichletPairingFrom_type := (ℂ → ℝ) → (ℂ → ℝ) → (ℂ → ℝ) → (ℂ → ℝ) → ℝ

/-- The integral uses the finite chart. The point at infinity has area zero,
and the metric factors in the Dirichlet integral cancel in the chart. -/
def dirichletPairingFrom : dirichletPairingFrom_type := fun ux uy vx vy =>
  (∫ z, ux z * vx z + uy z * vy z ∂planeArea) / (2 * Real.pi)

private def finiteChartGradient (u : S → ℝ) : (ℂ → ℝ) × (ℂ → ℝ) := by
  classical
  exact if h : HasFiniteDirichletEnergy u then
    let hx := Classical.choose_spec h.2
    ((Classical.choose h.2) .finite, (Classical.choose hx) .finite)
  else (0, 0)

abbrev dirichletPairing_type := (S → ℝ) → (S → ℝ) → ℝ

def dirichletPairing : dirichletPairing_type := fun u v =>
  dirichletPairingFrom (finiteChartGradient u).1 (finiteChartGradient u).2
    (finiteChartGradient v).1 (finiteChartGradient v).2

abbrev HasBoundaryVanishingGreen_type := Set S → S → Prop

/-- The kernel is already extended by zero off the pole component. Requiring
continuity away from its pole imposes precisely the zero boundary limit in addition
to the continuity furnished by harmonicity in the punctured component. -/
def HasBoundaryVanishingGreen : HasBoundaryVanishingGreen_type := fun U x =>
  HasSphereGreen U x ∧ ContinuousOn (sphereGreen U x) ({x}ᶜ)

abbrev greenSuperlevel_type := Set S → S → ℝ → Set S

def greenSuperlevel : greenSuperlevel_type := fun U x M =>
  {y | ENNReal.ofReal M < sphereGreenExtended U x y}

abbrev greenAboveHeight_type := Set S → S → ℝ → S → ℝ

/-- At nonnegative heights the real representative of the zero extension of
`(G - M)₊`. Its filler at the logarithmic pole is immaterial to integration. -/
def greenAboveHeight : greenAboveHeight_type := fun U x M y =>
  max (sphereGreen U x y - M) 0

abbrev IsGreenHarmonicMeasure_type := Set S → S → ℝ → Measure S → Prop

def IsGreenHarmonicMeasure : IsGreenHarmonicMeasure_type := fun U x M μ =>
  ∃ _ : IsProbabilityMeasure μ,
    μ (frontier (greenSuperlevel U x M))ᶜ = 0 ∧
      HasSphereCharge (greenAboveHeight U x M)
        ((Measure.dirac x).toSignedMeasure - μ.toSignedMeasure)

abbrev greenHarmonicMeasure_type := Set S → S → ℝ → Measure S

/-- Height zero gives harmonic measure of the component of the pole. -/
def greenHarmonicMeasure : greenHarmonicMeasure_type := by
  classical
  exact fun U x M =>
    if h : ∃ μ, IsGreenHarmonicMeasure U x M μ then Classical.choose h else 0

def greenSuperlevel_zero_type : Prop :=
  ∀ (U : Set S) (x : S), HasSphereGreen U x →
    greenSuperlevel U x 0 = connectedComponentIn U x

def isGreenHarmonicMeasure_unique_type : Prop :=
  ∀ (U : Set S) (x : S) (M : ℝ) (μ ν : Measure S),
    IsGreenHarmonicMeasure U x M μ → IsGreenHarmonicMeasure U x M ν → μ = ν

abbrev harmonicMeasure_type := Set S → S → Measure S

/-- Harmonic measure at the pole of the boundary-vanishing Green domain. -/
def harmonicMeasure : harmonicMeasure_type := fun U x => greenHarmonicMeasure U x 0

def harmonicMeasure_poleComponent_type : Prop :=
  ∀ (U : Set S) (x : S), HasSphereGreen U x →
    harmonicMeasure U x = greenHarmonicMeasure (connectedComponentIn U x) x 0

def greenAboveHeight_zero_type : Prop :=
  ∀ (U : Set S) (x : S), HasSphereGreen U x →
    EqOn (greenAboveHeight U x 0) (sphereGreen U x) ({x}ᶜ)

def greenHarmonicMeasure_of_exists_type : Prop :=
  ∀ {U : Set S} {x : S} {M : ℝ}, (∃ μ, IsGreenHarmonicMeasure U x M μ) →
    IsGreenHarmonicMeasure U x M (greenHarmonicMeasure U x M)

def dirichletPairing_eq_of_gradients_type : Prop :=
  ∀ {u v : S → ℝ} {ux uy vx vy : SphereCoordinate → ℂ → ℝ},
    HasFiniteDirichletEnergy u → HasFiniteDirichletEnergy v →
    SphereWeakGradient u ux uy → SphereWeakGradient v vx vy →
    dirichletPairing u v = dirichletPairingFrom (ux .finite) (uy .finite)
      (vx .finite) (vy .finite)

end YeChenII.EnergySpec
