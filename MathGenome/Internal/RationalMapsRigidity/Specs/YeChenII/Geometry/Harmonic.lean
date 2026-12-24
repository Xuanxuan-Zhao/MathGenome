import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch13.LocalConjugateRegularity

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open D12Complex
open YeChenII.DiskSpec (S unitDisk unitCircle planeArea)
open YeChenII.GreenSpec

namespace YeChenII.HarmonicSpec

def chartRegionOpen : Prop :=
  ∀ (U : Set S), IsOpen U → ∀ c : SphereCoordinate, IsOpen (sphereChartRegion c U)

def laplacianPullback : Prop :=
  ∀ (U V : Set ℂ) (u : ℂ → ℝ) (F : ℂ → ℂ),
    IsOpen U → ContDiffOn ℝ 2 u U → D12Complex.HolomorphicOn V F →
    MapsTo F V U → ∀ z ∈ V,
    coordinateLaplacian (u ∘ F) z = ‖deriv F z‖ ^ 2 * coordinateLaplacian u (F z)

def harmonicPullback : Prop :=
  ∀ (U V : Set ℂ) (u : ℂ → ℝ) (F : ℂ → ℂ),
    HarmonicOn U u → D12Complex.HolomorphicOn V F → MapsTo F V U →
    HarmonicOn V (u ∘ F)

def sphereHarmonicLocal : Prop :=
  ∀ (U : Set S) (u : S → ℝ), IsOpen U →
    (SphereHarmonicOn U u ↔
      ∀ x ∈ U, ∃ c : SphereCoordinate, x ∈ (sphereCoordinate c).source ∧
        ∃ r : ℝ, 0 < r ∧ ball (sphereCoordinate c x) r ⊆ sphereChartRegion c U ∧
          HarmonicOn (ball (sphereCoordinate c x) r) (u ∘ (sphereCoordinate c).symm))

def sphereLocalConjugate : Prop :=
  ∀ (U : Set S) (u : S → ℝ), SphereHarmonicOn U u →
    ∀ (c : SphereCoordinate) (z : ℂ), z ∈ sphereChartRegion c U →
      ∃ r : ℝ, 0 < r ∧ ball z r ⊆ sphereChartRegion c U ∧
        ∃ v : ℂ → ℝ, HarmonicOn (ball z r) v ∧
          HarmonicConjugateOn (ball z r) (u ∘ (sphereCoordinate c).symm) v

def sphereHarnackCompact : Prop :=
  ∀ (U : Set S), IsOpen U → IsConnected U → ∀ a ∈ U,
    ∀ K : Set S, IsCompact K → K ⊆ U →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : S → ℝ),
        SphereHarmonicOn U u → (∀ x ∈ U, 0 ≤ u x) →
        ∀ x ∈ K, C⁻¹ * u a ≤ u x ∧ u x ≤ C * u a

def sphereHarnackConvergence : Prop :=
  ∀ (U : Set S) (u : ℕ → S → ℝ), IsOpen U → IsConnected U →
    (∀ n, SphereHarmonicOn U (u n)) → (∀ x ∈ U, Monotone (fun n => u n x)) →
    ∀ a ∈ U,
    (BddAbove (range (fun n => u n a)) ∧
      ∃ v : S → ℝ, SphereHarmonicOn U v ∧
        ∀ K : Set S, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K) ∨
    (¬ BddAbove (range (fun n => u n a)) ∧
      ∀ K : Set S, IsCompact K → K ⊆ U → ∀ T : ℝ,
        ∀ᶠ n in atTop, ∀ x ∈ K, T < u n x)

def sphereStrongMaximum : Prop :=
  ∀ (U : Set S) (u : S → ℝ), IsConnected U → SphereHarmonicOn U u →
    ∀ a ∈ U, (∀ x ∈ U, u x ≤ u a) → ∀ x ∈ U, u x = u a

def sphereBoundaryMaximum : Prop :=
  ∀ (U : Set S) (u : S → ℝ) (M : ℝ), IsConnected U → U ≠ univ →
    SphereHarmonicOn U u →
    (∀ x ∈ frontier U, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[U] x, u y ≤ M + ε) →
    ∀ x ∈ U, u x ≤ M

def sphereRemovable : Prop :=
  ∀ (U : Set S) (x : S) (u : S → ℝ), IsOpen U → x ∈ U →
    SphereHarmonicOn (U \ {x}) u →
    (∃ M : ℝ, ∀ᶠ y in 𝓝[U \ {x}] x, |u y| ≤ M) →
    ∃ v : S → ℝ, SphereHarmonicOn U v ∧ EqOn v u (U \ {x}) ∧
      ∀ w : S → ℝ, SphereHarmonicOn U w → EqOn w u (U \ {x}) → EqOn w v U

def diskGreenPole : Prop :=
  ∀ a ∈ unitDisk, HasNormalizedLogPole unitDisk a (diskGreen a)

def diskGreenPositive : Prop :=
  ∀ a ∈ unitDisk, ∀ z ∈ unitDisk \ {a}, 0 < diskGreen a z

def diskGreenHarmonic : Prop :=
  ∀ a ∈ unitDisk, HarmonicOn (unitDisk \ {a}) (diskGreen a)

def diskGreenInvariant : Prop :=
  ∀ F : ℂ → ℂ, IsBiholomorphism unitDisk unitDisk F →
    ∀ a ∈ unitDisk, ∀ z ∈ unitDisk \ {a}, diskGreen (F a) (F z) = diskGreen a z

def diskGreenBoundary : Prop :=
  ∀ a ∈ unitDisk, ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ unitDisk, r < ‖z‖ → |diskGreen a z| < ε

def logarithmicNormalization : Prop :=
  ∀ a : ℂ, HasPlaneGreenLaplacian univ a (fun z => -Real.log ‖z - a‖)

def planeGreenLaplacian : Prop :=
  ∀ (U : Set ℂ) (x : ℂ), HasPlaneGreen U x →
    HasPlaneGreenLaplacian U x (planeGreen U x)

def sphereGreenLaplacian : Prop :=
  ∀ (U : Set S) (x : S), HasSphereGreen U x →
    HasSphereGreenLaplacian U x (sphereGreen U x)

end YeChenII.HarmonicSpec
