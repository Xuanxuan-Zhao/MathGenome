import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HarmonicRemoval

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.BubbleBase
open HarmonicDisk Geometry Extrinsic

variable {N : Manifold} (h : RiemannianMetric N)

def GradientThreshold (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ (u : Plane → N) c r, Small h u c r ε →
    ∀ x ∈ ball c (r / 2), r * Real.sqrt (2 * density h u x) ≤
      C * Real.sqrt (∫ y in ball c r, density h u y)

def FlatHarmonic (u : Plane → N) (U : Set Plane) : Prop :=
  ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u U ∧ ∀ x ∈ U, tension h u x = 0

/-- Stereographic charts from opposite poles with transition by unit inversion.
The Dirichlet energy in dimension two uses the flat chart density. -/
def Sphere (u : Plane → N) : Prop :=
  FlatHarmonic h u univ ∧ ∃ v : Plane → N, FlatHarmonic h v univ ∧
    ∀ x : Plane, x ≠ 0 → v x = u ((‖x‖ ^ 2)⁻¹ • x)

def mass (u : Plane → N) (U : Set Plane) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (density h u x)

def gap : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N) (ε : ℝ),
    GradientThreshold h ε → ∀ u, Sphere h u → (∃ x y, u x ≠ u y) →
      ENNReal.ofReal ε ≤ mass h u univ

/-- All derivatives including order zero, on compact subsets in domain coordinates. -/
def SmoothLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (u : ℕ → E → N) (v : E → N) : Prop :=
  ∃ (n : ℕ) (e : N → Ambient n), ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e ∧
    Topology.IsClosedEmbedding e ∧
    (∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) ∧
    ∀ K ⊆ U, IsCompact K → ∀ k : ℕ, TendstoUniformlyOn
      (fun j => iteratedFDeriv ℝ k (e ∘ u j)) (iteratedFDeriv ℝ k (e ∘ v)) atTop K

/-- Weak convergence tested on relatively compact continuity sets, allowing
escape of mass at infinity in the rescaled problem. -/
def Concentration {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (δ : ℝ) (B : ℝ≥0∞) (E : ℕ → Set X → ℝ≥0∞) (L : Set X → ℝ≥0∞)
    (S : Set X) : Prop :=
  S.Finite ∧ ∃ μ : Measure X, μ univ ≤ B ∧ S = {x | ENNReal.ofReal δ ≤ μ {x}} ∧
    (∀ U, MeasurableSet U → IsCompact (closure U) → μ (frontier U) = 0 →
      Tendsto (fun j => E j U) atTop (𝓝 (μ U))) ∧
    ∀ U, MeasurableSet U → Disjoint U S → μ U = L U

def PlaneCase (δ : ℝ) : Prop :=
  ∀ (u : ℕ → Plane → N) (c : ℕ → Plane) (r : ℕ → ℝ) (B : ℝ≥0∞), B ≠ ⊤ →
    (∀ K : Set Plane, IsCompact K → ∀ᶠ j in atTop, K ⊆ ball (c j) (r j)) →
    (∀ j, FlatHarmonic h (u j) (ball (c j) (r j)) ∧ mass h (u j) (ball (c j) (r j)) ≤ B) →
    ∃ (φ : ℕ → ℕ) (v : Plane → N) (S : Set Plane), StrictMono φ ∧ Sphere h v ∧
      mass h v univ ≤ B ∧ SmoothLimit Sᶜ (u ∘ φ) v ∧
      Concentration δ B (fun j U => mass h (u (φ j)) (U ∩ ball (c (φ j)) (r (φ j))))
        (mass h v) S

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

def SurfaceCase (δ : ℝ) : Prop :=
  ∀ (M : Manifold), Closed M → M.dim = 2 → ∀ (g : RiemannianMetric M)
    (P : ChartPartition M) (u : ℕ → M → N) (B : ℝ≥0∞), B ≠ ⊤ →
    (∀ j, MapEnergy.harmonic g h (u j) ∧ MapEnergy.energyIntegral g h (u j) P univ ≤ B) →
    ∃ (φ : ℕ → ℕ) (v : M → N) (S : Set M), StrictMono φ ∧ MapEnergy.harmonic g h v ∧
      MapEnergy.energyIntegral g h v P univ ≤ B ∧
      (∀ a : M, let e := extChartAt M.model a
        SmoothLimit (e.target ∩ e.symm ⁻¹' Sᶜ) (fun j => u (φ j) ∘ e.symm) (v ∘ e.symm)) ∧
      Concentration δ B (fun j => MapEnergy.energyIntegral g h (u (φ j)) P)
        (MapEnergy.energyIntegral g h v P) S

def compactness : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N),
    ∃ ε δ : ℝ, GradientThreshold h ε ∧ 0 < δ ∧ δ < ε ∧ SurfaceCase h δ ∧ PlaneCase h δ

end IndexGeometry.GEO12.BubbleBase
