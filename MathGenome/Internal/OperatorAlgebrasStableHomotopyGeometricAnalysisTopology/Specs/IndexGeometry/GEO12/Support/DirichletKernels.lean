import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry Pointed
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : ℝ → RiemannianMetric M}

/-- Smooth boundary in an ambient manifold without boundary, described by local
regular defining functions. Disconnected open sets are allowed. -/
structure Domain (D : Set M) (q : M) : Prop where
  ambient : M.model.boundary M = ∅
  opened : IsOpen D
  compact : IsCompact (closure D)
  pole : q ∈ D
  regular : ∀ x ∈ frontier D, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ f : M → ℝ, ScalarOn M U f ∧ f x = 0 ∧ mfderiv M.model 𝓘(ℝ, ℝ) f x ≠ 0 ∧
      ∀ y ∈ U, (y ∈ D ↔ 0 < f y)

def Test (D : Set M) (φ : M → ℝ) :=
  ScalarOn M univ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

def SmoothOnCylinder (I : Set ℝ) (D : Set M) (u : ℝ → M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry u) (I ×ˢ D)

def ZeroBoundary (I : Set ℝ) (D : Set M) (u : ℝ → M → ℝ) :=
  ContinuousOn (Function.uncurry u) (I ×ˢ closure D) ∧
  ∀ t ∈ I, ∀ x ∈ frontier D, u t x = 0

def Adjoint (g : ℝ → RiemannianMetric M) (D : Set M) (s b : ℝ)
    (φ : M → ℝ) (h : ℝ → M → ℝ) :=
  ZeroBoundary (Icc s b) D h ∧ EqOn (h s) φ D ∧ SmoothOnCylinder (Ioc s b) D h ∧
    ∀ t ∈ Ioc s b, ∀ x ∈ D, HasDerivWithinAt (fun r => h r x)
      (laplacian (g t) (h t) x) (Ioc s b) t

def Fundamental (V : ∀ t, Volume (g t)) (D : Set M) (a b : ℝ)
    (q : M) (u : ℝ → M → ℝ) :=
  SmoothOnCylinder (Ico a b) D u ∧
  (∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
    (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t) ∧
  (∀ t ∈ Ico a b, ∀ x ∈ D, 0 ≤ u t x) ∧
  ∀ φ, Test D φ → Tendsto (fun t => ∫ x in D, φ x * u t x ∂(V t).measure.μ)
    (𝓝[<] b) (𝓝 (φ q))

structure Kernel (V : ∀ t, Volume (g t)) (D : Set M) (a b : ℝ)
    (q : M) (u : ℝ → M → ℝ) : Prop where
  fundamental : Fundamental V D a b q u
  boundary : ZeroBoundary (Ico a b) D u
  integrable : ∀ t ∈ Ico a b, Integrable (u t) ((V t).measure.μ.restrict D)
  adjoint : ∀ s ∈ Ico a b, ∀ φ, Test D φ → ∃ h, Adjoint g D s b φ h
  pairing : ∀ s ∈ Ico a b, ∀ φ, Test D φ → ∀ h, Adjoint g D s b φ h →
    (∫ x in D, φ x * u s x ∂(V s).measure.μ) = h b q

def construction : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∃ u, Kernel V D a b q u ∧ ∀ t ∈ Ico a b,
      (∫ x in D, u t x ∂(V t).measure.μ) ≤ 1 ∧
      (IsPreconnected D → ∀ x ∈ D, 0 < u t x)

def comparison : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (q : M) (D E : Set M),
    Domain D q → D ⊆ E → IsOpen E → ∀ u v,
    Kernel V D a b q u → Fundamental V E a b q v →
    ∀ t ∈ Ico a b, ∀ x ∈ D, u t x ≤ v t x

def uniqueness : Prop :=
  ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}
    {V : ∀ t, Volume (g t)} {q : M} {D : Set M}, Domain D q → ∀ u v,
    Kernel V D a b q u → Kernel V D a b q v →
    ∀ t ∈ Ico a b, EqOn (u t) (v t) D

/-- The marked maps send q to the terminal poles. The coefficient tests include
time b, while the kernel tests exclude it. -/
def convergence : Prop :=
  ∀ {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n}
    (C : Comparison q p) (a b : ℝ), a < b →
    ∀ (g : ℝ → RiemannianMetric M) (G : ∀ n, ℝ → RiemannianMetric (A n)),
    IsFlow g (Icc a b) → (∀ᶠ n in atTop, IsFlow (G n) (Icc a b)) →
    flowAlong C (fun _ => Icc a b) G (Icc a b) g →
    ∀ (D : Set M), Domain D q →
    ∀ (V : ∀ t, Volume (g t)) (W : ∀ n t, Volume (G n t))
      (u : ℝ → M → ℝ) (v : ∀ n, ℝ → A n → ℝ),
    Kernel V D a b q u →
    (∀ᶠ n in atTop, Kernel (W n) (C.map n '' D) a b (p n) (v n)) →
    ∀ x : M, let e := extChartAt M.model x
    smoothLimitOn ((e.target ∩ e.symm ⁻¹' D) ×ˢ Ico a b)
      (fun n z => v n z.2 (C.map n (e.symm z.1))) (fun z => u z.2 (e.symm z.1))

end IndexGeometry.GEO12.DirichletKernels
