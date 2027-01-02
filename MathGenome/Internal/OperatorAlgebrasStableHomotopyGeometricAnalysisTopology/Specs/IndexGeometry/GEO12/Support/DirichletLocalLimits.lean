import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry Pointed
local instance localLimitsMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M

def fixedInteriorLimit : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ u : ℕ → ℝ → M → ℝ,
    (∀ n, SmoothOnCylinder (Ico a b) D (u n)) →
    (∀ n t, t ∈ Ico a b → ∀ x ∈ D, HasDerivWithinAt (fun r => u n r x)
      (-laplacian (g t) (u n t) x + scalar (g t) x * u n t x) (Ico a b) t) →
    (∀ n t, t ∈ Ico a b → ∀ x ∈ D, 0 ≤ u n t x) →
    (∀ n t, t ∈ Ico a b → Integrable (u n t) ((V t).measure.μ.restrict D)) →
    (∀ n t, t ∈ Ico a b → (∫ x in D, u n t x ∂(V t).measure.μ) ≤ 1) →
    ∃ (σ : ℕ → ℕ) (v : ℝ → M → ℝ), StrictMono σ ∧ SmoothOnCylinder (Ico a b) D v ∧
      (∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => v r x)
        (-laplacian (g t) (v t) x + scalar (g t) x * v t x) (Ico a b) t) ∧
      ∀ t ∈ Ico a b, (∀ x ∈ D, Tendsto (fun i => u (σ i) t x) atTop (𝓝 (v t x))) ∧
        ∀ K : Set M, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ i, ∀ x ∈ K, |u (σ i) t x| ≤ B

def pointedInteriorLimit : Prop :=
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
    let F := fun n t (x : M) => v n t (C.map n x)
    (∀ s ∈ Ico a b, ∀ᶠ n in atTop, ContinuousOn (F n s) D) ∧
    ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (w : ℝ → M → ℝ), StrictMono τ ∧
        (∀ t ∈ Ico a b, ContinuousOn (w t) D ∧ ∀ K : Set M, IsCompact K → K ⊆ D →
          TendstoUniformlyOn (fun i => F (σ (τ i)) t) (w t) atTop K) ∧
        ∀ x : M, let e := extChartAt M.model x
          smoothLimitOn ((e.target ∩ e.symm ⁻¹' D) ×ˢ Ico a b)
            (fun i z => F (σ (τ i)) z.2 (e.symm z.1)) (fun z => w z.2 (e.symm z.1))

end IndexGeometry.GEO12.DirichletKernels
