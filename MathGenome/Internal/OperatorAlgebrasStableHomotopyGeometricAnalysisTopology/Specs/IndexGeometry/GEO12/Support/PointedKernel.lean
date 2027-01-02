import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels

noncomputable section
open MeasureTheory Set Filter Topology
namespace IndexGeometry.GEO12.PointedKernel
open RicciFlow Geometry Pointed DirichletKernels

local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : ℝ → RiemannianMetric M}

/-- A cofinal increasing family of smooth relatively compact domains. -/
structure Exhaustion (q : M) (D : ℕ → Set M) : Prop where
  domain : ∀ j, Domain (D j) q
  nested : Monotone D
  covers : ∀ K : Set M, IsCompact K → ∀ᶠ j in atTop, K ⊆ D j

/-- Radius L is uniform over the entire strip. The mass estimate already
holds on a compact part of the transition ball for large finite domains. -/
def MassBound (V : ∀ t, Volume (g t)) (a b : ℝ) (q : M)
    (D : ℕ → Set M) (u : ℕ → ℝ → M → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∀ᶠ j in atTop, ∀ t ∈ Ico a b,
    ∃ K : Set M, IsCompact K ∧ K ⊆ D j ∧
      (∀ x ∈ K, distance (g t) q x ≤ ENNReal.ofReal (2 * L)) ∧
      1 - c * (b-t) / L ≤ ∫ x in K, u j t x ∂(V t).measure.μ

structure MinimalKernel (V : ∀ t, Volume (g t)) (a b : ℝ) (q : M)
    (k : ℝ → M → ℝ) : Prop where
  fundamental : Fundamental V univ a b q k
  mass : ∀ t ∈ Ico a b, (∫ x, k t x ∂(V t).measure.μ) = 1
  exhaustion : ∃ (D : ℕ → Set M) (u : ℕ → ℝ → M → ℝ),
    Exhaustion q D ∧ (∀ j, Kernel V (D j) a b q (u j)) ∧ MassBound V a b q D u ∧
    ∀ t ∈ Ico a b, ∀ x : M,
      Monotone (fun j => (D j).indicator (u j t) x) ∧
      Tendsto (fun j => (D j).indicator (u j t) x) atTop (𝓝 (k t x))

/-- Pointwise convergence with continuous spatial limit suffices, in particular
this tests every smooth local subsequential limit away from the terminal pole. -/
def result : Prop :=
  ∀ {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n}
    (C : Comparison q p) (a b : ℝ), a < b → M.model.boundary M = ∅ →
    ∀ (g : ℝ → RiemannianMetric M) (G : ∀ n, ℝ → RiemannianMetric (A n)),
    IsFlow g (Icc a b) → (∀ t ∈ Icc a b, completeMetric (g t)) →
    (∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ B) →
    (∀ n, Closed (A n) ∧ ConnectedSpace (A n) ∧ IsFlow (G n) (Icc a b)) →
    flowAlong C (fun _ => Icc a b) G (Icc a b) g →
    ∀ (V : ∀ t, Volume (g t)) (W : ∀ n t, Volume (G n t))
      (v : ∀ n, ℝ → A n → ℝ), (∀ n, KernelCompact.Kernel (W n) a b (p n) (v n)) →
    ∃ k, MinimalKernel V a b q k ∧
      ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ U : ℝ → M → ℝ,
      (∀ t ∈ Ico a b, Continuous (U t) ∧ ∀ x : M,
        Tendsto (fun i => v (σ i) t (C.map (σ i) x)) atTop (𝓝 (U t x))) →
      ∀ t ∈ Ico a b, (∀ x, k t x ≤ U t x) ∧ U t = k t

end IndexGeometry.GEO12.PointedKernel
