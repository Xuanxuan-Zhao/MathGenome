import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Maximum

open Set
namespace IndexGeometry.GEO12.Parabolic

/-- Uniform upper bound independent of the point and of time up to the open endpoint. -/
def TailBound {X : Type} (u : ℝ → X → ℝ) (s T : ℝ) : Prop :=
  ∃ B : ℝ, ∀ t ∈ Ico s T, ∀ x, u t x ≤ B

/-- Scalar Bernstein principle. Take y m to be the squared norm of the
m-th covariant derivative, with A the evolving spatial directions for Δ.
The estimate uses only nonnegativity, continuity and the indicated classical
directional derivatives. No upper bound at the terminal time is required. -/
def bernsteinSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] (T : ℝ) (A : Field X)
    (y : ℕ → ℝ → X → ℝ),
    (∀ m, ContinuousOn (Function.uncurry (y m)) (Ico 0 T ×ˢ univ)) →
    (∀ m t, t ∈ Ico 0 T → ∀ x, 0 ≤ y m t x) →
    TailBound (y 0) 0 T →
    (∀ m s, 0 ≤ s → s < T → (∀ k < m, TailBound (y k) s T) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo s T, ∀ x,
        Regular (A t x) (y m t) ∧ ∃ d,
          HasDerivWithinAt (fun r => y m r x) d (Iio t) t ∧
          d - L (A t x) (y m t) ≤ C * (1 + y m t x) - 2 * y (m+1) t x) →
    ∀ m s, 0 < s → TailBound (y m) s T

/-- The scalar inequality for the evolving Laplace–Beltrami operator.
The slices may be the squared norms of the successive tensor derivatives. -/
def metricBernsteinSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (T : ℝ) (g : ℝ → RiemannianMetric M)
    (y : ℕ → ℝ → M → ℝ),
    (∀ m, ContinuousOn (Function.uncurry (y m)) (Ico 0 T ×ˢ univ)) →
    (∀ m t, t ∈ Ioo 0 T → ScalarOn M univ (y m t)) →
    (∀ m t, t ∈ Ico 0 T → ∀ x, 0 ≤ y m t x) →
    TailBound (y 0) 0 T →
    (∀ m s, 0 ≤ s → s < T → (∀ k < m, TailBound (y k) s T) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo s T, ∀ x,
        ∃ d, HasDerivWithinAt (fun r => y m r x) d (Iio t) t ∧
          d - Geometry.laplacian (g t) (y m t) x ≤ C * (1 + y m t x) - 2 * y (m+1) t x) →
    ∀ m s, 0 < s → TailBound (y m) s T

/-- Sliding window estimate with a common bound for every evolution.
Use u = y (m+1), v = y m and E = C_m (1+B). The window can end at
any b at least δ after the lower order bound starts. -/
def bernsteinStepSpec : Prop :=
  ∀ δ B C E : ℝ, 0 < δ → 0 ≤ C → ∃ R : ℝ,
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] (A : Field X)
      (u v : ℝ → X → ℝ) (a b : ℝ), b - a = δ →
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ) →
    ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) →
    (∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x ∧ 0 ≤ v t x ∧ v t x ≤ B) →
    (∀ t ∈ Ioc a b, ∀ x, Regular (A t x) (u t) ∧ Regular (A t x) (v t) ∧
      ∃ p q, HasDerivWithinAt (fun r => u r x) p (Iio t) t ∧
        HasDerivWithinAt (fun r => v r x) q (Iio t) t ∧
        p - L (A t x) (u t) ≤ C * (1 + u t x) ∧
        q - L (A t x) (v t) ≤ E - 2 * u t x) →
    ∀ x, u b x ≤ R

/-- Sliding window estimate with a common bound for every evolution.
Use u = y (m+1), v = y m and E = C_m (1+B). The window can end at
any b at least δ after the lower order bound starts. -/
def metricBernsteinStepSpec : Prop :=
  ∀ δ B C E : ℝ, 0 < δ → 0 ≤ C → ∃ R : ℝ,
    ∀ {M : Manifold}, Closed M → ∀ (g : ℝ → RiemannianMetric M)
      (u v : ℝ → M → ℝ) (a b : ℝ), b - a = δ →
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ) →
    ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) →
    (∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x ∧ 0 ≤ v t x ∧ v t x ≤ B) →
    (∀ t ∈ Ioc a b, ∀ x, ScalarOn M univ (u t) ∧ ScalarOn M univ (v t) ∧
      ∃ p q, HasDerivWithinAt (fun r => u r x) p (Iio t) t ∧
        HasDerivWithinAt (fun r => v r x) q (Iio t) t ∧
        p - Geometry.laplacian (g t) (u t) x ≤ C * (1 + u t x) ∧
        q - Geometry.laplacian (g t) (v t) x ≤ E - 2 * u t x) →
    ∀ x, u b x ≤ R

end IndexGeometry.GEO12.Parabolic
