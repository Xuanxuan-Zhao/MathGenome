import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed

open Filter
open scoped NNReal Topology

namespace Specs.Geo05

universe u v

/-- Restricting the source radius still gives the required density if the
new error absorbs both errors in locating a preimage. -/
def IsPointedApproximation.restrict : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {S R : ℝ} {δ ε : ℝ≥0} {f : Metric.closedBall o S → Y},
    IsPointedApproximation o p S δ f →
    ∀ (hRS : R ≤ S), 0 < R → 0 < ε → (ε : ℝ) < R → 2 * (δ : ℝ) ≤ (ε : ℝ) →
      IsPointedApproximation o p R ε
        (fun x => f ⟨x.val, Metric.closedBall_subset_closedBall hRS x.property⟩)

/-- Pointed convergence admits a single sequence of radii tending to infinity
and positive errors tending to zero. -/
def pointedApproxConverges_iff_exists_expanding_approximations : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y},
    PointedApproxConverges X Y o p ↔
      ∃ (R : ℕ → ℝ) (ε : ℕ → ℝ≥0),
        Tendsto R atTop atTop ∧ (∀ i, 0 < ε i) ∧
        Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, ∃ f : Metric.closedBall (o i) (R i) → Y,
          IsPointedApproximation (o i) p (R i) (ε i) f

/-- One can choose an increasing index at each successive approximation
level if every level is available at arbitrarily large indices. -/
def exists_pointedApproxConverges_subsequence : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y},
    (∀ n : ℕ, ∃ᶠ i in atTop, ∃ f : Metric.closedBall (o i) ((n : ℝ) + 2) → Y,
      IsPointedApproximation (o i) p ((n : ℝ) + 2) (1 / ((n : ℝ≥0) + 2)) f) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n : ℕ, ∃ f : Metric.closedBall (o (φ n)) ((n : ℝ) + 2) → Y,
        IsPointedApproximation (o (φ n)) p ((n : ℝ) + 2) (1 / ((n : ℝ≥0) + 2)) f) ∧
      PointedApproxConverges (fun n => X (φ n)) Y (fun n => o (φ n)) p

end Specs.Geo05
