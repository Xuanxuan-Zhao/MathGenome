import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Contracting

open Set Filter
open scoped Topology NNReal ENat

namespace Specs.OrdinaryV89.ApInverse

universe u v w

/-- Open neighborhoods with a two-sided inverse, inverse derivative and metric comparisons. -/
def LocalInverse : Prop :=
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {U : Set E} {f : E → F} {x₀ : E} {n : WithTop ℕ∞} {A : E ≃L[ℝ] F},
    IsOpen U → x₀ ∈ U → n ≠ 0 → ContDiffOn ℝ n f U →
    HasFDerivAt f (A : E →L[ℝ] F) x₀ →
    ∃ e : OpenPartialHomeomorph E F,
      (e : E → F) = f ∧ x₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ n e.symm e.target ∧
      (∀ y ∈ e.target, ∃ D : E ≃L[ℝ] F,
        HasFDerivAt f (D : E →L[ℝ] F) (e.symm y) ∧
        HasFDerivAt e.symm (D.symm : F →L[ℝ] E) y) ∧
      ∃ K L : ℝ≥0, LipschitzOnWith K f e.source ∧ LipschitzOnWith L e.symm e.target

/-- The closed ball for the normalized map can be chosen inside its open domain. -/
def NormalizedRadius : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → E}, IsOpen U → (0 : E) ∈ U →
    ContDiffOn ℝ 1 f U → f 0 = 0 →
    HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 →
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ U ∧
      ∀ x ∈ Metric.closedBall (0 : E) r, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2

/-- On a normalized closed ball, iteration from any point of the ball solves the inverse problem. -/
def NormalizedIteration : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} {f : E → E} {r : ℝ} {n : WithTop ℕ∞},
    IsOpen U → n ≠ 0 → ContDiffOn ℝ n f U → f 0 = 0 →
    HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 →
    0 < r → Metric.closedBall (0 : E) r ⊆ U →
    (∀ x ∈ Metric.closedBall (0 : E) r, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) →
    LipschitzOnWith (1 / 2) (fun x => x - f x) (Metric.closedBall (0 : E) r) ∧
    ∃ g : E → E, LipschitzOnWith 2 g (Metric.ball (0 : E) (r / 2)) ∧
      ContDiffOn ℝ n g (Metric.ball (0 : E) (r / 2)) ∧
      ∀ y ∈ Metric.ball (0 : E) (r / 2),
        g y ∈ Metric.ball (0 : E) r ∧ f (g y) = y ∧
        (∀ x ∈ Metric.closedBall (0 : E) r, f x = y → x = g y) ∧
        (∃ D : E ≃L[ℝ] E,
          HasFDerivAt f (D : E →L[ℝ] E) (g y) ∧
          HasFDerivAt g (D.symm : E →L[ℝ] E) y) ∧
        ∀ x ∈ Metric.closedBall (0 : E) r,
          let step : E → E := fun z => z - f z + y
          (∀ k : ℕ, step^[k] x ∈ Metric.closedBall (0 : E) r) ∧
          Tendsto (fun k : ℕ => step^[k] x) atTop (𝓝 (g y)) ∧
          ∀ k : ℕ, dist (step^[k] x) (step^[k+1] x) ≤ (1 / 2 : ℝ)^k * dist x (step x)

/-- Inverting the map that retains the independent coordinates gives a local implicit graph
for all levels near the base level. -/
def ImplicitFunction : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E] [CompleteSpace F]
    {U : Set (E × F)} {f : E × F → G} {p : E × F} {n : WithTop ℕ∞}
    {D : (E × F) →L[ℝ] G} {B : F ≃L[ℝ] G},
    IsOpen U → p ∈ U → n ≠ 0 → ContDiffOn ℝ n f U →
    HasFDerivAt f D p →
    D.comp (ContinuousLinearMap.inr ℝ E F) = (B : F →L[ℝ] G) →
    ∃ (S : Set (E × F)) (T : Set (E × G)) (g : E × G → F),
      IsOpen S ∧ IsOpen T ∧ p ∈ S ∧ (p.1, f p) ∈ T ∧ S ⊆ U ∧
      ContDiffOn ℝ n g T ∧
      (∀ q ∈ T, (q.1, g q) ∈ S ∧ f (q.1, g q) = q.2) ∧
      (∀ x ∈ S, (x.1, f x) ∈ T ∧ g (x.1, f x) = x.2)

end Specs.OrdinaryV89.ApInverse
