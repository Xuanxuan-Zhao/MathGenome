import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OrdinaryV89.ApProjection.Specs

open Filter
open scoped Topology BigOperators

universe u v w

/-- The midpoint identity for the two candidate nearest points. -/
def MidpointIdentity : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x a b : E),
    ‖a - b‖ ^ 2 = 2 * ‖x - a‖ ^ 2 + 2 * ‖x - b‖ ^ 2 -
      4 * ‖x - (2 : 𝕜)⁻¹ • (a + b)‖ ^ 2

/-- The projection is the unique point realizing the distance to the subspace. -/
def UniqueNearestPoint : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (x : E),
    V.toSubmodule.starProjection x ∈ V ∧
      ‖x - V.toSubmodule.starProjection x‖ = Metric.infDist x (V : Set E) ∧
      ∀ v ∈ V, ‖x - v‖ = Metric.infDist x (V : Set E) → v = V.toSubmodule.starProjection x

/-- Every sequence minimizing the distance converges in norm to the projection.
The squared distance between two terms tends to zero as both indices tend to infinity. -/
def MinimizingSequence : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (x : E) (v : ℕ → E),
    (∀ n, v n ∈ V) →
    Tendsto (fun n => ‖x - v n‖) atTop (𝓝 (Metric.infDist x (V : Set E))) →
    Tendsto v atTop (𝓝 (V.toSubmodule.starProjection x)) ∧
      Tendsto (fun nm : ℕ × ℕ => ‖v nm.1 - v nm.2‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0)

/-- The residual is orthogonal to the subspace, with inner product linear in the second slot. -/
def ResidualOrthogonality : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (x : E),
    ∀ v ∈ V, inner 𝕜 v (x - V.toSubmodule.starProjection x) = 0

def Linearity : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (a b : 𝕜) (x y : E),
    V.toSubmodule.starProjection (a • x + b • y) =
      a • V.toSubmodule.starProjection x + b • V.toSubmodule.starProjection y

def Pythagoras : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (x : E),
    ‖x‖ ^ 2 = ‖V.toSubmodule.starProjection x‖ ^ 2 + ‖x - V.toSubmodule.starProjection x‖ ^ 2

def Contractivity : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (V : ClosedSubmodule 𝕜 E) (x : E),
    ‖V.toSubmodule.starProjection x‖ ≤ ‖x‖

/-- Each coefficient is the second-slot inner product divided by the squared norm. -/
def FiniteProjectionFormula : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type w} [Fintype ι] (e : ι → E),
    (∀ i, e i ≠ 0) → (Pairwise fun i j => inner 𝕜 (e i) (e j) = 0) → ∀ x : E,
    let V := Submodule.span 𝕜 (Set.range e)
    letI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range e)
    letI : CompleteSpace V := FiniteDimensional.complete 𝕜 V
    V.starProjection x = ∑ i, (inner 𝕜 (e i) x / (‖e i‖ : 𝕜) ^ 2) • e i

def BesselInequality : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type w} [Fintype ι] (e : ι → E),
    (∀ i, e i ≠ 0) → (Pairwise fun i j => inner 𝕜 (e i) (e j) = 0) → ∀ x : E,
    (∑ i, ‖inner 𝕜 (e i) x‖ ^ 2 / ‖e i‖ ^ 2) ≤ ‖x‖ ^ 2

end OrdinaryV89.ApProjection.Specs
