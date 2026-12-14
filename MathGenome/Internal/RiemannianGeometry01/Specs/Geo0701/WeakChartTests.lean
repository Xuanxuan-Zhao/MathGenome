import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian

open Set TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData P202.MetricData
open Geo0701.WeakLaplacianSpec
open scoped BigOperators NNReal

namespace Geo0701.Specs.WeakChartTests

universe u

/-- Local Lipschitzness for the length metric gives local Lipschitzness in each
Euclidean chart with its Euclidean norm. -/
def locallyLipschitz_in_chart : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M)
    (u : M → ℝ) (c : TangentIndex S), locallyLipschitz g U u →
    ∀ x ∈ chartDomain c U, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ chartDomain c U ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (u ∘ (chart c).symm) (Metric.ball x r)

/-- A Euclidean test on any open subset of the chart domain gives a manifold
test by zero extension. The coordinate partials use P201's coordinate vectors. -/
def extend_chart_test : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (U : Opens M) (c : TangentIndex S) (V : P201Specs.Domain n),
    V ≤ chartDomain c U → ∀ ψ : P201Specs.Test ℝ V,
    ∃ φ : GlobalSmooth S, isTest U φ ∧ tsupport φ.val ⊆ (chart c).source ∧
      EqOn φ.val (ψ ∘ chart c) (chart c).source ∧
      EqOn φ.val 0 (chart c).sourceᶜ ∧
      ((∀ x, 0 ≤ ψ x) → ∀ p, 0 ≤ φ.val p) ∧
      (∀ x ∈ (chart c).target, ∀ i : Fin n,
        P202.ScalarData.coordinateDerivative c i φ.val ((chart c).symm x) =
          fderiv ℝ (⇑ψ) x (P102.U4.coordinateVector n i))

/-- A manifold test supported within the inverse image of an open subdomain
gives a Euclidean test on that subdomain. -/
def restrict_chart_test : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (U : Opens M) (c : TangentIndex S) (V : P201Specs.Domain n),
    V ≤ chartDomain c U → ∀ φ : GlobalSmooth S, isTest U φ →
    tsupport φ.val ⊆ (chart c).source ∩ (chart c) ⁻¹' (V : Set (P201Specs.Space n)) →
    ∃ ψ : P201Specs.Test ℝ V,
      EqOn (⇑ψ) (φ.val ∘ (chart c).symm) (chart c).target ∧
      EqOn (⇑ψ) 0 (chart c).targetᶜ ∧
      ((∀ p ∈ U, 0 ≤ φ.val p) → ∀ x, 0 ≤ ψ x) ∧
      (∀ x ∈ (chart c).target, ∀ i : Fin n,
        P202.ScalarData.coordinateDerivative c i φ.val ((chart c).symm x) =
          fderiv ℝ (⇑ψ) x (P102.U4.coordinateVector n i))

/-- A compactly supported test splits into finitely many tests by multiplying
by nonnegative smooth weights subordinate to the chart cover. -/
def partition_tests : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (U : Opens M) (φ : GlobalSmooth S), isTest U φ →
    ∃ (k : ℕ) (c : Fin k → TangentIndex S) (ρ ψ : Fin k → GlobalSmooth S),
      (∀ j, tsupport (ρ j).val ⊆ (chart (c j)).source) ∧
      (∀ j p, 0 ≤ (ρ j).val p) ∧
      (∀ p ∈ tsupport φ.val, ∑ j, (ρ j).val p = 1) ∧
      (∀ j, isTest U (ψ j) ∧ tsupport (ψ j).val ⊆ (chart (c j)).source ∧
        ∀ p, (ψ j).val p = (ρ j).val p * φ.val p) ∧
      ∀ p, φ.val p = ∑ j, (ψ j).val p

end Geo0701.Specs.WeakChartTests
