import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Covectors
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

set_option autoImplicit false

namespace Specs.Geo0702.Causal.SmoothSeries

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.CovectorData
open Set Filter
open scoped Topology BigOperators

universe u

/-- Euclidean model charts with the redundant univ subtype removed. -/
def ambientChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n .euclidean M) : OpenPartialHomeomorph M (Euclidean n) :=
  e.transHomeomorph (Homeomorph.Set.univ (Euclidean n))

/-- Positive weights yielding a smooth sum and termwise convergence in every chart.
The intrinsic differential is expressed by evaluation on each tangent vector. -/
def PositiveSmoothSeries : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (K : ℕ → Set M),
    Monotone K → (∀ j, IsCompact (K j)) → (⋃ j, interior (K j)) = univ →
    ∀ (u : ℕ → M → ℝ) (hu : ∀ j, ScalarSmooth S.smoothStructure.val (u j)),
    (∀ j p, ‖u j p‖ ≤ 1) →
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j ∧ a j ≤ (1 / 2 : ℝ) ^ j) ∧
      let F := fun p => ∑' j, a j * u j p
      ∃ hF : ScalarSmooth S.smoothStructure.val F,
        (∀ p, Summable (fun j => a j * u j p)) ∧
        (∀ (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val → ∀ k : ℕ,
          let c := ambientChart e
          let df := fun j => iteratedFDerivWithin ℝ k
            (fun x => a j * u j (c.symm x)) c.target
          (∀ x ∈ c.target, HasSum (fun j => df j x)
            (iteratedFDerivWithin ℝ k (F ∘ c.symm) c.target x)) ∧
          TendstoLocallyUniformlyOn (fun t : Finset ℕ => fun x => ∑ j ∈ t, df j x)
            (iteratedFDerivWithin ℝ k (F ∘ c.symm) c.target) atTop c.target) ∧
        (∀ p (v : TangentSpace S p),
          HasSum (fun j => a j * dFunction S (u j) (hu j) p v) (dFunction S F hF p v))

end Specs.Geo0702.Causal.SmoothSeries
