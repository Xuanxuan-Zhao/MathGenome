import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import Mathlib.Topology.UniformSpace.Real

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ContinuousSeparation

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions (Spacetime)
open Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.Relations (CausalReachable Chronological)
open scoped NNReal ENNReal

universe u

/-- The nonnegative real representative of the time separation. Its agreement
with the extended supremum on globally hyperbolic spacetimes is proved below. -/
noncomputable def finiteTimeSeparation {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (X : Spacetime S) (pq : M × M) : ℝ≥0 :=
  (timeSeparation X pq.1 pq.2).toNNReal

abbrev FiniteTimeSeparationType := type_of% (@finiteTimeSeparation)

/-- D02.12 with the identification and zero values of the finite time separation. -/
def ClosedOrderAndContinuousSeparation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
      IsClosed (causalRelation X) ∧
      Continuous (finiteTimeSeparation X) ∧
      (∀ p q : M, timeSeparation X p q < ⊤ ∧
        (finiteTimeSeparation X (p, q) : ℝ≥0∞) = timeSeparation X p q) ∧
      (∀ p q : M, ¬ CausalReachable X p q → finiteTimeSeparation X (p, q) = 0) ∧
      (∀ p : M, finiteTimeSeparation X (p, p) = 0) ∧
      (∀ p q : M, CausalReachable X p q → ¬ Chronological X p q →
        finiteTimeSeparation X (p, q) = 0)

end Specs.Geo0702.Causal.ContinuousSeparation
