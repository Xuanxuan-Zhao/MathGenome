import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Topology

namespace FourVolumes.EQ02

/-- The intersection of the closed forward tails, with time measured from zero. -/
def orbitOmega {E : Type*} [TopologicalSpace E] (x : ℝ → E) : Set E :=
  ⋂ T ∈ Ici (0 : ℝ), closure (x '' Ici T)

/-- Topological conclusions of EQ02-C05-07, valid for arbitrary metric targets. -/
def OmegaTopologySpec : Prop :=
  ∀ {E : Type*} [MetricSpace E] (x : ℝ → E),
    ContinuousOn x (Ici 0) → IsCompact (closure (x '' Ici 0)) →
    (orbitOmega x).Nonempty ∧ IsCompact (orbitOmega x) ∧ IsConnected (orbitOmega x) ∧
    (∀ p, p ∈ orbitOmega x ↔ ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
      Tendsto t atTop atTop ∧ Tendsto (x ∘ t) atTop (𝓝 p)) ∧
    Tendsto (fun t => Metric.infDist (x t) (orbitOmega x)) atTop (𝓝 0)

end FourVolumes.EQ02
