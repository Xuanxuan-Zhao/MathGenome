import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

open Filter Metric Set
open scoped Topology

namespace Specs.Geo05

universe u v

/-- The common proper realization in C03.04. Each bounded ball is compared
with the full image of the opposite space. -/
def exists_pointed_proper_realization : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y),
    PointedApproxConverges X Y o p →
      ∃ (W : Type (max u v)) (m : MetricSpace W),
        letI := m
        ∃ (_ : ProperSpace W) (F : ∀ i, X i → W) (G : Y → W),
          (∀ i, Isometry (F i)) ∧ Isometry G ∧
          Tendsto (fun i => F i (o i)) atTop (𝓝 (G p)) ∧
          ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ i in atTop,
              (∀ x ∈ closedBall (o i) R, infDist (F i x) (range G) < ε) ∧
              (∀ y ∈ closedBall p R, infDist (G y) (range (F i)) < ε)

end Specs.Geo05
