import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Relations
import Mathlib.Topology.MetricSpace.Gluing

open scoped ENNReal

namespace Geo05

variable {X : Type*} {Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The metric on the disjoint union that joins every pair of the relation at distance `a`. -/
@[instance_reducible]
noncomputable def crossMetric (R : Set (X × Y)) (a : ℝ) (hne : R.Nonempty) (ha : 0 < a)
    (hR : relationDistortion R ≤ ENNReal.ofReal (2 * a)) : MetricSpace (X ⊕ Y) := by
  letI : Nonempty ↥R := Set.nonempty_coe_sort.mpr hne
  refine Metric.glueMetricApprox (fun p : R => p.val.1) (fun p : R => p.val.2) a ha ?_
  intro p q
  exact (relationDistortion_le_ofReal_iff (mul_nonneg zero_le_two ha.le)).mp hR
    p.val p.property q.val q.property

variable {R : Set (X × Y)} {a : ℝ} (hne : R.Nonempty) (ha : 0 < a)
  (hR : relationDistortion R ≤ ENNReal.ofReal (2 * a))

theorem crossMetric_isometry_inl :
    letI : MetricSpace (X ⊕ Y) := crossMetric R a hne ha hR
    Isometry (Sum.inl : X → X ⊕ Y) :=
  letI : MetricSpace (X ⊕ Y) := crossMetric R a hne ha hR
  Isometry.of_dist_eq fun _ _ => rfl

theorem crossMetric_isometry_inr :
    letI : MetricSpace (X ⊕ Y) := crossMetric R a hne ha hR
    Isometry (Sum.inr : Y → X ⊕ Y) :=
  letI : MetricSpace (X ⊕ Y) := crossMetric R a hne ha hR
  Isometry.of_dist_eq fun _ _ => rfl

theorem crossMetric_dist (x : X) (y : Y) :
    letI : MetricSpace (X ⊕ Y) := crossMetric R a hne ha hR
    dist (Sum.inl x) (Sum.inr y) = a + ⨅ p : R, dist x p.val.1 + dist y p.val.2 := by
  change (⨅ p : R, dist x p.val.1 + dist y p.val.2) + a = _
  exact add_comm _ _

theorem crossMetric_dist_of_mem {x : X} {y : Y} (hxy : (x, y) ∈ R) :
    letI : MetricSpace (X ⊕ Y) := crossMetric R a hne ha hR
    dist (Sum.inl x) (Sum.inr y) = a :=
  letI : Nonempty ↥R := Set.nonempty_coe_sort.mpr hne
  Metric.glueDist_glued_points (fun p : R => p.val.1) (fun p : R => p.val.2) a ⟨(x, y), hxy⟩

end Geo05
