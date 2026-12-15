import Mathlib.Topology.MetricSpace.Gluing
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Relations

open scoped ENNReal

namespace Specs.Geo05.CrossMetric

universe u v

def CrossMetricType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (R : Set (X × Y)) (a : ℝ), R.Nonempty → 0 < a →
    Relations.relationDistortionValue R ≤ ENNReal.ofReal (2 * a) → MetricSpace (X ⊕ Y)

/-- Glue the two summands using the paired points of the relation and a positive penalty. -/
noncomputable def crossMetricValue : CrossMetricType.{u, v} := by
  intro X Y _ _ R a hne ha hR
  letI : Nonempty ↥R := Set.nonempty_coe_sort.mpr hne
  refine Metric.glueMetricApprox (fun p : R => p.val.1) (fun p : R => p.val.2) a ha ?_
  intro p q
  change (⨆ p : R, ⨆ q : R,
    ENNReal.ofReal |dist p.val.1 q.val.1 - dist p.val.2 q.val.2|) ≤
      ENNReal.ofReal (2 * a) at hR
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two ha.le)).mp
    (iSup_le_iff.mp (iSup_le_iff.mp hR p) q)

def crossMetricIsometryInl : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {a : ℝ} (hne : R.Nonempty) (ha : 0 < a)
    (hR : Relations.relationDistortionValue R ≤ ENNReal.ofReal (2 * a)),
    letI : MetricSpace (X ⊕ Y) := crossMetricValue R a hne ha hR
    Isometry (Sum.inl : X → X ⊕ Y)

def crossMetricIsometryInr : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {a : ℝ} (hne : R.Nonempty) (ha : 0 < a)
    (hR : Relations.relationDistortionValue R ≤ ENNReal.ofReal (2 * a)),
    letI : MetricSpace (X ⊕ Y) := crossMetricValue R a hne ha hR
    Isometry (Sum.inr : Y → X ⊕ Y)

def crossMetricDist : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {a : ℝ} (hne : R.Nonempty) (ha : 0 < a)
    (hR : Relations.relationDistortionValue R ≤ ENNReal.ofReal (2 * a))
    (x : X) (y : Y),
    letI : MetricSpace (X ⊕ Y) := crossMetricValue R a hne ha hR
    dist (Sum.inl x) (Sum.inr y) = a + ⨅ p : R, dist x p.val.1 + dist y p.val.2

def crossMetricDistOfMem : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {a : ℝ} (hne : R.Nonempty) (ha : 0 < a)
    (hR : Relations.relationDistortionValue R ≤ ENNReal.ofReal (2 * a))
    {x : X} {y : Y}, (x, y) ∈ R →
    letI : MetricSpace (X ⊕ Y) := crossMetricValue R a hne ha hR
    dist (Sum.inl x) (Sum.inr y) = a

end Specs.Geo05.CrossMetric
