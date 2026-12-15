import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMixedProducts
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Products along based geodesics and limits at the ray boundary. -/

open Filter Geo05.HMixedProductsSpec Geo05.SegmentSpec
open scoped ENNReal Topology

namespace Geo05.HProductLimitsSpec

universe u

def gromovProduct_le_of_dist_add_eq : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o a b z : X),
    dist o a + dist a b = dist o b →
      Metric.gromovProduct o a z ≤ Metric.gromovProduct o b z

def gromovProduct_unitSegment_monotone : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o x : X} (p : UnitSegment o x) (z : X),
    Monotone (fun t : ArcInterval o x => Metric.gromovProduct o (p.val t) z)

def gromovProduct_unitSegment_endpoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o x : X} (p : UnitSegment o x) (t : ArcInterval o x),
    Metric.gromovProduct o (p.val t) x = (t : ℝ)

def gromovProduct_ray_later : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (r : GeodesicRay o) (s t : Set.Ici (0 : ℝ)),
    s ≤ t → Metric.gromovProduct o (r.val s) (r.val t) = (s : ℝ)

def sampleGromovProduct_monotone_left : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p q : PointOrRay o) (t : Set.Ici (0 : ℝ)),
    Monotone (fun s : Set.Ici (0 : ℝ) => Metric.gromovProduct o (p.sample s) (q.sample t))

def sampleGromovProduct_monotone_right : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p q : PointOrRay o) (s : Set.Ici (0 : ℝ)),
    Monotone (fun t : Set.Ici (0 : ℝ) => Metric.gromovProduct o (p.sample s) (q.sample t))

def tendsto_sampleGromovProduct : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X) (p q : PointOrRay o),
    Tendsto (fun st : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) =>
      ENNReal.ofReal (Metric.gromovProduct o (p.sample st.1) (q.sample st.2)))
      (atTop ×ˢ atTop) (𝓝 (extendedGromovProduct o p q))

def tendsto_sampleGromovProduct_diagonal : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X) (p q : PointOrRay o),
    Tendsto (fun t : Set.Ici (0 : ℝ) =>
      ENNReal.ofReal (Metric.gromovProduct o (p.sample t) (q.sample t)))
      atTop (𝓝 (extendedGromovProduct o p q))

def extendedGromovProduct_points : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o x y : X),
    extendedGromovProduct o (Sum.inl x) (Sum.inl y) =
      ENNReal.ofReal (Metric.gromovProduct o x y)

def extendedGromovProduct_ray_initial : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (r : GeodesicRay o) (t : Set.Ici (0 : ℝ)),
    extendedGromovProduct o (Sum.inl (r.val t)) (Sum.inr r) = ENNReal.ofReal (t : ℝ)

def sampleGromovProduct_le_extended : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X) (p q : PointOrRay o) (s t : Set.Ici (0 : ℝ)),
    ENNReal.ofReal (Metric.gromovProduct o (p.sample s) (q.sample t)) ≤
      extendedGromovProduct o p q

def extendedGromovProduct_mono_segment : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o x : X} (p : UnitSegment o x) (q : PointOrRay o),
    Monotone (fun t : ArcInterval o x => extendedGromovProduct o (Sum.inl (p.val t)) q)

def extendedGromovProduct_comm : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X) (p q : PointOrRay o),
    extendedGromovProduct o p q = extendedGromovProduct o q p

def extendedGromovProduct_inequality : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {κ : ℝ},
    HSlimSpec.ProductInequality o κ → ∀ p q r : PointOrRay o,
      min (extendedGromovProduct o p q) (extendedGromovProduct o q r) ≤
        extendedGromovProduct o p r + ENNReal.ofReal κ

end Geo05.HProductLimitsSpec
