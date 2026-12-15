import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HProductLimits
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HRayClasses
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripodFibers

/-! Equal-time comparison and independence of ray representatives in D01.04. -/

open scoped ENNReal

namespace Geo05.HRayProductSpec

open SegmentSpec HTripodSpec HMixedProductsSpec
open RayClassSpec (RayAsymptotic)

universe u

/-- Both chosen segments reach (t), including at equality with the endpoint product. -/
def segments_close_of_le_product : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o x y : X} (a : UnitSegment o x) (b : UnitSegment o y) (t : Set.Ici (0 : ℝ)),
      (t : ℝ) ≤ Metric.gromovProduct o x y →
      ∃ (s : ArcInterval o x) (r : ArcInterval o y),
        (s : ℝ) = t.val ∧ (r : ℝ) = t.val ∧ dist (a.val s) (b.val r) ≤ τ

/-- The finite endpoint stays fixed while the ray is truncated. -/
def segment_ray_close_of_lt_product : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o x : X} (a : UnitSegment o x) (b : GeodesicRay o) (t : Set.Ici (0 : ℝ)),
      ENNReal.ofReal (t : ℝ) < extendedGromovProduct o (Sum.inl x) (Sum.inr b) →
      ∃ s : ArcInterval o x, (s : ℝ) = t.val ∧ dist (a.val s) (b.val t) ≤ τ

def rays_close_of_lt_product : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o : X} (a b : GeodesicRay o) (t : Set.Ici (0 : ℝ)),
      ENNReal.ofReal (t : ℝ) < extendedGromovProduct o (Sum.inr a) (Sum.inr b) →
      dist (a.val t) (b.val t) ≤ τ

def rayProduct_eq_top_iff_rayAsymptotic : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o : X} (a b : GeodesicRay o),
      extendedGromovProduct o (Sum.inr a) (Sum.inr b) = ⊤ ↔ RayAsymptotic a b

def rayAsymptotic_iff_equalTime_dist_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o : X} (a b : GeodesicRay o),
      RayAsymptotic a b ↔ ∀ t : Set.Ici (0 : ℝ), dist (a.val t) (b.val t) ≤ τ

/-- Either order inequality holds in the extended nonnegative reals. -/
def extendedGromovProduct_ray_replacement : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o : X} {a b : GeodesicRay o}, RayAsymptotic a b → ∀ p : PointOrRay o,
      extendedGromovProduct o (Sum.inr a) p ≤
        extendedGromovProduct o (Sum.inr b) p + ENNReal.ofReal τ ∧
      extendedGromovProduct o (Sum.inr b) p ≤
        extendedGromovProduct o (Sum.inr a) p + ENNReal.ofReal τ

/-- Both sequences can choose representatives independently at every index. -/
def extendedProductsDiverge_congr : Prop :=
  ∀ {X : Type u} [MetricSpace X] {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    ∀ {o : X} (a a' b b' : ℕ → PointOrRay o),
      (∀ n, Sum.LiftRel Eq RayAsymptotic (a n) (a' n)) →
      (∀ n, Sum.LiftRel Eq RayAsymptotic (b n) (b' n)) →
      let diverges (p q : ℕ → PointOrRay o) :=
        ∀ R : ℝ≥0∞, R < ⊤ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
          R < extendedGromovProduct o (p n) (q m)
      diverges a b ↔ diverges a' b'

end Geo05.HRayProductSpec
