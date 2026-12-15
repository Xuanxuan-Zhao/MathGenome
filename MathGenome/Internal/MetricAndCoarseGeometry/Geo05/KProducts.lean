import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KCatChoice
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ProductMetric

/-! CAT(0) comparison for finite square-sum products. -/

set_option autoImplicit false

open scoped BigOperators
open unitInterval

namespace Geo05.KProducts

open ProductMetric

universe u v

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [∀ i, MetricSpace (X i)]

private theorem finiteDist_sq (a b : FiniteProduct X) :
    dist a b ^ 2 = ∑ i, dist (a i) (b i) ^ 2 := by
  rw [finiteDist, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (dist (a i) (b i)))]

/-- Traverse each coordinate segment at the same fraction. -/
private def synchronousSegment {a b : FiniteProduct X}
    (p : ∀ i, GeodesicSegment (a i) (b i)) : GeodesicSegment a b := by
  let point (t : I) : FiniteProduct X := finitePoint fun i => (p i).val t
  refine ⟨{
    toFun := point
    continuous_toFun := (PiLp.continuous_toLp 2 X).comp
      (continuous_pi fun i => (p i).val.continuous)
    source' := PiLp.ext fun i => (p i).val.source
    target' := PiLp.ext fun i => (p i).val.target }, ?_⟩
  intro s t
  change dist (point s) (point t) = dist s t * dist a b
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)).mp
  rw [finiteDist_sq, mul_pow, finiteDist_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change dist ((p i).val s) ((p i).val t) ^ 2 = dist s t ^ 2 * dist (a i) (b i) ^ 2
    rw [(p i).prop s t, mul_pow]

/-- The square-sum metric on a finite product of CAT(0) spaces is CAT(0). -/
theorem cat_zero_finiteProduct (h : ∀ i, CAT 0 (X i)) : CAT 0 (FiniteProduct X) := by
  apply KCatChoice.cat_zero_of_exists_segmentSquaredDistanceComparison
  intro a b
  have hex (i : ι) : Nonempty (GeodesicSegment (a i) (b i)) :=
    geodesic_iff_normalized.mp (KCatCriterion.geodesic_of_cat_zero (h i)) (a i) (b i)
  let p (i : ι) : GeodesicSegment (a i) (b i) := Classical.choice (hex i)
  refine ⟨synchronousSegment p, ?_⟩
  intro z t
  simp only [finiteDist_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ =>
    KCatCriterion.squaredDistanceComparison_of_cat_zero (h i) (z i) (p i) t

end Geo05.KProducts
