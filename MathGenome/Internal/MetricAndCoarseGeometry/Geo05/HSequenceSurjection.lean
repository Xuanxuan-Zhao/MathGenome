import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HCompactPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductLimits
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSequenceClasses
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSequenceSurjection
import Mathlib.Tactic.Linarith

/-! The ray and sequence descriptions of the boundary agree for proper geodesic spaces. -/

namespace Geo05

open Filter Metric
open StoppedPathSpec (Time segmentTime)

universe u

variable {X : Type u} [MetricSpace X]

private theorem gromovProduct_sub_dist_le (o x y z : X) :
    gromovProduct o x y - dist y z ≤ gromovProduct o x z := by
  have ho := dist_triangle o z y
  rw [dist_comm z y] at ho
  have hx := dist_triangle x y z
  simp only [gromovProduct_eq]
  linarith

variable [ProperSpace X] {o : X} {κ : ℝ}

/-- A Gromov sequence in a proper geodesic space is represented by a based ray. -/
theorem gromovSequence_has_ray (hgeo : Geodesic X) (hκ : ProductInequality o κ)
    (a : GromovSequence o) :
    ∃ r : GeodesicRay o, MixedProductsDiverge o a.val (raySamples r) := by
  classical
  let p (n : ℕ) : UnitSegment o (a.val n) := (hgeo o (a.val n)).some
  have hdist : Tendsto (fun n => dist o (a.val n)) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro R
    obtain ⟨N, hN⟩ := a.property R
    refine ⟨N, fun n hn => ?_⟩
    simpa only [gromovProduct_self] using (hN n n hn hn).le
  obtain ⟨r, φ, hφ, hu⟩ := StoppedPath.segments_subsequence_tendsto_ray a.val p hdist
  refine ⟨r, ?_⟩
  intro R
  obtain ⟨T, hT⟩ := exists_nat_gt (R + 1 + 2 * κ)
  let t : Time := ⟨T, Set.mem_Ici.mpr (Nat.cast_nonneg T)⟩
  obtain ⟨N, hN⟩ := a.property (T : ℝ)
  have ht := (hu t).tendsto_at (Set.mem_Iic.mpr (le_refl t))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp hdist (T : ℝ)
  -- Fix one sufficiently late subsequence endpoint for the whole mixed tail.
  let j := max N (max M L)
  have hNj : N ≤ φ j := (le_max_left N (max M L)).trans (hφ.id_le j)
  have hMj : M ≤ j := (le_max_left M L).trans (le_max_right N (max M L))
  have hLj : L ≤ φ j :=
    ((le_max_right M L).trans (le_max_right N (max M L))).trans (hφ.id_le j)
  have htime : (T : ℝ) ≤ dist o (a.val (φ j)) := hL (φ j) hLj
  have hclose := hM j hMj
  change dist ((p (φ j)).val (segmentTime o (a.val (φ j)) t)) (r.val t) < 1 at hclose
  have hseg := gromovProduct_unitSegment_endpoint (p (φ j))
    (segmentTime o (a.val (φ j)) t)
  have hbridge : (T : ℝ) - 1 ≤ gromovProduct o (a.val (φ j)) (r.val t) := by
    have hprod := gromovProduct_sub_dist_le o (a.val (φ j))
      ((p (φ j)).val (segmentTime o (a.val (φ j)) t)) (r.val t)
    rw [gromovProduct_comm o (a.val (φ j)) _, hseg] at hprod
    change min (T : ℝ) (dist o (a.val (φ j))) - _ ≤ _ at hprod
    rw [min_eq_left htime] at hprod
    linarith
  refine ⟨max N T, fun n k hn hk => ?_⟩
  have hfirst := hN n (φ j) ((le_max_left N T).trans hn) hNj
  have hmid := hκ.2 (a.val n) (a.val (φ j)) (r.val t)
  have hmin : (T : ℝ) - 1 ≤
      min (gromovProduct o (a.val n) (a.val (φ j)))
        (gromovProduct o (a.val (φ j)) (r.val t)) := le_min (by linarith) hbridge
  have hnr : (T : ℝ) - 1 - κ ≤ gromovProduct o (a.val n) (r.val t) := by
    linarith
  have hlast : gromovProduct o (r.val t) (raySamples r k) = (T : ℝ) := by
    apply gromovProduct_ray_later
    change (T : ℝ) ≤ (k : ℝ)
    exact Nat.cast_le.mpr ((le_max_right N T).trans hk)
  have hbound := hκ.2 (a.val n) (r.val t) (raySamples r k)
  have hmin' : (T : ℝ) - 1 - κ ≤
      min (gromovProduct o (a.val n) (r.val t))
        (gromovProduct o (r.val t) (raySamples r k)) :=
    le_min hnr (by rw [hlast]; linarith [hκ.1])
  linarith

theorem RayBoundary.toSequenceBoundary_surjective
    (hgeo : Geodesic X) (hκ : ProductInequality o κ) :
    Function.Surjective (toSequenceBoundary hκ) := by
  intro b
  refine Quot.induction_on b (fun a => ?_)
  obtain ⟨r, hr⟩ := gromovSequence_has_ray hgeo hκ a
  refine ⟨ofRay r, ?_⟩
  change toSequenceBoundary hκ (ofRay r) = SequenceBoundary.ofSequence a
  rw [toSequenceBoundary_ofRay, eq_comm, SequenceBoundary.ofSequence_eq_iff hκ]
  exact hr

theorem RayBoundary.toSequenceBoundary_bijective
    (hgeo : Geodesic X) (hκ : ProductInequality o κ) :
    Function.Bijective (toSequenceBoundary hκ) :=
  ⟨toSequenceBoundary_injective hκ, toSequenceBoundary_surjective hgeo hκ⟩

/-- The canonical bijection sends each ray class to the class of its integer samples. -/
theorem rayBoundary_bijection (hgeo : Geodesic X) (hκ : ProductInequality o κ) :
    ∃ f : RayBoundary o → SequenceBoundary o, Function.Bijective f ∧
      ∀ (r : GeodesicRay o) (a : GromovSequence o), raySamples r = a.val →
        f (RayBoundary.ofRay r) = SequenceBoundary.ofSequence a := by
  refine ⟨RayBoundary.toSequenceBoundary hκ,
    RayBoundary.toSequenceBoundary_bijective hgeo hκ, ?_⟩
  intro r a ha
  rw [RayBoundary.toSequenceBoundary_ofRay]
  exact congrArg SequenceBoundary.ofSequence (Subtype.ext ha : rayGromovSequence o r = a)

end Geo05
