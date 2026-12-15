import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HFatTriangleCone
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimExtrema
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSublinearSlim

open Filter Set
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- Move side `i` to label zero, keeping the cyclic order and the chosen paths. -/
private def rotateTriangle (T : GeodesicTriangle X) (i : Fin 3) : GeodesicTriangle X where
  v j := T.v (i + j)
  side j :=
    ⟨(T.side (i + j)).val.cast rfl (congrArg T.v (add_assoc i j 1).symm), fun s t => by
      rw [Path.cast_coe, ← add_assoc]
      exact (T.side (i + j)).property s t⟩

private theorem rotateTriangle_perimeter (T : GeodesicTriangle X) (i : Fin 3) :
    (rotateTriangle T i).perimeter = T.perimeter := by
  change (∑ j : Fin 3, dist (T.v (i + j)) (T.v (i + (j + 1)))) =
    ∑ j : Fin 3, dist (T.v j) (T.v (j + 1))
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j =>
    congrArg (fun k => dist (T.v (i + j)) (T.v k)) (add_assoc i j 1).symm)

private theorem rotateTriangle_side (T : GeodesicTriangle X) (i j : Fin 3) :
    triangleSide (rotateTriangle T i) j = triangleSide T (i + j) :=
  rfl

private theorem rotateTriangle_otherSides_subset (T : GeodesicTriangle X) (i : Fin 3) :
    otherTriangleSides (rotateTriangle T i) 0 ⊆ otherTriangleSides T i := by
  intro q hq
  obtain ⟨⟨j, hj⟩, hq⟩ := mem_iUnion.mp hq
  have hne : i + j ≠ i := by
    intro h
    apply hj
    exact add_left_cancel (h.trans (add_zero i).symm)
  exact mem_iUnion.mpr ⟨⟨i + j, hne⟩, hq⟩

/-- The perimeter slimness divided by perimeter tends to zero if every
asymptotic cone, with arbitrary moving origins and scales, is a real tree. -/
theorem tendsto_slimnessFunction_div_atTop_zero (X : Type u) [MetricSpace X] [Nonempty X]
    (hgeo : Geodesic X)
    (htree : ∀ (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (o : ℕ → X) (r : ℕ → ℝ)
      (hr : ∀ n, 0 < r n) (hrInf : Tendsto r atTop atTop),
      IsRealTree (Cone ω X o r hω hr hrInf)) :
    Tendsto (fun t : ℝ => slimnessFunction X t / t) atTop (𝓝 0) := by
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  choose r hrlarge hrbad using fun n : ℕ => hbad ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hrlarge n]
  have hrInf : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_trans (by linarith) (hrlarge n))
      tendsto_natCast_atTop_atTop
  have hratio (n : ℕ) : ε * r n ≤ slimnessFunction X (r n) := by
    apply (le_div_iff₀ (hr n)).mp
    have hnonneg := div_nonneg (slimnessFunction_bounds (X := X) (r n) (hr n).le).1 (hr n).le
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hrbad n
  let c := ε / 2
  have hc : 0 < c := half_pos hε
  have hthick (n : ℕ) :
      ∃ T : GeodesicTriangle X, T.perimeter ≤ r n ∧
        ∃ p ∈ triangleSide T 0, ∀ q ∈ otherTriangleSides T 0,
          c * r n ≤ dist p q := by
    obtain ⟨T, hper, hslim⟩ :=
      exists_triangleSlimness_gt_sub (X := X) (r n) (c * r n) (hr n).le (mul_pos hc (hr n))
    obtain ⟨i, p, _, hp, _, hmax, _⟩ := exists_triangleSlimness_eq_dist T
    have hdist : c * r n ≤ Metric.infDist p (otherTriangleSides T i) := by
      rw [← hmax]
      have heq : ε * r n = c * r n + c * r n := by dsimp [c]; ring
      linarith [hratio n]
    refine ⟨rotateTriangle T i, (rotateTriangle_perimeter T i).trans_le hper, p, ?_, ?_⟩
    · simpa only [rotateTriangle_side, add_zero] using hp
    · intro q hq
      exact hdist.trans (Metric.infDist_le_dist_of_mem (rotateTriangle_otherSides_subset T i hq))
  choose T hper p hp hfat using hthick
  obtain ⟨ω, hω⟩ := existsFreeUltrafilter
  exact (exists_fat_triangle_in_cone hgeo T r hr hrInf c hc hper p hp hfat ω hω).2
    (htree ω hω (fun n => (T n).v 0) r hr hrInf)

end Geo05
