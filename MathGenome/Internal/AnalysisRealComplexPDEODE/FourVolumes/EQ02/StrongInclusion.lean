import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Barrier
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Inclusions
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Factor
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Calculus
open Set Metric Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace FourVolumes.EQ02.StrongInclusion
variable {n : ℕ}
variable {K U : Set (EuclideanSpace ℝ (Fin n))} {F : (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ} {x : ℝ → (EuclideanSpace ℝ (Fin n))}

private theorem velocity_bound (hc : CompactValuesOn U F)
    (hn : ∀ z ∈ frontier K, ∀ w ∈ F z, ∀ v, ExteriorNormal K z v → ⟪w, v⟫ ≤ 0)
    {y z v : (EuclideanSpace ℝ (Fin n))} {L : ℝ} (hy : y ∈ U) (hz : z ∈ U) (hk : z ∈ K)
    (he : infDist y K = dist y z) (hv : v ∈ F y)
    (hl : hausdorffDist (F y) (F z) ≤ L * dist y z) :
    ⟪y - z, v⟫ ≤ L * infDist y K ^ 2 := by
  rw [he]
  by_cases hyz : y = z
  · simp [hyz]
  have hd : Disjoint (ball y (dist y z)) K := by
    rw [← he]
    exact disjoint_ball_infDist
  have hf : z ∈ frontier K := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hk, closure_mono (Set.disjoint_left.mp hd :
      ball y (dist y z) ⊆ Kᶜ) ?_⟩
    rw [closure_ball y (dist_ne_zero.mpr hyz)]
    exact mem_closedBall.mpr (dist_comm z y).le
  obtain ⟨ay, by'⟩ := hc y hy
  obtain ⟨az, bz⟩ := hc z hz
  obtain ⟨w, hw, ew⟩ := bz.exists_infDist_eq_dist az v
  have hb := (infDist_le_hausdorffDist_of_mem hv
    (hausdorffEDist_ne_top_of_nonempty_of_bounded ay az by'.isBounded bz.isBounded)).trans hl
  rw [ew, dist_eq_norm, dist_eq_norm] at hb
  have hw' := hn z hf w hw (y - z) ⟨y, ⟨hk, hyz, hd⟩, rfl⟩
  rw [real_inner_comm] at hw'
  rw [dist_eq_norm]
  calc
    _ ≤ ⟪y - z, v - w⟫ := by rw [inner_sub_right]; linarith only [hw']
    _ ≤ ‖y - z‖ * ‖v - w‖ := real_inner_le_norm _ _
    _ ≤ ‖y - z‖ * (L * ‖y - z‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

private theorem comparison {u d : ℝ} {v z : (EuclideanSpace ℝ (Fin n))} (hz : z ∈ K)
    (he : infDist (x u) K = dist (x u) z)
    (hx : HasDerivAt x v u)
    (hd : HasDerivAt (fun r => infDist (x r) K ^ 2) d u) :
    d = 2 * ⟪x u - z, v⟫ := by
  have h := ((hx.sub_const z).norm_sq).sub hd
  have hzero := ACRules.zeroAtMin (x := fun r => ‖x r - z‖ ^ 2 - infDist (x r) K ^ 2)
    (t := u) (d := 2 * ⟪x u - z, v⟫ - d) (by
      filter_upwards with r
      apply sub_nonneg.mpr
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hz) 2)
    (by rw [he, dist_eq_norm, sub_self]) h
  exact (sub_eq_zero.mp hzero).symm

set_option maxHeartbeats 800000 in
theorem forward :
  ∀ {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)},
    IsClosed K → IsOpen U → K ⊆ U → CompactValuesOn U F → ConvexValuesOn U F →
    (∀ p ∈ U, ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      ∀ y ∈ ball p r ∩ U, ∀ z ∈ ball p r ∩ U,
        hausdorffDist (F y) (F z) ≤ L * dist y z) →
    (∀ z ∈ frontier K, ∀ w ∈ F z, ∀ v, ExteriorNormal K z v → ⟪w, v⟫ ≤ 0) →
    InclusionPath U F I x →
    ∀ s ∈ I, x s ∈ K → ∀ t ∈ I, s ≤ t → x t ∈ K := by
  intro n K U F I x hK _ hsub hc _ hl hn hx s hs hsk t ht hst
  obtain ⟨hI, _, hmap, hac, hv⟩ := hx
  have hseg := hI.uIcc_subset hs ht
  have hcont := (hac s t hseg).continuousOn
  rw [uIcc_of_le hst] at hseg hcont
  -- Choose the last contact on the compact segment.
  have hcompact : IsCompact (Icc s t ∩ x ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc hK)
      inter_subset_left
  obtain ⟨a, ⟨ha, hak⟩, hmax⟩ := hcompact.exists_isMaxOn
    ⟨s, ⟨le_rfl, hst⟩, hsk⟩ continuous_id.continuousOn
  change x a ∈ K at hak
  rcases ha.2.eq_or_lt with he | hat
  · rwa [← he]
  obtain ⟨r, L, hr, _, lip⟩ := hl _ (hsub hak)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hcont a ha) (r / 2) (half_pos hr)
  let b := min t (a + δ / 2)
  have hab : a < b := lt_min hat (by linarith)
  have hbt : b ≤ t := min_le_left _ _
  have hsmall : Icc a b ⊆ Icc s t := Icc_subset_Icc ha.1 hbt
  have hi := hsmall.trans hseg
  have hu := uIcc_of_le hab.le
  have hx' := hac a b (by rwa [hu])
  let D := fun u => infDist (x u) K ^ 2
  have hD : AbsolutelyContinuousOnInterval D a b := by
    have h := (lipschitz_infDist_pt K).comp_absolutelyContinuousOnInterval hx'
    simpa only [D, Function.comp_def, pow_two] using! h.mul h
  obtain ⟨g, hg, _⟩ := ACVector.ac_recovery hD
  rw [hu] at hg
  have hv' := ae_restrict_of_ae_restrict_of_subset hi hv
  have bound : ∀ᵐ u ∂volume.restrict (Icc a b), deriv D u ≤ (2 * L) * D u + 0 := by
    filter_upwards [hg, hv', ae_restrict_mem measurableSet_Icc] with u du vu hu'
    obtain ⟨v, hvel, dx⟩ := vu
    obtain ⟨z, hz, he⟩ := hK.exists_infDist_eq_dist ⟨_, hak⟩ (x u)
    have hy := hnear (hsmall hu') (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu'.1)]
      have hub := hu'.2.trans (min_le_right t (a + δ / 2))
      linarith)
    have hz' : dist z (x a) < r := by
      have hle : dist (x u) z ≤ dist (x u) (x a) := he ▸ infDist_le_dist_of_mem hak
      linarith only [hy, hle, dist_triangle z (x u) (x a), dist_comm z (x u)]
    have hyu := hmap (hi hu')
    have hbound := velocity_bound hc hn hyu (hsub hz) hz he hvel
      (lip _ ⟨mem_ball.mpr (by linarith only [hy, hr]), hyu⟩ _ ⟨mem_ball.mpr hz', hsub hz⟩)
    rw [du.deriv, comparison hz he dx du, add_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  have hend := Factor.forward (b := fun _ => 2 * L) (c := fun _ => 0) hD
    (integrableOn_const (measure_Icc_lt_top.ne)) (integrableOn_const (measure_Icc_lt_top.ne))
    bound b ⟨hab.le, le_rfl⟩
  have hDa : D a = 0 := by simp [D, infDist_zero_of_mem hak]
  simp only [hDa, mul_zero, intervalIntegral.integral_zero, add_zero] at hend
  have hbk : x b ∈ K := by
    apply (hK.mem_iff_infDist_zero ⟨_, hak⟩).mpr
    exact sq_eq_zero_iff.mp (le_antisymm hend (sq_nonneg _))
  exact (hab.not_ge (hmax (show b ∈ Icc s t ∩ x ⁻¹' K from
    ⟨⟨ha.1.trans hab.le, hbt⟩, hbk⟩))).elim

end FourVolumes.EQ02.StrongInclusion
