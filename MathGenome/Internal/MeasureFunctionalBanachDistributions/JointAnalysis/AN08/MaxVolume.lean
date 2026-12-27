import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.VolumeRatio
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory
open scoped Pointwise
namespace JointAnalysis.AN08.John
variable {n : ℕ} [NeZero n] {K : Set (Space n)}

private lemma small_ball (h : IsSymmetricBody K) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall 0 r ⊆ K := by
  obtain ⟨x,hx⟩ := h.2.2.1
  have hn : -x ∈ interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    rw [h.2.2.2]
    exact continuous_neg.continuousAt.preimage_mem_nhds
      (show K ∈ nhds (- -x) by simpa using mem_interior_iff_mem_nhds.mp hx)
  have hz := h.2.1.interior.midpoint_mem hx hn
  rw [midpoint_eq_smul_add, add_neg_cancel, smul_zero] at hz
  exact Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)

private lemma centered (h : IsSymmetricBody K) {a : Space n}
    {A : Space n ≃ₗ[ℝ] Space n} (hs : ellipsoid a A ⊆ K) :
    ∀ x ∈ ball n, A x ∈ K := by
  intro x hx
  have hn : -x ∈ ball n := by
    simpa [ball, Specs.JointAnalysis.AN08.John.ball, Metric.mem_closedBall] using hx
  have hm : -(a + A (-x)) ∈ K := by
    rw [h.2.2.2]
    exact Set.neg_mem_neg.mpr (hs ⟨-x,hn,rfl⟩)
  have ht := h.2.1.midpoint_mem (show a + A x ∈ K from hs ⟨x,hx,rfl⟩) hm
  rw [map_neg, midpoint_eq_smul_add, show a + A x + -(a + -A x) = A x + A x by abel,
    ← midpoint_eq_smul_add, midpoint_self] at ht
  exact ht

private lemma compact_maps (h : IsSymmetricBody K) :
    IsCompact {T : Space n →L[ℝ] Space n | ∀ x ∈ ball n, T x ∈ K} := by
  obtain ⟨C,hC⟩ := h.1.exists_bound_of_continuousOn continuous_id.continuousOn
  apply (isCompact_closedBall 0 (max C 0)).of_isClosed_subset
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      h.1.isClosed.preimage (continuous_id.clm_apply (continuous_const (y := x)))
  · intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    exact T.opNorm_le_of_unit_norm (le_max_right _ _) fun x hx =>
      (hC _ (hT x (by change x ∈ Metric.closedBall 0 1
                      simp [Metric.mem_closedBall,hx]))).trans (le_max_left _ _)

private lemma maximal_map (h : IsSymmetricBody K) :
    ∃ A : Space n ≃ₗ[ℝ] Space n, ellipsoid 0 A ⊆ K ∧
      ∀ E ⊆ K, IsEllipsoid E → volume E ≤ volume (ellipsoid 0 A) := by
  obtain ⟨r,hr,hs⟩ := small_ball h
  let R := r • ContinuousLinearMap.id ℝ (Space n)
  have hR : ∀ x ∈ ball n, R x ∈ K := by
    intro x hx
    apply hs
    change x ∈ Metric.closedBall 0 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    change ‖r • x‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hx
  have hp : 0 < |R.det| := by
    change 0 < |LinearMap.det (r • (LinearMap.id : Space n →ₗ[ℝ] Space n))|
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact abs_pos.mpr (pow_ne_zero _ hr.ne')
  obtain ⟨T,hT,hm⟩ := (compact_maps h).exists_isMaxOn ⟨R,hR⟩
    (f := fun T => |T.det|) ContinuousLinearMap.continuous_det.abs.continuousOn
  have ht : T.det ≠ 0 := abs_pos.mp (hp.trans_le (hm hR))
  let A := LinearMap.equivOfDetNeZero T.toLinearMap ht
  refine ⟨A, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simp only [zero_add]
    exact hT x hx
  · rintro E hsE ⟨a,B,rfl⟩
    change volume (ellipsoid a B) ≤ _
    rw [volume_ellipsoid, volume_ellipsoid]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hb : ∀ x ∈ ball n, B.toContinuousLinearEquiv.toContinuousLinearMap x ∈ K :=
      centered h hsE
    exact @hm B.toContinuousLinearEquiv.toContinuousLinearMap hb

private lemma image_body (h : IsSymmetricBody K) (L : Space n ≃ₗ[ℝ] Space n) :
    IsSymmetricBody (L '' K) := by
  let e := L.toContinuousLinearEquiv.toHomeomorph
  refine ⟨h.1.image e.continuous, h.2.1.linear_image L.toLinearMap, ?_, ?_⟩
  · change (interior (e '' K)).Nonempty
    rw [← e.image_interior]
    exact h.2.2.1.image e
  · calc
      L '' K = L '' (-K) := congrArg (Set.image L) h.2.2.2
      _ = -(L '' K) := by
        rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
        simp only [map_neg]

private lemma volume_linear (L : Space n ≃ₗ[ℝ] Space n) (E : Set (Space n)) :
    volume (L '' E) = ENNReal.ofReal |LinearMap.det L.toLinearMap| * volume E := by
  simpa only [zero_add] using volume_affine_image 0 L E

theorem exists_maximal_ellipsoid (h : IsSymmetricBody K) :
    ∃ A : Space n ≃ₗ[ℝ] Space n,
      ellipsoid 0 A ⊆ K ∧
      (∀ E ⊆ K, IsEllipsoid E → volume E ≤ volume (ellipsoid 0 A)) ∧
      A.symm '' ellipsoid 0 A = ball n ∧
      IsSymmetricBody (A.symm '' K) ∧ IsJohnPosition (A.symm '' K) := by
  obtain ⟨A,ha,hm⟩ := maximal_map h
  have he : A.symm '' ellipsoid 0 A = ball n := by
    simp [ellipsoid, Specs.JointAnalysis.AN08.John.ellipsoid, Set.image_image, ball]
  refine ⟨A,ha,hm,he,image_body h _, ?_, ?_⟩
  · change ball n ⊆ A.symm '' K
    rw [← he]
    exact Set.image_mono ha
  intro E hs hE
  have hsub : A '' E ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hs hx
    simpa using hy
  have hi : IsEllipsoid (A '' E) := by
    obtain ⟨a,B,rfl⟩ := hE
    refine ⟨A a, B.trans A, ?_⟩
    simp only [Specs.JointAnalysis.AN08.John.ellipsoid, Set.image_image,
      map_add, LinearEquiv.trans_apply]
  have hv := mul_le_mul_of_nonneg_left (hm _ hsub hi)
    (show 0 ≤ ENNReal.ofReal |LinearMap.det A.symm.toLinearMap| from zero_le)
  rw [← volume_linear, ← volume_linear, he] at hv
  simpa [Set.image_image] using hv

end JointAnalysis.AN08.John
