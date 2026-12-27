import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ContactIdentity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ContactRigidity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.MaxVolume
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_JOHN

open MeasureTheory
open scoped RealInnerProductSpace
namespace JointAnalysis.AN08.John

variable {n : ℕ} [NeZero n] {K : Set (Space n)}

theorem johnBounds (hk : IsSymmetricBody K) (hj : IsJohnPosition K) :
    HasContactDecomposition K ∧ ball n ⊆ K ∧ K ⊆ Metric.closedBall 0 (Real.sqrt n) := by
  have hc := contactIdentity hk hj
  refine ⟨hc, hj.1, ?_⟩
  obtain ⟨m, u, c, h⟩ := hc
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [contact_norm_sq h, ← h.2.2.1]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (h.2.1 i).le
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h.2.2.2.2 i x hx) 2

theorem johnOfContacts (hb : ball n ⊆ K) (hc : HasContactDecomposition K) :
    IsJohnPosition K := by
  refine ⟨hb, ?_⟩
  rintro E hs ⟨a, A, rfl⟩
  change volume (ellipsoid a A) ≤ volume (ball n)
  rw [volume_ellipsoid]
  exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
    (contactRigidity hb hc a A hs).1)


private theorem uniqueBall (hb : ball n ⊆ K) (hc : HasContactDecomposition K)
    (a : Space n) (B : Space n ≃ₗ[ℝ] Space n) (hs : ellipsoid a B ⊆ K)
    (hv : volume (ellipsoid a B) = volume (ball n)) :
    a = 0 ∧ ellipsoid a B = ball n := by
  obtain ⟨hle, he⟩ := contactRigidity hb hc a B hs
  have hd : |LinearMap.det B.toLinearMap| = 1 := by
    refine hle.eq_or_lt.resolve_right fun hlt => ?_
    obtain ⟨hp, hf⟩ := volume_ball_bounds n
    rw [volume_ellipsoid] at hv
    have h := ENNReal.mul_lt_mul_left hp.ne' hf.ne (ENNReal.ofReal_lt_one.mpr hlt)
    rw [hv, one_mul] at h
    exact lt_irrefl _ h
  obtain ⟨rfl, hn⟩ := he hd
  refine ⟨rfl, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change 0 + B x ∈ Metric.closedBall 0 1
    change x ∈ Metric.closedBall 0 1 at hx
    simpa only [zero_add, Metric.mem_closedBall, dist_zero_right, hn] using hx
  · intro x hx
    refine ⟨B.symm x, ?_, by simp⟩
    change B.symm x ∈ Metric.closedBall 0 1
    change x ∈ Metric.closedBall 0 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← hn, B.apply_symm_apply]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx

open private volume_linear from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.MaxVolume

theorem existsUniqueJohnEllipsoid (hk : IsSymmetricBody K) :
    ∃ A : Space n ≃ₗ[ℝ] Space n,
      ellipsoid 0 A ⊆ K ∧
      (∀ E ⊆ K, IsEllipsoid E → volume E ≤ volume (ellipsoid 0 A)) ∧
      (∀ (a : Space n) (B : Space n ≃ₗ[ℝ] Space n), ellipsoid a B ⊆ K →
        volume (ellipsoid a B) = volume (ellipsoid 0 A) →
        a = 0 ∧ ellipsoid a B = ellipsoid 0 A) ∧
      A.symm '' ellipsoid 0 A = ball n ∧
      IsSymmetricBody (A.symm '' K) ∧ IsJohnPosition (A.symm '' K) := by
  obtain ⟨A, ha, hm, he, hk', hj⟩ := exists_maximal_ellipsoid hk
  refine ⟨A, ha, hm, ?_, he, hk', hj⟩
  intro a B hs hv
  have hi : A.symm '' ellipsoid a B = ellipsoid (A.symm a) (B.trans A.symm) := by
    simp only [ellipsoid, Specs.JointAnalysis.AN08.John.ellipsoid, Set.image_image,
      map_add, LinearEquiv.trans_apply]
  have hs' := Set.image_mono (f := A.symm) hs
  rw [hi] at hs'
  have hv' : volume (ellipsoid (A.symm a) (B.trans A.symm)) = volume (ball n) := by
    rw [← hi, ← he, volume_linear, volume_linear, hv]
  obtain ⟨hz, hu⟩ := uniqueBall hj.1 (contactIdentity hk' hj) _ _ hs' hv'
  exact ⟨A.symm.map_eq_zero_iff.mp hz,
    Set.image_injective.mpr A.symm.injective (hi.trans (hu.trans he.symm))⟩

end JointAnalysis.AN08.John
