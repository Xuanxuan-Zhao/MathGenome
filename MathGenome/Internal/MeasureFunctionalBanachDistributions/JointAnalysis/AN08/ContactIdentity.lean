import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ContactSeparation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ContactVariation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.VolumeRatio
import Batteries.Tactic.OpenPrivate

namespace JointAnalysis.AN08.John
open Matrix MeasureTheory
open scoped RealInnerProductSpace
open Specs.JointAnalysis.AN08.John (contactCone)
open private trace_rankOne rankOne from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ContactSeparation

variable {n : ℕ} [NeZero n] {K : Set (Space n)}

private theorem det_bound (hj : IsJohnPosition K) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.toEuclideanLin '' ball n ⊆ K) : A.det ≤ 1 := by
  by_contra! hd
  have hd' : 1 < LinearMap.det A.toEuclideanLin := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    exact hd
  have hi := isUnit_iff_ne_zero.mpr (zero_lt_one.trans hd').ne'
  let L := LinearMap.equivOfIsUnitDet hi
  have hs : ellipsoid 0 L ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    change 0 + L x ∈ K
    rw [zero_add, show L x = _ from LinearMap.equivOfIsUnitDet_apply hi x]
    exact ha ⟨x, hx, rfl⟩
  have hmax := hj.2 _ hs ⟨0, L, rfl⟩
  rw [volume_ellipsoid, show L.toLinearMap = A.toEuclideanLin from
    LinearMap.coe_equivOfIsUnitDet hi] at hmax
  obtain ⟨hp, hf⟩ := volume_ball_bounds n
  have hlt := ENNReal.one_lt_ofReal.mpr (hd'.trans_le (le_abs_self _))
  exact (not_lt_of_ge hmax) (by
    simpa only [one_mul] using ENNReal.mul_lt_mul_left hp.ne' hf.ne hlt)

private theorem identity_mem (hk : IsSymmetricBody K) (hj : IsJohnPosition K) :
    1 ∈ contactCone K := by
  by_contra h
  obtain ⟨H, hs, ht, hn⟩ := contactSeparation hk hj.1 h
  have hv := contactVariation hk hj.1 H hs ht (by
    intro u hu
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hn u hu)
  obtain ⟨t, ha, hd⟩ := hv.exists
  exact (det_bound hj _ ha).not_gt hd

private theorem contact_boundary (hb : ball n ⊆ K) {u : Space n}
    (hu : u ∈ polar K ∩ frontier (ball n)) : u ∈ frontier K := by
  have h := hu.2
  change u ∈ frontier (Metric.closedBall (0 : Space n) 1) at h
  rw [frontier_closedBall _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at h
  refine ⟨subset_closure (hb ?_), ?_⟩
  · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right, h])
  intro hint
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hm : u + (r / 2) • u ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), h, mul_one]
    exact half_lt_self hr
  have hl := (abs_le.mp (hu.1 _ (hrK hm))).2
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h] at hl
  linarith

theorem contactIdentity (hk : IsSymmetricBody K) (hj : IsJohnPosition K) :
    HasContactDecomposition K := by
  classical
  obtain ⟨ι, inst, u, c, hu, hc, he⟩ := identity_mem hk hj
  let J := {i : ι // c i ≠ 0}
  let e := (Fintype.equivFin J).symm
  let f := fun i => c i • rankOne (u i)
  have he' : ∑ j, c (e j) • rankOne (u (e j)) = 1 := by
    change ∑ j, f (e j) = 1
    rw [e.sum_comp (fun i : J => f i)]
    have hz : ∑ i : {i : ι // ¬ c i ≠ 0}, f i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp only [f, not_not.mp i.property, zero_smul]
    have hs := Fintype.sum_subtype_add_sum_subtype (fun i => c i ≠ 0) f
    rw [hz, add_zero] at hs
    exact hs.trans he
  refine ⟨Fintype.card J, fun j => u (e j), fun j => c (e j),
    fun j => ⟨contact_boundary hj.1 (hu _), (hu _).2⟩,
    fun j => lt_of_le_of_ne (hc _) (e j).property.symm, ?_, ?_, fun j => (hu _).1⟩
  · have ht := congrArg Matrix.trace he'
    rw [trace_sum, trace_one, Fintype.card_fin] at ht
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ht
    rw [trace_smul, trace_rankOne (hu (e j)), smul_eq_mul, mul_one]
  · simpa only [rankOne] using he'

end JointAnalysis.AN08.John
