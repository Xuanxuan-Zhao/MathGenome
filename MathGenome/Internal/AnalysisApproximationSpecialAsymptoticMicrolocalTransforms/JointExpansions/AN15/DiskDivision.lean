import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.DiskDivision
import Mathlib.Analysis.Normed.Operator.Banach
open Metric Set Filter Topology
noncomputable section
namespace JointExpansions.AN15
variable {r : ℝ}

instance diskComplete : CompleteSpace (DiskAlg r) := by
  have hc : IsClosed (diskAlgebra r : Set C(Disk r, ℂ)) := by
    apply isClosed_of_closure_subset
    intro f hf
    let p := 𝓝[(diskAlgebra r : Set C(Disk r, ℂ))] f
    have : p.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hf
    have ht : TendstoUniformlyOn extendDisk (extendDisk f) p (ball 0 r) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds f hε)] with g hg z hz
      rw [extendDisk_eq _ (ball_subset_closedBall hz), extendDisk_eq _ (ball_subset_closedBall hz)]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by rw [dist_comm]; exact hg)
    exact ht.tendstoLocallyUniformlyOn.differentiableOn self_mem_nhdsWithin isOpen_ball
  exact hc.completeSpace_coe

theorem diskRegular (hr : 0 < r) (G : DiskAlg r) :
    DiffContOnCl ℂ (extendDisk G.val) (ball 0 r) := by
  refine ⟨G.property, ?_⟩
  rw [closure_ball _ hr.ne', continuousOn_iff_continuous_domRestrict]
  exact G.val.continuous.congr (fun z => (extendDisk_eq _ z.property).symm)

def diskVariable (r : ℝ) : DiskAlg r :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, by
    apply differentiableOn_id.congr
    intro z hz
    rw [extendDisk_eq _ (ball_subset_closedBall hz)]
    rfl⟩

def diskMap (r : ℝ) : (ℂ × ℂ × DiskAlg r) →L[ℂ] DiskAlg r where
  toFun x := x.1 • (1 : DiskAlg r) - x.2.1 • diskVariable r + diskVariable r ^ 2 * x.2.2
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, add_smul, mul_add]
    abel
  map_smul' := by
    intro c x
    simp [smul_add, smul_sub, smul_smul]
  cont := by fun_prop

lemma diskMap_apply (a q : ℂ) (h : DiskAlg r) (z : Disk r) :
    (diskMap r (a,q,h)).val z = a - q*z.val + z.val^2 * h.val z := by
  change a * 1 - q*z.val + (diskVariable r ^ 2).val z * h.val z = _
  rw [sq, mul_one, sq]
  rfl

private lemma slopeRegular (hr : 0 < r) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 r)) :
    DiffContOnCl ℂ (dslope g 0) (ball 0 r) :=
  ⟨(Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hg.1,
   (continuousOn_dslope (mem_of_superset (ball_mem_nhds _ hr) subset_closure)).mpr
    ⟨hg.2, hg.differentiableAt isOpen_ball (mem_ball_self hr)⟩⟩

lemma diskMap_surjective (hr : 0 < r) : Function.Surjective (diskMap r) := by
  intro G
  let g := extendDisk G.val
  let u := dslope (dslope g 0) 0
  have hu : DiffContOnCl ℂ u (ball 0 r) := slopeRegular hr (slopeRegular hr (diskRegular hr G))
  have hc := hu.2
  rw [closure_ball _ hr.ne', continuousOn_iff_continuous_domRestrict] at hc
  let h : DiskAlg r := ⟨⟨_, hc⟩, by
    apply hu.1.congr
    intro z hz
    rw [extendDisk_eq _ (ball_subset_closedBall hz)]
    rfl⟩
  refine ⟨(g 0, -deriv g 0, h), Subtype.ext (ContinuousMap.ext fun z => ?_)⟩
  rw [diskMap_apply, ← extendDisk_eq G.val z.property]
  change g 0 - -deriv g 0 * z.val + z.val ^ 2 * u z.val = g z.val
  have e := sub_smul_dslope g 0 z.val
  have d := sub_smul_dslope (dslope g 0) 0 z.val
  rw [sub_zero, smul_eq_mul] at e d
  rw [dslope_same] at d
  unfold u
  rw [sq, mul_assoc, d, mul_sub, e]
  ring

lemma diskEstimate (hr : 0 < r) (a q : ℂ) (h G : DiskAlg r)
    (he : diskMap r (a,q,h) = G) :
    a = extendDisk G.val 0 ∧ q = -deriv (extendDisk G.val) 0 ∧
    ‖q‖ ≤ ‖G‖ / r ∧ ‖h‖ ≤ 3 * ‖G‖ / r^2 ∧
    ‖a‖ + ‖q‖ + ‖h‖ ≤ (1 + 1/r + 3/r^2) * ‖G‖ := by
  have eq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      extendDisk G.val z = a - q*z + z^2 * extendDisk h.val z := by
    rw [← he, extendDisk_eq _ hz, diskMap_apply, extendDisk_eq _ hz]
  have bd (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : ‖extendDisk G.val z‖ ≤ ‖G‖ := by
    rw [extendDisk_eq _ hz]
    exact G.val.norm_coe_le_norm _
  have hz := mem_closedBall_self (x := (0 : ℂ)) hr.le
  have ha : a = extendDisk G.val 0 := by simp [eq 0 hz]
  have ba : ‖a‖ ≤ ‖G‖ := ha ▸ bd 0 hz
  have dh := ((diskRegular hr h).differentiableAt isOpen_ball (mem_ball_self hr)).hasDerivAt
  have di := hasDerivAt_id' (𝕜 := ℂ) 0
  have dg := (((di.const_mul q).const_sub a).add ((di.pow 2).mul dh))
  have dd := (dg.congr_of_eventuallyEq (f₁ := extendDisk G.val)
    (by filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz' using eq z hz')).deriv
  have hq : q = -deriv (extendDisk G.val) 0 := by simp [dd]
  have bq : ‖q‖ ≤ ‖G‖ / r := by
    rw [hq, norm_neg]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (diskRegular hr G)
      (fun z hz' => bd z (sphere_subset_closedBall hz'))
  have bh : ‖h‖ ≤ 3 * ‖G‖ / r^2 := by
    apply (ContinuousMap.norm_le h.val (by positivity : 0 ≤ 3 * ‖G‖ / r^2)).mpr
    intro z
    rw [← extendDisk_eq _ z.property]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (diskRegular hr h) _
      (by rw [closure_ball _ hr.ne']; exact z.property)
    rw [frontier_ball _ hr.ne']
    intro w hw
    have hw' := sphere_subset_closedBall hw
    have ew : ‖w‖ = r := by simpa [mem_sphere] using hw
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [mul_comm, show r^2 = ‖w^2‖ by rw [norm_pow, ew], ← norm_mul,
      show w^2 * extendDisk h.val w = extendDisk G.val w - (a - q*w) by rw [eq w hw']; ring]
    refine (norm_sub_le _ _).trans ?_
    have b := norm_sub_le a (q*w)
    rw [norm_mul, ew] at b
    linarith [bd w hw', (le_div_iff₀ hr).mp bq]
  refine ⟨ha, hq, bq, bh, ?_⟩
  calc
    _ ≤ ‖G‖ + ‖G‖ / r + 3 * ‖G‖ / r^2 := add_le_add (add_le_add ba bq) bh
    _ = _ := by ring

theorem diskDivision : DiskDivisionSpec := by
  intro r hr
  have hk : (diskMap r).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,q,h⟩ he
    have b := (diskEstimate hr a q h 0 he).2.2.2.2
    rw [norm_zero, mul_zero] at b
    have ha : a = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg q, norm_nonneg h])
    have hq : q = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg a, norm_nonneg h])
    have hh : h = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg a, norm_nonneg q])
    rw [ha,hq,hh]
    rfl
  let L := ContinuousLinearEquiv.ofBijective (diskMap r) hk
    (LinearMap.range_eq_top.mpr (diskMap_surjective hr))
  refine ⟨inferInstance, L, diskMap_apply, fun G => ?_⟩
  exact diskEstimate hr (L.symm G).1 (L.symm G).2.1 (L.symm G).2.2 G (L.apply_symm_apply G)

end JointExpansions.AN15
