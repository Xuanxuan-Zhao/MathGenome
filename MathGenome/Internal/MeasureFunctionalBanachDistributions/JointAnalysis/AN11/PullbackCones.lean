import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WaveClosed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackCones
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
namespace JointAnalysis.AN11
open P102.U4 TopologicalSpace ContinuousLinearMap Set Metric Filter
open scoped ContDiff Topology
variable {d m : ℕ} {U : Opens (Space d)} {V : Opens (Space m)}

open NormedSpace

private def rays (S : Set (Space m)) := {v : Space m | v ≠ 0 ∧ normalize v ∈ S}

private lemma rays_open {S : Set (Space m)} (hS : IsOpen S) : IsOpenCone (rays S) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, fun h => h.1 rfl, ?_⟩
  · intro v hv
    have h : ContinuousAt (fun z : Space m => normalize z) v :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv.1)).smul continuousAt_id
    exact inter_mem (isOpen_ne.mem_nhds hv.1) (h (hS.mem_nhds hv.2))
  · intro v hv t ht
    exact ⟨smul_ne_zero ht.ne' hv.1, by rw [normalize_smul_of_pos ht]; exact hv.2⟩

private lemma shrink {x : Space d} {S : Set (Space d)} (h : S ∈ 𝓝 x) :
    ∃ X, IsOpen X ∧ x ∈ X ∧ IsCompact (closure X) ∧ closure X ⊆ S := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr,
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
    closure_ball_subset_closedBall.trans hs⟩

private lemma uniformBound (A : Space m →L[ℝ] Space d) (z : Space d)
    {K : Set (Space m)} {T : Set ℝ} (hK : IsCompact K) (hT : IsCompact T)
    (h : ∀ v ∈ K, ∀ t ∈ T, t • A v ≠ (1-t) • z) :
    ∃ (B : Set (Space m →L[ℝ] Space d)) (L : Set (Space d)) (G : Set (Space m)) (c : ℝ),
      B ∈ 𝓝 A ∧ IsOpen L ∧ z ∈ L ∧ IsOpen G ∧ K ⊆ G ∧ 0 < c ∧
      ∀ D ∈ B, ∀ w ∈ L, ∀ v ∈ G, ∀ t ∈ T, c ≤ ‖t • D v - (1-t) • w‖ := by
  let N := {p : ((Space m →L[ℝ] Space d) × Space d × ℝ) × Space m × ℝ |
    p.1.2.2 < ‖p.2.2 • p.1.1 p.2.1 - (1-p.2.2) • p.1.2.1‖}
  have hn : IsOpen N := by
    apply isOpen_lt
    · fun_prop
    · fun_prop
  obtain ⟨P,Q,hP,hQ,hp,hq,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (A,z,(0 : ℝ)))) (hK.prod hT) hn (by
      rintro ⟨a,v,t⟩ ⟨ha,hv,ht⟩
      obtain rfl : a = (A,z,0) := ha
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (h v hv t ht)))
  obtain ⟨G,R,hG,_,hg,hr,hgr⟩ := generalized_tube_lemma hK hT hQ hq
  obtain ⟨B,hB,M,hM,hbm⟩ := mem_nhds_prod_iff.mp (hP.mem_nhds (hp (mem_singleton _)))
  obtain ⟨L,I,hL,hz,hI,hi,hli⟩ := mem_nhds_prod_iff'.mp hM
  obtain ⟨c,hc,hci⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (hI.mem_nhds hi)))) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioi 0 ∧ c ∈ I).exists
  refine ⟨B,L,G,c,hB,hL,hz,hG,hg,hc,?_⟩
  intro D hd w hw v hv t ht
  exact le_of_lt (hsub (a := ((D,w,c),v,t)) ⟨hbm ⟨hd,hli ⟨hw,hci⟩⟩,hgr ⟨hv,hr ht⟩⟩)

private lemma separate (u : DistributionSpace ℂ V) (y : Space m)
    (A : Space m →L[ℝ] Space d) (z : Space d)
    (h₀ : ∀ η, (y, η) ∈ wavefrontSet u → A η ≠ 0)
    (hz : ∀ η, (y, η) ∈ wavefrontSet u → A η ≠ z)
    (v : Space m) (hv : (y,v) ∈ wavefrontSet u) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (he : z = 0 → t = 1) :
    t • A v ≠ (1-t) • normalize z := by
  intro h
  have ht1 : t ≠ 1 := by
    intro e
    subst t
    exact h₀ v hv (by simpa using h)
  have hn : z ≠ 0 := fun e => ht1 (he e)
  have ht0 : t ≠ 0 := by
    intro e
    subst t
    exact hn ((normalize_eq_zero_iff z).mp (by simpa using h.symm))
  have ha := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
  have hb := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hs : 0 < ‖z‖ / (1-t) * t := mul_pos (div_pos (norm_pos_iff.mpr hn) ha) hb
  apply hz _ ((wavefrontSet_conic u y v _ hs).mpr hv)
  rw [map_smul, mul_smul, h, smul_smul, div_mul_cancel₀ _ ha.ne', norm_smul_normalize]

private lemma rescale (D : Space m →L[ℝ] Space d) (η : Space m) (ξ : Space d)
    (hn : η ≠ 0) (c : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖t • D (normalize η) - (1-t) • normalize ξ‖) :
    c * (‖η‖ + ‖ξ‖) ≤ ‖D η - ξ‖ := by
  let r := ‖η‖ + ‖ξ‖
  have hr : 0 < r := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hn) (norm_nonneg _)
  have ht : ‖η‖ / r ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) hr.le, (div_le_one hr).mpr (le_add_of_nonneg_right (norm_nonneg _))⟩
  have e : r * (1 - ‖η‖ / r) = ‖ξ‖ := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
    exact add_sub_cancel_left _ _
  have b := mul_le_mul_of_nonneg_left (h _ ht) hr.le
  rw [← Real.norm_of_nonneg hr.le, ← norm_smul, Real.norm_of_nonneg hr.le, smul_sub, smul_smul, smul_smul,
    mul_div_cancel₀ _ hr.ne', e, ← map_smul, norm_smul_normalize, norm_smul_normalize,
    mul_comm] at b
  exact b

set_option maxHeartbeats 600000 in
theorem pullbackCones : Expected.pullbackCones := by
  intro d m U V F u x₀ ξ₀ hx hmap hF h₀ hξ
  let y := F x₀
  have hy : y ∈ V := hmap hx
  let A := fun x => adjoint (fderiv ℝ F x)
  obtain ⟨W,hW,hw⟩ := isClosed_induced_iff.mp (wavefrontSet_isClosed u)
  have wf (p : Space m × Space m) (hp : p.1 ∈ V) (hn : p.2 ≠ 0) :
      p ∈ W ↔ p ∈ wavefrontSet u :=
    Set.ext_iff.mp hw ⟨p,hp,hn⟩
  let K := sphere (0 : Space m) 1 ∩ (fun v => (y,v)) ⁻¹' W
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right
    (hW.preimage (continuous_const.prodMk continuous_id))
  let T := Icc (0 : ℝ) 1 ∩ {t | ξ₀ = 0 → t = 1}
  have hT : IsCompact T := by
    by_cases h : ξ₀ = 0
    · simp only [T,h,true_implies]
      exact isCompact_Icc.inter_right (isClosed_eq continuous_id continuous_const)
    · simpa [T,h] using (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have unit_ne (v : Space m) (hv : v ∈ sphere (0 : Space m) 1) : v ≠ 0 := by
    intro e
    simp [e] at hv
  obtain ⟨B,L,G,c,hB,hL,hz,hG,hkg,hc,est⟩ :=
    uniformBound (A x₀) (normalize ξ₀) hK hT (fun v hv t ht =>
      separate u y (A x₀) ξ₀ h₀ hξ v ((wf (y,v) hy (unit_ne v hv.1)).mp hv.2) t ht.1 ht.2)
  obtain ⟨O,R,ho,_,hyo,hr,havoid⟩ := generalized_tube_lemma
    (isCompact_singleton (x := y)) ((isCompact_sphere (0 : Space m) 1).inter_right
      hG.isClosed_compl) hW.isOpen_compl (by
        rintro ⟨a,v⟩ ⟨ha,hv,hout⟩ hmem
        obtain rfl : a = y := ha
        exact hout (hkg ⟨hv,hmem⟩))
  obtain ⟨Y,hY,hyY,hcy,hsub⟩ := shrink (inter_mem (V.isOpen.mem_nhds hy)
    (ho.mem_nhds (hyo (mem_singleton _))))
  have hxU := U.isOpen.mem_nhds hx
  have hA : ContinuousAt A x₀ :=
    adjoint.continuous.continuousAt.comp
      ((hF.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).continuousAt hxU)
  have hf := hF.continuousOn.continuousAt hxU
  obtain ⟨X,hX,hxX,hcx,hxs⟩ := shrink (inter_mem hxU
    (inter_mem (hf (hY.mem_nhds hyY)) (hA hB)))
  refine ⟨X,Y,rays G,c,hX,hxX,hcx,fun _ h => (hxs h).1,hY,hyY,hcy,
    fun _ h => (hsub h).1,fun _ h => (hxs h).2.1,rays_open hG,?_,hc,?_,?_⟩
  · intro a ha η hη
    have hn : η ≠ 0 := hη.2.1
    refine ⟨hn,?_⟩
    have hs : normalize η ∈ sphere (0 : Space m) 1 := by
      rw [mem_sphere, dist_zero_right, norm_normalize hn]
    have hwf := (wavefrontSet_conic u a η _ (inv_pos.mpr (norm_pos_iff.mpr hn))).mpr hη
    by_contra hout
    exact havoid (a := (a,normalize η)) ⟨(hsub ha).2,hr ⟨hs,hout⟩⟩
      ((wf (a,normalize η) (hsub ha).1 (unit_ne _ hs)).mpr hwf)
  · intro x hx' η hη
    have b := est (A x) (hxs (subset_closure hx')).2.2 _ hz _ hη.2 1
      ⟨⟨zero_le_one, le_rfl⟩,fun _ => rfl⟩
    have b' : c ≤ ‖A x (normalize η)‖ := by simpa using b
    calc
      _ ≤ ‖A x (normalize η)‖ * ‖η‖ := mul_le_mul_of_nonneg_right b' (norm_nonneg _)
      _ = ‖A x η‖ := by
        rw [mul_comm, ← Real.norm_of_nonneg (norm_nonneg η), ← norm_smul,
          ← map_smul, norm_smul_normalize]
  · intro hn
    refine ⟨rays L,c,rays_open hL,⟨hn,hz⟩,hc,?_⟩
    intro x hx' η hη ξ hξ'
    exact rescale (A x) η ξ hη.1 c fun t ht =>
      est _ (hxs (subset_closure hx')).2.2 _ hξ'.2 _ hη.2 t ⟨ht,fun e => (hn e).elim⟩

end JointAnalysis.AN11
