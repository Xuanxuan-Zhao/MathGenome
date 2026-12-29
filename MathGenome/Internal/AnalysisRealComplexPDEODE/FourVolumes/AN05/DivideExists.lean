import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DivideExists
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Germs
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RootCount
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
open Complex Real Metric Filter Topology
namespace FourVolumes.AN05
namespace Division
variable {n d : ℕ}

private def term (k i : ℕ) (t : ℂ) := if i < k then t ^ (k-1-i) else 0

private lemma expand (k : ℕ) (hk : k ≤ d) (t w : ℂ) :
    (∑ i : Fin d, term k i t * w ^ (i : ℕ)) * (t-w) = t^k - w^k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => term k i t * w ^ i)]
  rw [← Finset.sum_subset (Finset.range_mono hk) (f := fun i => term k i t * w ^ i)
    (by intro i _ hi; rw [Finset.mem_range] at hi; simp [term, hi])]
  have e : (∑ i ∈ Finset.range k, term k i t * w ^ i) =
      ∑ i ∈ Finset.range k, w ^ i * t ^ (k-1-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [term, Finset.mem_range.mp hi, mul_comm]
  rw [e, ← neg_sub w t, mul_neg, geom_sum₂_mul, neg_sub]

private def slope (a : Fin d → Cn n → ℂ) (i : Fin d) (p : Cn n × ℂ) :=
  term d i p.2 + ∑ j : Fin d, a j p.1 * term j i p.2

private lemma slope_eq (a : Fin d → Cn n → ℂ) (z : Cn n) {t w : ℂ} (h : t ≠ w) :
    (∑ i : Fin d, slope a i (z,t) * w ^ (i : ℕ)) =
      (monicFamily a (z,t) - monicFamily a (z,w)) / (t-w) := by
  apply (eq_div_iff (sub_ne_zero.mpr h)).2
  simp only [slope, monicFamily, add_mul, Finset.sum_add_distrib]
  rw [expand d le_rfl, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_sub, Finset.sum_sub_distrib] using
    congrArg (a j z * ·) (expand j j.isLt.le (d := d) t w)

private lemma drem {a : Fin d → Cn n → ℂ} {p : Cn n × ℂ}
    (ha : ∀ j, DifferentiableAt ℂ (a j) p.1) :
    DifferentiableAt ℂ (remainderFamily a) p := by
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((ha j).comp p differentiableAt_fst).mul (differentiableAt_snd.pow _)

private lemma dslope {a : Fin d → Cn n → ℂ} {p : Cn n × ℂ}
    (ha : ∀ j, DifferentiableAt ℂ (a j) p.1) (i : Fin d) :
    DifferentiableAt ℂ (slope a i) p := by
  have H (k : ℕ) : DifferentiableAt ℂ (fun q : Cn n × ℂ => term k i q.2) p := by
    unfold term
    split_ifs
    · exact differentiableAt_snd.pow _
    · exact differentiableAt_const _
  apply (H d).add
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((ha j).comp p differentiableAt_fst).mul (H j)

private lemma integrateSum {r : ℝ} (hr : 0 < r) (H : Fin d → ℂ → ℂ)
    (hc : ∀ i, ContinuousOn (H i) (sphere 0 r)) (w : ℂ) :
    (∑ i : Fin d, ((2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), H i t)) * w ^ (i : ℕ)) =
    (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), ∑ i : Fin d, H i t * w ^ (i : ℕ)) := by
  rw [circleIntegral.integral_fun_sum (f := fun i t => H i t * w ^ (i : ℕ))
    (fun i _ => ((hc i).mul continuousOn_const).circleIntegrable hr.le), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  simpa only [smul_eq_mul] using
    (circleIntegral.integral_smul_const (H i) (w ^ (i : ℕ)) 0 r).symm

private lemma combine {r : ℝ} (hr : 0 < r) (G P : ℂ → ℂ)
    (hg : DifferentiableOn ℂ G (closedBall 0 r))
    (hp : ContinuousOn P (sphere 0 r)) (hn : ∀ t ∈ sphere 0 r, P t ≠ 0)
    {w : ℂ} (hw : w ∈ ball 0 r) :
    G w = P w * ((2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), G t / P t / (t-w))) +
      (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), (P t - P w) / (t-w) * (G t / P t)) := by
  have htw (t) (ht : t ∈ sphere (0 : ℂ) r) : t - w ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem ht (fun h => (mem_ball.mp hw).ne (mem_sphere.mp h)))
  have hc := (hg.continuousOn.mono sphere_subset_closedBall).div hp hn
  have hs : ContinuousOn (fun t : ℂ => t-w) (sphere 0 r) :=
    continuousOn_id.sub continuousOn_const
  rw [mul_left_comm, ← mul_add, ← circleIntegral.integral_const_mul,
    ← circleIntegral.integral_add
      (f := fun t => P w * (G t / P t / (t-w))) (g := fun t => (P t - P w) / (t-w) * (G t / P t))
      ((continuousOn_const.mul (hc.div hs htw)).circleIntegrable hr.le)
      ((((hp.sub continuousOn_const).div hs htw).mul hc).circleIntegrable hr.le)]
  have h := (hg.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  simp only [smul_eq_mul] at h
  refine h.symm.trans (congrArg (_ * ·) (circleIntegral.integral_congr hr.le ?_))
  intro t ht
  dsimp
  have ht' := hn t ht
  have ht'' := htw t ht
  field_simp
  ring

private def joinPoint (p : Cn n × ℂ) : Cn (n+1) := Fin.snoc p.1 p.2

private lemma djoin : Differentiable ℂ (joinPoint (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simp [joinPoint]
  | cast j => simp [joinPoint]; fun_prop

private lemma reps (g : Rn n) :
    ∃ (f : Cn n → ℂ) (V : Set (Cn n)), (f : Germ (𝓝 (0 : Cn n)) ℂ) = g.val ∧
      IsOpen V ∧ 0 ∈ V ∧ DifferentiableOn ℂ f V := by
  obtain ⟨f,⟨V,hV,h0,hf⟩,e⟩ := g.property
  exact ⟨f,V,e,hV,h0,(holomorphicIff hV).mp hf⟩

end Division
open Division

theorem divideExists : Division.divideExists := by
  intro n d P g _hd hP
  obtain ⟨G,V,eg,ov,v0,dg⟩ := reps g
  choose a A ea oa a0 da using fun j : Fin d => reps (P.coeff j.val)
  have az (j : Fin d) : a j 0 = 0 := by
    change Germ.value (a j : Germ (𝓝 (0 : Cn n)) ℂ) = 0
    rw [ea]
    exact hP.2.2 j j.isLt
  have oj := ov.preimage (djoin (n := n)).continuous
  have j0 : ((0 : Cn n),(0 : ℂ)) ∈ joinPoint ⁻¹' V := by
    have e : joinPoint ((0 : Cn n),(0 : ℂ)) = 0 := by
      ext i
      induction i using Fin.lastCases <;> simp [joinPoint]
    exact Set.mem_preimage.mpr (e.symm ▸ v0)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (oj.mem_nhds j0)
  rw [← closedBall_prod_same] at sub
  have roots := RootCount.rootsEnterDisc (0 : Cn n) a r hr
    (fun j => ((da j).differentiableAt ((oa j).mem_nhds (a0 j))).continuousAt) az
  have allA : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ j, z ∈ A j :=
    eventually_all.mpr fun j => (oa j).mem_nhds (a0 j)
  obtain ⟨U,hU,ou,u0⟩ := _root_.mem_nhds_iff.mp
    ((roots.and allA).and (eventually_mem_set.mpr (ball_mem_nhds (0 : Cn n) hr)))
  have ha (z) (hz : z ∈ U) (j) : DifferentiableAt ℂ (a j) z :=
    (da j).differentiableAt ((oa j).mem_nhds ((hU hz).1.2 j))
  have hG (z) (hz : z ∈ U) (t) (ht : t ∈ closedBall (0 : ℂ) r) :
      joinPoint (z,t) ∈ V := sub ⟨ball_subset_closedBall (hU hz).2,ht⟩
  let B := monicFamily a
  have hB (p : Cn n × ℂ) (hp : p.1 ∈ U) : DifferentiableAt ℂ B p :=
    (differentiableAt_snd.pow d).add (drem (ha p.1 hp))
  have hn (z) (hz : z ∈ U) (t) (ht : t ∈ sphere (0 : ℂ) r) : B (z,t) ≠ 0 := by
    intro e
    exact (show ‖t‖ < r from (hU hz).1.1 t e).ne (by simpa using mem_sphere.mp ht)
  let S := (Prod.fst ⁻¹' U : Set (Cn n × ℂ)) ∩ joinPoint ⁻¹' V
  let W := S ∩ B ⁻¹' ({0}ᶜ : Set ℂ)
  have os : IsOpen S := (ou.preimage continuous_fst).inter oj
  have ow : IsOpen W :=
    (show ContinuousOn B S from fun p hp => (hB p hp.1).continuousAt.continuousWithinAt
      ).isOpen_inter_preimage os isClosed_singleton.isOpen_compl
  have hs : U ×ˢ sphere (0 : ℂ) r ⊆ W := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨⟨hz,hG z hz t (sphere_subset_closedBall ht)⟩,hn z hz t ht⟩
  let F := fun p => G (joinPoint p) / B p
  have df (p) (hp : p ∈ W) : DifferentiableAt ℂ F p := by
    have h := (dg.differentiableAt (ov.mem_nhds hp.1.2)).comp p (djoin p)
    unfold F
    simp only [div_eq_mul_inv]
    exact h.mul ((hB p hp.1.1).inv hp.2)
  let H := fun (i : Fin d) (p : Cn n × ℂ) => slope a i p * F p
  have dh (i) : DifferentiableOn ℂ (H i) W := fun p hp =>
    ((dslope (ha p.1 hp.1.1) i).mul (df p hp)).differentiableWithinAt
  let b := fun (i : Fin d) (z : Cn n) =>
    (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), H i (z,t))
  have db (i) : DifferentiableOn ℂ (b i) U :=
    (differentiableOn_const _).mul (paramCircle ou ow hr hs (dh i)).1
  let Q := fun p : Cn n × ℂ =>
    (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r), F (p.1,t) / (t-p.2))
  have dq : DifferentiableOn ℂ Q (U ×ˢ ball 0 r) :=
    cauchyTransformHolomorphic ou ow hr hs
      (show DifferentiableOn ℂ F W from fun p hp => (df p hp).differentiableWithinAt)
  refine ⟨G,a,b,Q,U,r,eg,ea,ou,u0,hr,fun j =>
    ⟨(holomorphicIff ou).mpr (fun z hz => (ha z hz j).differentiableWithinAt),
      (holomorphicIff ou).mpr (db j)⟩,
    fun z hz t ht => dg.differentiableAt (ov.mem_nhds (hG z hz t ht)),
    fun z hz => (hU hz).1.1,dq,
    fun p hp => (drem (p := p) (fun i =>
      (db i).differentiableAt (ou.mem_nhds hp.1))).differentiableWithinAt, ?_⟩
  intro z hz w hw
  have hc (i) : ContinuousOn (fun t => H i (z,t)) (sphere 0 r) :=
    (dh i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => hs ⟨hz,ht⟩)
  have er : remainderFamily b (z,w) = (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r),
      (B (z,t) - B (z,w)) / (t-w) * F (z,t)) := by
    refine (integrateSum hr (fun i t => H i (z,t)) hc w).trans
      (congrArg (_ * ·) (circleIntegral.integral_congr hr.le ?_))
    intro t ht
    have htw : t ≠ w := ne_of_mem_of_not_mem ht
      (fun h => (mem_ball.mp hw).ne (mem_sphere.mp h))
    dsimp only [H,B]
    rw [← slope_eq a z htw, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨?_,?_,er⟩
  · rw [er]
    apply combine hr (fun t => G (joinPoint (z,t))) (fun t => B (z,t)) _ _ (hn z hz) hw
    · intro t ht
      exact ((dg.differentiableAt (ov.mem_nhds (hG z hz t ht))).comp t
        ((djoin (z,t)).comp t (differentiableAt_const z |>.prodMk differentiableAt_id))).differentiableWithinAt
    · intro t _
      exact ((hB (z,t) hz).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  · simp only [Q,F,div_mul_eq_div_div, B, joinPoint]
end FourVolumes.AN05
