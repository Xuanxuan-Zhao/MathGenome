import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C03_BOUNDARY_LEVI
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BoundarySuffices
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_PULLBACK
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology Complex Metric
namespace FourVolumes.AN05
open Collar
namespace Boundary
open private testLine from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
variable {n : ℕ} {D : Set (Cn n)} {ρ : Cn n → ℝ} {p v : Cn n}
private lemma realDz (h : DifferentiableAt ℝ ρ p) (v : Cn n) :
    fderiv ℝ ρ p v = 2 * (dz ρ p v).re := by
  let e := fun j : Fin n => (Pi.single j 1 : Cn n)
  have ei (j : Fin n) : I • e j = Pi.single j I := by
    funext k
    by_cases hk : k = j <;> simp [e, hk]
  have ev : ∑ j, v j • e j = v := by
    funext k
    simp [Finset.sum_apply, e, Pi.single_apply]
  have dc := ofRealCLM.differentiableAt.comp p h
  conv => lhs; rw [← ev, map_sum]
  rw [dz, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq : v j • e j = (v j).re • e j + (v j).im • (I • e j) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [eq, ei]
  change _ = 2 * (partialZ j (ofRealCLM ∘ ρ) p * _).re
  simp only [partialZ,partialX,partialY,dc.lineDeriv_eq_fderiv,
    fderiv_comp p ofRealCLM.differentiableAt h, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  simp [e, div_eq_mul_inv]
  ring

private lemma scaleDz (a : ℂ) (v : Cn n) : dz ρ p (a • v) = a * dz ρ p v := by
  simp only [dz, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

-- Choose the quadratic coefficient so the second radial derivative is half the trace.
private lemma correction (h : DifferentiableAt ℝ ρ p) (hn : fderiv ℝ ρ p ≠ 0)
    (H : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (ht : H v v + H (I • v) (I • v) < 0) :
    ∃ w : Cn n, ∀ a : ℂ, ‖a‖ = 1 →
      H (a • v) (a • v) + fderiv ℝ ρ p ((2 : ℝ) • (a ^ 2 • w)) < 0 := by
  obtain ⟨b,hb⟩ : ∃ b, dz ρ p b ≠ 0 := by
    by_contra! he
    apply hn
    ext x
    simp [realDz h, he]
  let c : ℂ := ⟨(H (I • v) (I • v) - H v v) / 8, (H v (I • v) + H (I • v) v) / 8⟩
  refine ⟨(c / dz ρ p b) • b, fun a ha => ?_⟩
  rw [map_smul (fderiv ℝ ρ p) (2 : ℝ), realDz h, scaleDz, scaleDz, div_mul_cancel₀ _ hb]
  have eq : a • v = a.re • v + a.im • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
  rw [eq]
  have e : a.re ^ 2 + a.im ^ 2 = 1 := by
    simpa [ha, normSq_apply, pow_two] using (Complex.sq_norm a).symm
  simp only [map_add,map_smul,add_apply,
    smul_apply, smul_eq_mul, pow_two, mul_re, mul_im, c]
  linear_combination ht / 2 + (H v v + H (I • v) (I • v)) / 2 * e

private lemma descent {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ Icc 0 r, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Ioo 0 r, g s < 0) : f r < f 0 := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun s hs => (h s hs).continuousAt.continuousWithinAt) ?_
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  rw [interior_Icc]
  exact fun s hs => (h s (Ioo_subset_Icc_self hs)).deriv.trans_lt (hg s hs)

-- Compactness makes the sign uniform in the direction. Apply descent twice.
set_option maxHeartbeats 1000000 in
private lemma disc (hd : ContDiffAt ℝ 3 ρ p) (hz : ρ p = 0) (hv : dz ρ p v = 0)
    (w : Cn n) (hw : ∀ a : ℂ, ‖a‖ = 1 →
      fderiv ℝ (fderiv ℝ ρ) p (a • v) (a • v) +
        fderiv ℝ ρ p ((2 : ℝ) • (a ^ 2 • w)) < 0) :
    ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → ρ (p + z • v + z ^ 2 • w) < 0 := by
  let X := fun (s : ℝ) (a : ℂ) => p + s • (a • v) + s ^ 2 • (a ^ 2 • w)
  let Y := fun (s : ℝ) (a : ℂ) => a • v + (2 * s) • (a ^ 2 • w)
  let Z := fun (a : ℂ) => (2 : ℝ) • (a ^ 2 • w)
  let g := fun s a => fderiv ℝ ρ (X s a) (Y s a)
  let k := fun s a => fderiv ℝ (fderiv ℝ ρ) (X s a) (Y s a) (Y s a) +
    fderiv ℝ ρ (X s a) (Z a)
  have hu : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a ∈ sphere (0 : ℂ) 1,
      ContDiffAt ℝ 3 ρ (X s a) ∧ k s a < 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro a ha
    have hX : ContinuousAt (fun q : ℝ × ℂ => X q.1 q.2) (0,a) := by unfold X; fun_prop
    have hY : ContinuousAt (fun q : ℝ × ℂ => Y q.1 q.2) (0,a) := by unfold Y; fun_prop
    have d : ContDiffAt ℝ 3 ρ (X 0 a) := by simpa [X]
    have d' := d.fderiv_right (m := 2) (by norm_num)
    have hk : ContinuousAt (fun q : ℝ × ℂ => k q.1 q.2) (0,a) :=
      ((((d'.fderiv_right (m := 1) (by norm_num)).continuousAt.comp (f := fun q : ℝ × ℂ => X q.1 q.2) (x := (0,a)) hX).clm_apply hY).clm_apply hY).add
        ((d'.continuousAt.comp (f := fun q : ℝ × ℂ => X q.1 q.2) (x := (0,a)) hX).clm_apply (show ContinuousAt (fun q : ℝ × ℂ => Z q.2) (0,a) by unfold Z; fun_prop))
    exact (hX.eventually (d.eventually (by simp))).and
      (hk.eventually (gt_mem_nhds (by simpa [k,X,Y,Z] using hw a (by simpa using ha))))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [ball_mem_nhds (0 : ℂ) hε] with z hz' hn
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  let a := (r⁻¹ : ℝ) • z
  have ha : a ∈ sphere (0 : ℂ) 1 := by
    simp [a,abs_of_pos hr, show ‖z‖ = r from rfl, hr.ne']
  have hs (s) (h : s ∈ Icc 0 r) : ContDiffAt ℝ 3 ρ (X s a) ∧ k s a < 0 :=
    he (show s ∈ ball (0 : ℝ) ε by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h.1]
      exact h.2.trans_lt (by simpa [r] using hz')) a ha
  have dx (s) : HasDerivAt (fun t => X t a) (Y s a) s := by
    simpa [X,Y,sq,two_mul] using! (((hasDerivAt_id' s).smul_const (a • v)).const_add p).add
      (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).smul_const ((a*a) • w))
  have dy (s) : HasDerivAt (fun t => Y t a) (Z a) s := by
    simpa [Y,Z] using (((hasDerivAt_id' s).const_mul 2).smul_const (a ^ 2 • w)).const_add (a • v)
  have dg (s) (h : s ∈ Icc 0 r) : HasDerivAt (fun t => g t a) (k s a) s := by
    have d := ((hs s h).1.fderiv_right (m := 2) (by norm_num)).differentiableAt (by decide)
    exact (d.hasFDerivAt.comp_hasDerivAt s (dx s)).clm_apply (dy s)
  have res : ρ (X r a) < ρ (X 0 a) := by
    apply descent (f := fun t => ρ (X t a)) (g := fun t => g t a) hr
    · exact fun s h => ((hs s h).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (dx s)
    intro s h
    have l := descent (f := fun t => g t a) (g := fun t => k t a) h.1
      (fun t ht => dg t ⟨ht.1,ht.2.trans h.2.le⟩)
      (fun t ht => (hs t ⟨ht.1.le,(ht.2.trans h.2).le⟩).2)
    simpa [g,X,Y, realDz (hd.differentiableAt (by decide)), scaleDz, hv] using l
  have ea : (r : ℂ) * a = z := by
    rw [← smul_eq_mul, Complex.coe_smul]
    exact smul_inv_smul₀ hr.ne' z
  simpa [X, ← Complex.coe_smul, smul_smul, ← mul_pow, ea, hz] using res

private lemma bound {u : Cn n → ℝ} (hu : IsPlurisubharmonicOn D (fun x => (u x : EReal)))
    {f : ℂ → Cn n} (hf : Differentiable ℂ f) {r M : ℝ} (hr : 0 < r)
    (hm : MapsTo f (closedBall 0 r) D) (hb : ∀ z ∈ sphere (0 : ℂ) r, u (f z) ≤ M) :
    u (f 0) ≤ M := by
  let F := fun x : Cn 1 => f (x 0)
  let U := F ⁻¹' D
  have hd : Differentiable ℂ F := hf.comp (differentiable_apply 0)
  have ho : IsOpen U := hu.1.preimage hd.continuous
  have hF : HolomorphicMapOn F U := ⟨ho, fun j =>
    (holomorphicIff ho).mpr ((differentiable_pi.mp hd j).differentiableOn)⟩
  have hp := holomorphicPullback hF (show MapsTo F U D from fun _ h => h) hu
  have hsub : closedBall (0 : ℂ) r ⊆ (fun z : ℂ => (0 : Cn 1) + z • (1 : Cn 1)) ⁻¹' U := by
    intro z hz
    simpa [U,F] using hm hz
  have h := testLine hp 0 1 one_ne_zero 0 hr hsub (fun _ => M) continuousOn_const
    (fun z hz => by simpa [F] using EReal.coe_le_coe_iff.mpr (hb z hz))
  simpa [F, Real.circleAverage_const] using h

-- Translate along any fixed inward vector. The boundary circles, including the
-- untranslated one, form a compact family inside D.
private lemma impossible (ho : IsOpen D) (hu : IsPseudoconvex D) (hp : p ∈ frontier D)
    (hd : ContDiffAt ℝ 3 ρ p) (hn : fderiv ℝ ρ p ≠ 0) (hz : ρ p = 0)
    (he : ∀ᶠ x in 𝓝 p, (x ∈ D ↔ ρ x < 0) ∧ (x ∈ frontier D ↔ ρ x = 0))
    {f : ℂ → Cn n} (hf : Differentiable ℂ f) (hf0 : f 0 = p)
    (hl : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ρ (f z) < 0) : False := by
  obtain ⟨d,hdn⟩ : ∃ d, fderiv ℝ ρ p d < 0 := by
    by_contra! h
    apply hn
    ext x
    exact le_antisymm (by simpa using h (-x)) (h x)
  let F := fun q : ℝ × ℂ => f q.2 + q.1 • d
  have hc : Continuous F := (hf.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have ht : Tendsto F (𝓝 (0,0)) (𝓝 p) := by simpa [F,hf0] using hc.tendsto (0,0)
  have hu' : ∀ᶠ q in 𝓝 ((0,0) : ℝ × ℂ), (F q ∈ D ↔ ρ (F q) < 0) ∧
      DifferentiableAt ℝ ρ (F q) ∧ fderiv ℝ ρ (F q) d < 0 ∧
      (q.2 ≠ 0 → ρ (f q.2) < 0) := by
    have hL := (hd.fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (y := d))
    filter_upwards [ht.eventually he, ht.eventually (hd.eventually (by simp)),
      ht.eventually (hL.eventually (gt_mem_nhds hdn)), continuousAt_snd.eventually hl]
      with q h₁ h₂ h₃ h₄
    exact ⟨h₁.1,h₂.differentiableAt (by decide),h₃,h₄⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu'
  rw [← closedBall_prod_same] at hs
  have hq {s : ℝ} (h : s ∈ Icc 0 r) {z : ℂ} (hz' : z ∈ closedBall 0 r) :=
    hs (show (s,z) ∈ closedBall (0 : ℝ) r ×ˢ closedBall (0 : ℂ) r from
      ⟨by simpa [Real.dist_eq,abs_of_nonneg h.1] using h.2, hz'⟩)
  have hinside {t : ℝ} (ht' : t ∈ Ioc 0 r) {z : ℂ} (hj : z ∈ closedBall 0 r) :
      F (t,z) ∈ D := by
    apply (hq ⟨ht'.1.le,ht'.2⟩ hj).1.mpr
    have l : ρ (F (t,z)) < ρ (F (0,z)) := by
      apply descent (f := fun s => ρ (F (s,z))) (g := fun s => fderiv ℝ ρ (F (s,z)) d) ht'.1
      · intro s h
        apply (hq ⟨h.1,h.2.trans ht'.2⟩ hj).2.1.hasFDerivAt.comp_hasDerivAt s
        simpa [F] using ((hasDerivAt_id' s).smul_const d).const_add (f z)
      exact fun s h => (hq ⟨h.1.le,h.2.le.trans ht'.2⟩ hj).2.2.1
    apply l.trans_le
    by_cases h : z = 0
    · simp [F,h,hf0,hz]
    simpa [F] using ((hq (left_mem_Icc.mpr hr.le) hj).2.2.2 h).le
  let S := Icc (0 : ℝ) r ×ˢ sphere (0 : ℂ) r
  have hm : MapsTo F S D := by
    rintro ⟨s,z⟩ ⟨hs',hj⟩
    have hb := sphere_subset_closedBall hj
    rcases hs'.1.eq_or_lt with e|e
    · change 0 = s at e
      change z ∈ sphere (0 : ℂ) r at hj
      subst s
      apply (hq (left_mem_Icc.mpr hr.le) hb).1.mpr
      have h : z ≠ 0 := by
        rintro rfl
        exact hr.ne (by simpa using hj)
      simpa [F] using (hq (left_mem_Icc.mpr hr.le) hb).2.2.2 h
    exact hinside ⟨e,hs'.2⟩ hb
  obtain ⟨u,hc',hp',hex⟩ := hu
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) r)).exists_bound_of_continuousOn
    (hc'.comp hc.continuousOn hm)
  obtain ⟨K,hK,hKD,hsub⟩ := hex (M+1)
  apply (show p ∉ D from fun h => hp.2 (ho.interior_eq.symm ▸ h))
  apply hKD
  have lim : Tendsto (fun t => F (t,0)) (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    ht.comp ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  apply hK.isClosed.mem_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT hr] with t ht'
  apply hsub
  refine ⟨hinside ht' (mem_closedBall_self hr.le), lt_of_le_of_lt ?_ (lt_add_one M)⟩
  exact bound hp' (f := fun z => F (t,z)) (hf.add_const (t • d)) hr (fun _ h => hinside ht' h)
    (fun z hj => (le_abs_self _).trans (hM (t,z) ⟨⟨ht'.1.le,ht'.2⟩,hj⟩))

end Boundary

open private traceH leviTrace from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
open Boundary

theorem boundaryLevi : Specs.boundaryLevi := by
  intro n D ρ hD hb hρ
  constructor
  · intro hu p hp v hv
    obtain ⟨hd,hn,hz,he⟩ := hρ p hp
    by_contra! h
    rw [leviTrace (hd.of_le (by decide))] at h
    have ht : traceH ρ p v < 0 := by
      simp [div_eq_mul_inv] at h
      linarith
    obtain ⟨w,hw⟩ := correction (v := v) (hd.differentiableAt (by decide)) hn
      (fderiv ℝ (fderiv ℝ ρ) p) ht
    exact impossible hD.1 hu hp hd hn hz he (f := fun z : ℂ => p + z • v + z ^ 2 • w)
      (by fun_prop) (by simp) (disc hd hz hv w hw)
  · intro h
    obtain ⟨r,s,C,A,b,N,P,δ,_,_,_,_,_,_,_,hglue⟩ := sufficient D ρ hD hb hρ h
    exact ⟨_,hglue⟩

end FourVolumes.AN05
