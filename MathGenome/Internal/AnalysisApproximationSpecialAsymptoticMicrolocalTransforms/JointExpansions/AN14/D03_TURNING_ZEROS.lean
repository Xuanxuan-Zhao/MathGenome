import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D03_TURNING_ZEROS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C06_TRANSITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.TurningDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.NoEarlierZero
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C06_AIRY_ZEROS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C06_CYLINDER_ZEROS
import Batteries.Tactic.OpenPrivate

open Complex Filter Set JointExpansions.AN15.Airy Specs.JointExpansions.AN15
open scoped Topology
noncomputable section
namespace JointExpansions.AN14
open private realFirst from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval
namespace TurningZeros

private def q (n : ℕ) := (n : ℝ) ^ (1/3 : ℝ)
private def E (n : ℕ) := (n : ℝ) ^ (-(2/3 : ℝ))
private def X (n : ℕ) (t : ℝ) := (n : ℝ) + t * q n
private def Z (n i : ℕ) := (jZero n i - n) / q n
private def B (n : ℕ) (t : ℝ) := (q n : ℂ) * besselJ n (n + (t : ℂ) * q n)
private def F (n : ℕ) (t : ℝ) := (B n t).re
private def A (t : ℝ) := besselScale * AiReal (-besselScale * t)
private def D (t : ℝ) := (-(besselScale : ℂ)^2 * deriv Ai (-(besselScale : ℂ) * t)).re

private lemma sp : 0 < besselScale := by unfold besselScale; positivity
private lemma qp {n : ℕ} (hn : 0 < n) : 0 < q n := by unfold q; positivity
private lemma small (C : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n in atTop, C * E n < δ := by
  have t : Tendsto E atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop
  exact (t.const_mul C).eventually (gt_mem_nhds (by simpa))

private lemma Ac : Continuous A := by
  have h := differentiable_Ai.continuous
  unfold A AiReal
  fun_prop

private lemma Dc : Continuous D := by
  have h := differentiable_Ai.deriv.continuous
  unfold D
  fun_prop

private lemma simple {t : ℝ} (h : A t = 0) : D t ≠ 0 := by
  let x := -besselScale * t
  have a : AiReal x = 0 := (mul_eq_zero.mp h).resolve_left sp.ne'
  have a0 : (AiReal x : ℂ) = Ai x := by simpa using (Ai_real_derivs 0 x).1
  have a1 : (↑(deriv AiReal x) : ℂ) = deriv Ai x := by simpa using (Ai_real_derivs 1 x).1
  have hn := (airyZeros.1.1 x (by rw [← a0, a, ofReal_zero])).2.2
  rw [← a1, ofReal_ne_zero] at hn
  unfold D
  rw [show -(besselScale : ℂ) * t = ↑x by unfold x; push_cast; rfl, ← a1,
      ← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ sp.ne')) hn

private lemma approx (l r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc l r, |F n t - A t| ≤ C * E n := by
  obtain ⟨C,hC,H⟩ := compactBesselTransition _ (isCompact_Icc (a:=l) (b:=r))
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n hn t ht
  have h := (abs_re_le_norm _).trans (hn.2 t ht)
  rw [sub_re, re_ofReal_mul, re_ofReal_mul, ofReal_mul] at h
  simpa only [F, B, q, A, AiReal, besselScale, E, ofReal_mul, re_ofReal_mul] using h

private lemma slopes (l r : ℝ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc l r,
      DifferentiableAt ℝ (F n) t ∧ |deriv (F n) t - D t| ≤ C * E n := by
  obtain ⟨C,_,N,H⟩ := turningDerivative (|l|+|r|) (by positivity)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  obtain ⟨hd,he⟩ := H n hn t (abs_le.mpr ⟨by linarith [ht.1, neg_le_abs l, abs_nonneg r],
    by linarith [ht.2, le_abs_self r, abs_nonneg l]⟩)
  have hd' : DifferentiableAt ℝ (B n) t := hd
  have hf : HasDerivAt (F n) (deriv (B n) t).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t hd'.hasDerivAt
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.deriv, D, ← sub_re]
  exact (abs_re_le_norm _).trans he

private lemma crossing {g : ℝ → ℝ} {l c r m e : ℝ} (hl : l < c) (hr : c < r)
    (hm : 0 < m) (he : |g c| ≤ e) (el : e < m*(c-l)) (er : e < m*(r-c))
    (hd : ∀ t ∈ Icc l r, DifferentiableAt ℝ g t ∧ m ≤ deriv g t) :
    ∃ x ∈ Ioo l r, g x = 0 ∧ m*|x-c| ≤ e ∧ ∀ y ∈ Icc l r, g y = 0 → y = x := by
  have hc : ContinuousOn g (Icc l r) := fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  have H := (convex_Icc l r).mul_sub_le_image_sub_of_le_deriv hc
    (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hd t (interior_subset ht)).2)
  have cc : c ∈ Icc l r := ⟨hl.le, hr.le⟩
  have gl : g l < 0 := by
    linarith [H l (left_mem_Icc.mpr (hl.trans hr).le) c cc hl.le, le_abs_self (g c)]
  have gr : 0 < g r := by
    linarith [H c cc r (right_mem_Icc.mpr (hl.trans hr).le) hr.le, neg_le_abs (g c)]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (hl.trans hr).le hc (show 0 ∈ Icc (g l) (g r) from ⟨gl.le,gr.le⟩)
  refine ⟨x, ⟨hx.1.lt_of_ne (by rintro rfl; linarith), hx.2.lt_of_ne (by rintro rfl; linarith)⟩, hz, ?_, ?_⟩
  · rcases le_total c x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [H c cc x hx h, neg_le_abs (g c)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [H x hx c cc h, le_abs_self (g c)]
  · intro y hy hyz
    rcases lt_trichotomy x y with h|h|h
    · linarith [H x hx y hy h.le, mul_pos hm (sub_pos.mpr h)]
    · exact h.symm
    · linarith [H y hy x hx h.le, mul_pos hm (sub_pos.mpr h)]

private lemma window {L c R : ℝ} (hl : L < c) (hr : c < R) (hz : A c = 0)
    (gap : ∀ t ∈ Ico L c, A t ≠ 0) :
    ∃ r C : ℝ, c < r ∧ r < R ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ x ∈ Ioo L r, F n x = 0 ∧ |x-c| ≤ C * E n ∧
        ∀ y ∈ Icc L r, F n y = 0 → y = x := by
  let d := D c
  have dn : d ≠ 0 := simple hz
  let m := d*d/4
  have hm : 0 < m := by unfold m; nlinarith [sq_pos_of_ne_zero dn]
  have hU : {t | t ∈ Ioo L R ∧ 2*m < d * D t} ∈ 𝓝 c := by
    apply inter_mem (Ioo_mem_nhds hl hr)
    exact ((Dc.const_mul d).continuousAt).eventually (lt_mem_nhds
      (show 2*m < d*d by unfold m; nlinarith [sq_pos_of_ne_zero dn]))
  obtain ⟨l,r,hc,hu,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  obtain ⟨lc,cr⟩ := Icc_mem_nhds_iff.mp hu
  have lr := lc.trans cr
  have Ll := (hs (left_mem_Icc.mpr lr.le)).1.1
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Ll.le)
    Ac.abs.continuousOn
  have pa := abs_pos.mpr (gap a ⟨ha.1, ha.2.trans_lt lc⟩)
  obtain ⟨C,hC,hf⟩ := approx L r
  obtain ⟨K,hk⟩ := slopes l r
  let M := |d| * C + 1
  have mp : 0 < M := by unfold M; positivity
  refine ⟨r,M/m,cr,(hs (right_mem_Icc.mpr lr.le)).1.2,div_pos mp hm,?_⟩
  filter_upwards [hf,hk,small C pa,small (|d| *K) hm,
    small M (mul_pos hm (sub_pos.mpr lc)),small M (mul_pos hm (sub_pos.mpr cr))]
    with n hn hd hgap hder el er
  let g := fun t => d * F n t
  have he : |g c| ≤ M*E n := by
    have h := hn c ⟨hl.le,cr.le⟩
    rw [hz, sub_zero] at h
    have ep : 0 ≤ E n := by unfold E; positivity
    unfold g M
    rw [abs_mul, add_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg d)).trans (le_add_of_nonneg_right (by positivity))
  have hg : ∀ t ∈ Icc l r, DifferentiableAt ℝ g t ∧ m ≤ deriv g t := by
    intro t ht
    obtain ⟨htd,htb⟩ := hd t ht
    have h := htd.hasDerivAt.const_mul d
    refine ⟨h.differentiableAt, ?_⟩
    unfold g
    rw [h.deriv]
    have hb := mul_le_mul_of_nonneg_left htb (abs_nonneg d)
    rw [← abs_mul, ← mul_assoc] at hb
    linarith [(abs_le.mp hb).1,(hs ht).2]
  obtain ⟨x,hx,hz',hb,hy⟩ := crossing lc cr hm he el er hg
  refine ⟨x,⟨Ll.trans hx.1,hx.2⟩,(mul_eq_zero.mp hz').resolve_left dn,?_,?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
    exact hb
  · intro y hY hfy
    rcases le_total l y with h|h
    · exact hy y ⟨h,hY.2⟩ (by simp [g,hfy])
    · have h1 := hn y hY
      rw [hfy, zero_sub, abs_neg] at h1
      exact False.elim ((h1.trans_lt hgap).not_ge (hmin (show y ∈ Icc L l from ⟨hY.1,h⟩)))

private lemma enumeration :
    ∀ᶠ n in atTop, StrictMonoOn (Z n) (Ici 1) ∧
      (∀ i, 1 ≤ i → -1 < Z n i ∧ F n (Z n i) = 0) ∧
      ∀ t, -1 ≤ t → F n t = 0 → ∃ i ≥ 1, Z n i = t := by
  filter_upwards [turningOverlap, eventually_gt_atTop 0] with n ho hn
  have p := qp hn
  have en := cylinder_zeros.2.2.1 n (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have eq (t : ℝ) : F n t = q n * (besselJ (↑(n : ℝ)) (X n t)).re := by
    simp only [F,B,X,re_ofReal_mul,ofReal_add,ofReal_mul,ofReal_natCast]
  refine ⟨fun i hi j hj hij => div_lt_div_of_pos_right
    (sub_lt_sub_right (en.1 hi hj hij) _) p, ?_, ?_⟩
  · intro i hi
    obtain ⟨hp,hj⟩ := (en.2 _).mpr ⟨i,hi,rfl⟩
    have lt : (n : ℝ) - q n < jZero n i := ho.2.trans
      (lt_of_not_ge fun h => noEarlierZero n hn _ hp h (by simpa using hj))
    refine ⟨(lt_div_iff₀ p).mpr (by linarith), ?_⟩
    rw [eq, show X n (Z n i) = jZero n i by
      unfold X Z; rw [div_mul_cancel₀ _ p.ne']; ring, hj, zero_re,mul_zero]
  · intro t ht hf
    have hp : 0 < X n t := by
      unfold X
      have h : 0 < (n : ℝ) - q n := ho.1
      linarith [mul_le_mul_of_nonneg_right ht p.le]
    rw [eq] at hf
    have hj := (mul_eq_zero.mp hf).resolve_left p.ne'
    rw [← ofReal_eq_zero, conj_eq_iff_re.mp (realFirst n _ hp).1] at hj
    obtain ⟨i,hi,he⟩ := (en.2 _).mp ⟨hp,hj⟩
    refine ⟨i,hi,?_⟩
    unfold Z
    rw [he, div_eq_iff p.ne']
    unfold X
    ring

private lemma indexed {b : ℕ → ℝ} (inc : StrictMonoOn b (Ici 1))
    (pos : ∀ i, 1 ≤ i → 0 < b i)
    (roots : ∀ t, A t = 0 ↔ ∃ i ≥ 1, b i = t) (k : ℕ) :
    ∃ r C : ℝ, b (k+1) < r ∧ r < b (k+2) ∧ 0 < C ∧ ∀ᶠ n in atTop,
      Z n (k+1) < r ∧ r < Z n (k+2) ∧ |Z n (k+1) - b (k+1)| ≤ C * E n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev : ∃ L : ℝ, -1 ≤ L ∧ L < b (k+1) ∧ (1 ≤ k → b k < L) ∧
        ∀ᶠ n in atTop, (1 ≤ k → Z n k < L) ∧ L < Z n (k+1) := by
      cases k with
      | zero =>
        refine ⟨-1,le_rfl,by linarith [pos 1 le_rfl],by omega,?_⟩
        filter_upwards [enumeration] with n he
        exact ⟨by omega,(he.2.1 1 le_rfl).1⟩
      | succ j =>
        obtain ⟨L,_,hl,hr,_,h⟩ := ih j (Nat.lt_succ_self j)
        refine ⟨L,by linarith [pos (j+1) (by omega)],hr,fun _ => hl,?_⟩
        filter_upwards [h] with n hn
        exact ⟨fun _ => hn.1,hn.2.1⟩
    obtain ⟨L,hL,hl,hb,hp⟩ := prev
    have gap : ∀ t ∈ Ico L (b (k+1)), A t ≠ 0 := by
      intro t ht hz
      obtain ⟨i,hi,rfl⟩ := (roots t).mp hz
      have hik : i < k+1 := by
        by_contra! h
        exact ht.2.not_ge (inc.monotoneOn (show 1 ≤ k+1 by omega) hi h)
      exact ht.1.not_gt ((inc.monotoneOn hi (show 1 ≤ k by omega) (by omega)).trans_lt
        (hb (by omega)))
    obtain ⟨r,C,hr,hr',hc,hw⟩ := window hl
      (inc (show 1 ≤ k+1 by omega) (show 1 ≤ k+2 by omega) (by omega))
      ((roots _).mpr ⟨k+1,by omega,rfl⟩) gap
    refine ⟨r,C,hr,hr',hc,?_⟩
    filter_upwards [hw,hp,enumeration] with n hn hprev en
    obtain ⟨x,hx,hz,hbound,hu⟩ := hn
    obtain ⟨i,hi,hix⟩ := en.2.2 x (hL.trans hx.1.le) hz
    have hik : k+1 ≤ i := by
      by_contra! h
      have hle := en.1.monotoneOn hi (show 1 ≤ k by omega) (show i ≤ k by omega)
      linarith [hx.1,hprev.1 (by omega)]
    have le := en.1.monotoneOn (show 1 ≤ k+1 by omega) hi hik
    have he := hu _ ⟨hprev.2.le,le.trans (hix.le.trans hx.2.le)⟩
      (en.2.1 (k+1) (by omega)).2
    rw [he]
    refine ⟨hx.2,?_,hbound⟩
    have lt := en.1 (show 1 ≤ k+1 by omega) (show 1 ≤ k+2 by omega) (by omega)
    rw [he] at lt
    exact lt_of_not_ge fun h => lt.ne' (hu _ ⟨hx.1.le.trans lt.le,h⟩
      (en.2.1 (k+2) (by omega)).2)

end TurningZeros
open TurningZeros

theorem turningZeros : Expected.turningZeros := by
  intro a ha k hk
  let b := fun i => a i / besselScale
  have inc : StrictMonoOn b (Ici 1) :=
    fun _ hi _ hj h => div_lt_div_of_pos_right (ha.1 hi hj h) sp
  have pos : ∀ i, 1 ≤ i → 0 < b i := fun i hi => div_pos (ha.2.2.1 i hi) sp
  have roots : ∀ t, A t = 0 ↔ ∃ i ≥ 1, b i = t := by
    intro t
    unfold A b
    rw [mul_eq_zero, or_iff_right sp.ne', neg_mul, ha.2.2.2]
    simp only [div_eq_iff sp.ne',mul_comm t besselScale]
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨_,C,_,_,hC,h⟩ := indexed inc pos roots j
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with n hn np
    have hp := qp np
    have hs : E n * q n = (n : ℝ) ^ (-(1/3 : ℝ)) := by
      unfold E q
      rw [← Real.rpow_add (by positivity : (0:ℝ) < n)]
      norm_num
    have he : jZero n (j+1) - ((n : ℝ) - (2 : ℝ) ^ (-(1/3 : ℝ)) * (-a (j+1)) *
        (n : ℝ) ^ (1/3 : ℝ)) = (Z n (j+1) - b (j+1)) * q n := by
      unfold Z b
      rw [sub_mul,div_mul_cancel₀ _ hp.ne',Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      unfold besselScale q
      ring
    rw [he, abs_mul, abs_of_pos hp, ← hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn.2.2 hp.le

end JointExpansions.AN14
