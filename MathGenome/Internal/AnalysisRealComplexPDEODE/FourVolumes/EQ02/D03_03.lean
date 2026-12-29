import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LinearACGlobal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_02
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_08
open Set MeasureTheory Filter Real
open scoped Matrix Topology
noncomputable section
namespace FourVolumes.EQ02.D03_03
open D02_08 D13Unified.Ch07.LinearSystemExistence
open private op from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LinearACGlobal
theorem boundedExample_conditional : Spec.boundedExample := by
  refine ⟨fun s _ => ⟨by simp, fun t _ => ⟨?_, ?_⟩⟩, fun t => ⟨le_of_eq norm_one, ?_⟩, ?_⟩
  · simpa using (((hasDerivAt_id' t).sub_const s).neg.exp)
  · simp [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  · simpa using (hasDerivAt_const t (1 : ℝ))
  · intro h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : (Fin n → 𝕂) ≃L[ℝ] E} {A : ℝ → Matrix (Fin n) (Fin n) 𝕂}
  {M a s t : ℝ} {b x : ℝ → Fin n → 𝕂}

private theorem half : SolutionInterval (Ici (0 : ℝ)) :=
  ⟨ordConnected_Ici, 0, mem_Ici.mpr le_rfl, 1, (zero_le_one : (0 : ℝ) ≤ 1), zero_ne_one⟩

private theorem posM (h : Decay e A M a) : 0 ≤ M := by
  have H := h 0 le_rfl 0 le_rfl
  simp only [sub_self, mul_zero, exp_zero, mul_one] at H
  exact (norm_nonneg _).trans H

private theorem act (e : (Fin n → 𝕂) ≃L[ℝ] E)
    (B : Matrix (Fin n) (Fin n) 𝕂) (v : Fin n → 𝕂) :
    ‖e (B *ᵥ v)‖ ≤ operatorNormIn e B * ‖e v‖ := by
  have H := (matrixOperatorIn e B).le_opNorm (e v)
  change ‖e (B *ᵥ e.symm (e v))‖ ≤ _ at H
  rwa [e.symm_apply_apply] at H

private theorem estimate (hn : D02_08.Spec.normalized) (ht : D02_08.Spec.transport)
    (hv : D02_08.Spec.variation)
    (hA : LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) (Ici 0))
    (h : Decay e A M a) (hb : LocallyIntegrableOn b (Ici 0))
    (hx : ACSolution univ (fun t v => A t *ᵥ v + b t) (Ici 0) x)
    (hs : 0 ≤ s) (hst : s ≤ t) {g : ℝ → ℝ} (ig : IntervalIntegrable g volume s t)
    (hg : ∀ u ∈ Icc s t, M * exp (-a * (t-u)) * ‖e (b u)‖ ≤ g u) :
    ‖e (x t)‖ ≤ M * exp (-a * (t-s)) * ‖e (x s)‖ + ∫ u in s..t, g u := by
  let := e.toLinearEquiv.finiteDimensional
  let X := fun r => U (Ici 0) A r s
  obtain ⟨hm, hi, _⟩ := hn half hA s hs
  obtain ⟨ii, eq⟩ := hv half hA b hb s hs (x s) x ⟨hx,hs,rfl⟩ X hm hi t (hs.trans hst)
  let L := e.toContinuousLinearMap.comp ((X t).mulVecLin.toContinuousLinearMap.restrictScalars ℝ)
  rw [eq, Matrix.mulVec_add, map_add]
  refine (norm_add_le _ _).trans (add_le_add ((act e _ _).trans
    (mul_le_mul_of_nonneg_right (h s hs t hst) (norm_nonneg _))) ?_)
  refine (congrArg norm (L.intervalIntegral_comp_comm ii).symm).le.trans ?_
  apply intervalIntegral.norm_integral_le_of_norm_le hst _ ig
  refine Eventually.of_forall fun u hu => ?_
  have hsu := hs.trans hu.1.le
  change ‖e (X t *ᵥ ((X u)⁻¹ *ᵥ b u))‖ ≤ _
  unfold X
  rw [Matrix.mulVec_mulVec, (ht half hA s hs).2 u hsu |>.2.1,
    ((ht half hA u hsu).2 t (hs.trans hst)).2.2 s hs]
  exact (act e _ _).trans ((mul_le_mul_of_nonneg_right (h u hsu t hu.2)
    (norm_nonneg _)).trans (hg u ⟨hu.1.le, hu.2⟩))

private theorem kernel {d : ℝ} (hd : 0 ≤ d) :
    (∫ u in s..t, exp (-a * (t-u)) * (a*d)) ≤ d := by
  have h : ∀ u ∈ uIcc s t, HasDerivAt (fun r => exp (-a * (t-r)) * d)
      (exp (-a * (t-u)) * (a*d)) u := by
    intro u _
    convert ((((hasDerivAt_id' u).const_sub t).const_mul (-a)).exp.mul_const d) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, exp_zero, one_mul]
  exact sub_le_self _ (mul_nonneg (exp_pos _).le hd)

theorem forcing_conditional (hn : D02_08.Spec.normalized) (ht : D02_08.Spec.transport)
    (hv : D02_08.Spec.variation) : Spec.forcing := by
  intro 𝕂 _ n E _ _ e A M a hA ha h b x hb hx
  have hm := posM h
  suffices H : Tendsto (fun t => e (x t)) atTop (𝓝 0) by
    simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp H
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd := half_pos hε
  have start (s : ℝ) : ∀ᶠ t in atTop, M * exp (-a * (t-s)) * ‖e (x s)‖ < ε/2 := by
    have h1 : Tendsto (fun t : ℝ => t-s) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
    have h2 := tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (neg_neg_of_pos ha))
    have h3 := (h2.const_mul M).mul_const ‖e (x s)‖
    simp only [mul_zero, zero_mul] at h3
    exact h3.eventually (gt_mem_nhds hd)
  rw [show ε = ε/2 + ε/2 from (add_halves ε).symm]
  simp only [dist_zero_right]
  rcases hb with ib | ⟨lb,tb⟩
  · let g := fun u => M * ‖e (b u)‖
    have ig : IntegrableOn g (Ici 0) :=
      (e.toContinuousLinearMap.integrableOn_comp ib).norm.const_mul M
    have tail : Tendsto (fun s : ℝ => ∫ u in Ioi s, g u) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    obtain ⟨s,hs,small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (tail.eventually (gt_mem_nhds hd))).exists
    filter_upwards [start s, eventually_ge_atTop s] with t h1 hst
    have sub : Ioi s ⊆ Ici (0 : ℝ) := fun _ hu => hs.trans (le_of_lt hu)
    have ii := ig.mono_set sub
    have i : IntervalIntegrable g volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (ii.mono_set Ioc_subset_Ioi_self)
    refine lt_of_le_of_lt (estimate hn ht hv hA h ib.locallyIntegrableOn hx hs hst i ?_)
      (add_lt_add h1 ?_)
    · intro u hu
      have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (sub_nonneg.mpr hu.2))
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm he) (norm_nonneg _)
    · rw [intervalIntegral.integral_of_le hst]
      exact lt_of_le_of_lt (setIntegral_mono_set ii
        (Eventually.of_forall fun _ => mul_nonneg hm (norm_nonneg _))
        (Eventually.of_forall Ioc_subset_Ioi_self)) small
  · have lim : Tendsto (fun u => M * ‖e (b u)‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((e.continuous.tendsto 0).comp tb).norm.const_mul M
    obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
      (lim.eventually (gt_mem_nhds (mul_pos ha hd))))
    filter_upwards [start s, eventually_ge_atTop s] with t h1 hst
    have ig : IntervalIntegrable (fun u => exp (-a * (t-u)) * (a*(ε/2))) volume s t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine lt_of_le_of_lt (estimate hn ht hv hA h lb hx (hs s le_rfl).1 hst ig ?_)
      (add_lt_add_of_lt_of_le h1 (kernel hd.le))
    intro u hu
    rw [mul_comm M, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hs u hu.1).2) (exp_pos _).le

variable {R : ℝ → Matrix (Fin n) (Fin n) 𝕂}

private theorem productLocal
    (iR : IntegrableOn (fun t => Matrix.of.symm (R t)) (Ici 0))
    (cx : ContinuousOn x (Ici 0)) :
    LocallyIntegrableOn (fun u => R u *ᵥ x u) (Ici 0) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro K sub hk
  let V := Fin n → 𝕂
  let F := fun t => op (ContinuousLinearEquiv.refl ℝ V) (Matrix.of.symm (R t))
  have iF : IntegrableOn F K := (op (ContinuousLinearEquiv.refl ℝ V)).integrableOn_comp
    (iR.mono_set sub)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (cx.mono sub)
  change Integrable (fun u => F u (x u)) (volume.restrict K)
  apply (iF.norm.mul_const C).mono'
  · have hc : Continuous (fun z : (V →L[ℝ] V) × V => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (iF.aestronglyMeasurable.prodMk
      ((cx.mono sub).aestronglyMeasurable hk.measurableSet))
  · filter_upwards [ae_restrict_mem hk.measurableSet] with u hu
    exact ((F u).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC u hu) (norm_nonneg _))

private theorem weighted {r u : ℝ} (hm : 0 ≤ M)
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (B : Matrix (Fin n) (Fin n) 𝕂) (v : Fin n → 𝕂) :
    M * exp (-a * (r-u)) * ‖e (B *ᵥ v)‖ ≤
    exp (-a * (r-s)) * (M * operatorNormIn e B * (exp (a * (u-s)) * ‖e v‖)) := by
  refine (mul_le_mul_of_nonneg_left (act e B v) (mul_nonneg hm (exp_pos _).le)).trans ?_
  rw [show -a * (r-u) = -a * (r-s) + a * (u-s) by ring, exp_add]
  exact le_of_eq (by ring)

private theorem perturbBound (hn : D02_08.Spec.normalized) (ht : D02_08.Spec.transport)
    (hv : D02_08.Spec.variation)
    (hA : LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) (Ici 0))
    (h : Decay e A M a)
    (iR : IntegrableOn (fun t => Matrix.of.symm (R t)) (Ici 0))
    (hx : ACSolution univ (fun t v => (A + R) t *ᵥ v) (Ici 0) x)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖e (x t)‖ ≤ M * exp (M * ∫ u in Ici (0 : ℝ), operatorNormIn e (R u)) *
      exp (-a * (t-s)) * ‖e (x s)‖ := by
  let := e.toLinearEquiv.finiteDimensional
  have hm := posM h
  have cx := ACPrimitive.continuous_of_local_ac hx.1.1 hx.2.2.1
  have ib := productLocal iR cx
  have hy : ACSolution univ (fun u v => A u *ᵥ v + R u *ᵥ x u) (Ici 0) x := by
    refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
    simpa only [Pi.add_apply, Matrix.add_mulVec] using hx.2.2.2
  let w := fun u => exp (a * (u-s)) * ‖e (x u)‖
  let p := fun u => M * operatorNormIn e (R u)
  have ip : IntegrableOn p (Ici 0) := ((op e).integrableOn_comp iR).norm.const_mul M
  have np : ∀ u, 0 ≤ p u := fun _ => mul_nonneg hm (norm_nonneg _)
  have sub : Icc s t ⊆ Ici (0 : ℝ) := fun _ hu => hs.trans hu.1
  have cw : ContinuousOn w (Icc s t) :=
    (show Continuous (fun u => exp (a * (u-s))) by fun_prop).continuousOn.mul
      (e.continuous.comp_continuousOn (cx.mono sub)).norm
  have bound : ∀ r ∈ Icc s t, w r ≤ M * ‖e (x s)‖ +
      ∫ u in s..r, p u * w u + (0 : ℝ) := by
    intro r hr
    simp only [add_zero]
    have ir := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (ip.mono_set ((Icc_subset_Icc_right hr.2).trans sub))
    have iw := ir.mul_continuousOn (g := w) (by
      rw [uIcc_of_le hr.1]
      exact cw.mono (Icc_subset_Icc_right hr.2))
    have H := estimate hn ht hv hA h ib hy hs hr.1
      (iw.const_mul (exp (-a * (r-s)))) (fun u _ => weighted hm e (R u) (x u))
    rw [intervalIntegral.integral_const_mul] at H
    unfold w at *
    refine (mul_le_mul_of_nonneg_left H (exp_pos (a*(r-s))).le).trans ?_
    rw [neg_mul, exp_neg]
    exact le_of_eq (by field_simp)
  have G := gronwallSourceForward (c := fun _ => 0) cw (ip.mono_set sub)
    (continuous_const.integrableOn_Icc) (Eventually.of_forall np) bound t ⟨hst,le_rfl⟩
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at G
  have J : (∫ u in s..t, p u) ≤ M * ∫ u in Ici (0 : ℝ), operatorNormIn e (R u) := by
    rw [intervalIntegral.integral_of_le hst, ← integral_const_mul]
    exact setIntegral_mono_set ip (Eventually.of_forall np)
      (Eventually.of_forall (Ioc_subset_Icc_self.trans sub))
  have H := G.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr J)
    (mul_nonneg hm (norm_nonneg _)))
  unfold w at H
  rw [neg_mul, exp_neg]
  apply (mul_le_mul_iff_right₀ (exp_pos (a*(t-s)))).mp
  exact H.trans (le_of_eq (by field_simp))

theorem perturbation_conditional (hn : D02_08.Spec.normalized) (ht : D02_08.Spec.transport)
    (hv : D02_08.Spec.variation) : Spec.perturbation := by
  intro 𝕂 _ n E _ _ e A M a hA _ h R iR s hs t hst
  have iB : LocallyIntegrableOn (fun t => Matrix.of.symm ((A+R) t)) (Ici 0) :=
    hA.add iR.locallyIntegrableOn
  have hm := posM h
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (mul_nonneg hm (exp_pos _).le) (exp_pos _).le)
  intro v
  have hf := (ht half iB s hs).1
  obtain ⟨x,hx,eq⟩ := hf.2.subset (mem_range_self (f := synthesis (Ici 0)
    (fun r => U (Ici 0) (A+R) r s)) (e.symm v))
  have es : x s = e.symm v := by
    rw [eq ⟨s,hs⟩]
    change U (Ici 0) (A+R) s s *ᵥ e.symm v = _
    rw [(hn half iB s hs).2.1, Matrix.one_mulVec]
  have et : x t = U (Ici 0) (A+R) t s *ᵥ e.symm v := eq ⟨t,hs.trans hst⟩
  have H := perturbBound hn ht hv hA h iR hx hs hst
  rw [es, et, e.apply_symm_apply] at H
  exact H

end FourVolumes.EQ02.D03_03

theorem _root_.«FourVolumes».«EQ02».«D03_03».«boundedExample» : _root_.«FourVolumes».«EQ02».«D03_03».«Spec».«boundedExample» :=
  @_root_.«FourVolumes».«EQ02».«D03_03».«boundedExample_conditional»
theorem _root_.«FourVolumes».«EQ02».«D03_03».«forcing» : _root_.«FourVolumes».«EQ02».«D03_03».«Spec».«forcing» :=
  @_root_.«FourVolumes».«EQ02».«D03_03».«forcing_conditional» (@_root_.«FourVolumes».«EQ02».«D02_08».«normalized») (@_root_.«FourVolumes».«EQ02».«D02_08».«transport») (@_root_.«FourVolumes».«EQ02».«D02_08».«variation»)
theorem _root_.«FourVolumes».«EQ02».«D03_03».«perturbation» : _root_.«FourVolumes».«EQ02».«D03_03».«Spec».«perturbation» :=
  @_root_.«FourVolumes».«EQ02».«D03_03».«perturbation_conditional» (@_root_.«FourVolumes».«EQ02».«D02_08».«normalized») (@_root_.«FourVolumes».«EQ02».«D02_08».«transport») (@_root_.«FourVolumes».«EQ02».«D02_08».«variation»)
