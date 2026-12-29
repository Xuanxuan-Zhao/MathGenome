import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.CommutatorBound
import MathGenome.Internal.FourierSobolev.P102.U2.Young

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace FourVolumes.EQ01.CommutatorBound
open Spatial.Spec (Space)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma dir_reg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space n → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : Space n) :
    Continuous (dir v f) ∧ HasCompactSupport (dir v f) :=
  ⟨(hf.continuous_fderiv one_ne_zero).clm_apply continuous_const,
   (hs.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] F => L v) rfl⟩

private lemma moment_int {ρ : Space n → ℝ} (h : kernel ρ) (v : Space n) :
    Integrable (moment v ρ) volume := by
  obtain ⟨hc, hs⟩ := dir_reg (h.1.of_le (by simp)) h.2.1 v
  exact (continuous_norm.mul hc.abs).integrable_of_hasCompactSupport
    (hs.abs.mul_left (f := fun z => ‖z‖))

private lemma dilate_support {ρ : Space n → ℝ} (h : HasCompactSupport ρ)
    {ε : ℝ} (he : 0 < ε) : HasCompactSupport (dilate ε ρ) :=
  (h.comp_smul (inv_ne_zero he.ne')).mul_left (f := fun _ => (ε ^ n)⁻¹)

private lemma dilate_integral (ρ : Space n → ℝ) {ε : ℝ} (he : 0 < ε) :
    (∫ x, dilate ε ρ x) = ∫ x, ρ x := by
  unfold dilate
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ρ he.le,
      smul_eq_mul, show Module.finrank ℝ (Space n) = n by simp [Space, P201.Space, P201Specs.Space],
      inv_mul_cancel_left₀ (pow_ne_zero _ he.ne')]

lemma kernel.scale {ρ : Space n → ℝ} (h : kernel ρ) {ε : ℝ} (he : 0 < ε) :
    kernel (dilate ε ρ) := by
  refine ⟨contDiff_const.mul (h.1.comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Space n)).contDiff),
    dilate_support h.2.1 he, fun x => mul_nonneg (by positivity) (h.2.2.1 _), ?_⟩
  rw [dilate_integral ρ he, h.2.2.2]

private lemma l1 {f : Space n → ℝ} (hi : Integrable f volume) (hn : ∀ x, 0 ≤ f x) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x, f x) := by
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]

lemma moment_scale {ρ : Space n → ℝ} (h : kernel ρ) (v : Space n)
    {ε : ℝ} (he : 0 < ε) :
    eLpNorm (moment v (dilate ε ρ)) 1 volume = eLpNorm (moment v ρ) 1 volume := by
  have hm : moment v (dilate ε ρ) = dilate ε (moment v ρ) := by
    funext z
    have hd := (((h.1.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul ε⁻¹)).const_mul (ε ^ n)⁻¹).fderiv
    unfold moment dir dilate
    rw [show fderiv ℝ (fun x => (ε ^ n)⁻¹ * ρ (ε⁻¹ • x)) z = _ from hd]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.mpr he), abs_of_pos (inv_pos.mpr (pow_pos he n))]
    ring
  rw [l1 (moment_int (h.scale he) v) (fun x => mul_nonneg (norm_nonneg _) (abs_nonneg _)),
    l1 (moment_int h v) (fun x => mul_nonneg (norm_nonneg _) (abs_nonneg _)), hm,
    dilate_integral _ he]

private lemma sup_le {F : Type} [NormedAddCommGroup F] {f : Space n → F}
    (hc : Continuous f) (hs : HasCompactSupport f) (x : Space n) :
    ‖f x‖ ≤ supNorm f := by
  apply le_ciSup _ x
  rw [← Function.comp_def, Set.range_comp]
  exact ((hs.isCompact_range hc).image continuous_norm).bddAbove

variable {u : Space n → E} {A : Space n → E →L[ℝ] E} {k : Space n → ℝ}

private lemma act_est (hc : Continuous A) (hs : HasCompactSupport A)
    (hu : MemLp u 2 volume) : estimate u (act A u) (ENNReal.ofReal (supNorm A)) := by
  have hm : AEStronglyMeasurable (act A u) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hb : ∀ᵐ x ∂volume, ‖act A u x‖ ≤ supNorm A * ‖u x‖ :=
    Filter.Eventually.of_forall fun x => ((A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (sup_le hc hs x) (norm_nonneg _))
  exact ⟨hu.of_le_mul hm hb, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hb _⟩

/-- Apply scalar Young to the norm of the input and transfer the bound by domination. -/
private lemma dominated {w : Space n → E} {B : ℝ} (hB : 0 ≤ B)
    (hu : MemLp u 2 volume) (hk : Integrable k volume) (hw : Continuous w)
    (hb : ∀ x, Integrable (fun y => k (x-y) * ‖u y‖) volume → ‖w x‖ ≤ B * (∫ y, k (x-y) * ‖u y‖)) :
    estimate u w (ENNReal.ofReal B * eLpNorm k 1 volume) := by
  obtain ⟨hi, hm, hn, _⟩ := P102.U2.Young.young volume le_rfl (by norm_num)
    (r := 2) (by norm_num) (by simp) (memLp_one_iff_integrable.mpr hk) hu.norm
  have ha : ∀ᵐ x ∂volume, ‖w x‖ ≤ B * ‖∫ y, k (x-y) * ‖u y‖‖ :=
    hi.mono fun x hx => (hb x hx).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hB)
  refine ⟨hm.of_le_mul hw.aestronglyMeasurable ha,
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw.aestronglyMeasurable ha _).trans ?_⟩
  rw [mul_assoc, ← eLpNorm_norm u hu.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left hn zero_le

private abbrev mult (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip

omit [FiniteDimensional ℝ E] in
private lemma smooth_cont (hc : Continuous k) (hs : HasCompactSupport k)
    (hu : MemLp u 2 volume) : Continuous (smooth k u) :=
  hs.continuous_convolution_right (mult E) (hu.locallyIntegrable (by norm_num)) hc

omit [FiniteDimensional ℝ E] in
private lemma smooth_int (hc : Continuous k) (hs : HasCompactSupport k)
    (hu : MemLp u 2 volume) (x : Space n) :
    Integrable (fun y => k (x-y) • u y) volume :=
  hs.convolutionExists_right (mult E) (hu.locallyIntegrable (by norm_num)) hc x

omit [FiniteDimensional ℝ E] in
lemma dir_smooth (hc : ContDiff ℝ 1 k) (hs : HasCompactSupport k)
    (hu : MemLp u 2 volume) (v : Space n) :
    dir v (smooth k u) = smooth (dir v k) u := by
  funext x
  have hl := hu.locallyIntegrable (by norm_num)
  change fderiv ℝ (convolution u k (mult E) volume) x v = _
  rw [(hs.hasFDerivAt_convolution_right (mult E) hl hc x).fderiv]
  exact ContinuousLinearMap.integral_apply ((hs.fderiv ℝ).convolutionExists_right
    ((mult E).precompR (Space n)) hl (hc.continuous_fderiv one_ne_zero) x) v

lemma smooth_contract (h : kernel k) (hu : MemLp u 2 volume) :
    MemLp (smooth k u) 2 volume ∧ eLpNorm (smooth k u) 2 volume ≤ eLpNorm u 2 volume := by
  have hk := h.1.continuous.integrable_of_hasCompactSupport (μ := volume) h.2.1
  have he := dominated (B := 1) zero_le_one hu hk (smooth_cont h.1.continuous h.2.1 hu)
    (by
      intro x hi
      rw [one_mul]
      exact norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.2.2.1 _) ]))
  simpa [estimate, l1 hk h.2.2.1, h.2.2.2] using he

private lemma smooth_act (h : kernel k) (hc : Continuous A) (hs : HasCompactSupport A)
    (hu : MemLp u 2 volume) :
    estimate u (smooth k (act A u)) (ENNReal.ofReal (supNorm A)) := by
  obtain ⟨hm, hn⟩ := act_est hc hs hu
  obtain ⟨hm', hn'⟩ := smooth_contract h hm
  exact ⟨hm', hn'.trans hn⟩

omit [FiniteDimensional ℝ E] in
private lemma sub_est {w z : Space n → E} {a b : ℝ≥0∞}
    (hw : estimate u w a) (hz : estimate u z b) : estimate u (w-z) (a+b) := by
  refine ⟨hw.1.sub hz.1, (eLpNorm_sub_le (by norm_num)).trans ?_⟩
  rw [add_mul]
  exact add_le_add hw.2 hz.2

theorem lowerBound : Spec.lowerBound := by
  intro n E _ _ _ ρ h C hc hs ε he u hu
  obtain ⟨hm, hn⟩ := smooth_contract (h.scale he) hu
  obtain ⟨ha, hb⟩ := act_est hc hs hm
  rw [two_mul]
  exact sub_est (smooth_act (h.scale he) hc hs hu)
    ⟨ha, hb.trans (mul_le_mul_of_nonneg_left hn zero_le)⟩

lemma lower_formula (hc : Continuous A) (hs : HasCompactSupport A)
    (hk : Continuous k) (ht : HasCompactSupport k) (hu : MemLp u 2 volume)
    (x : Space n) :
    lower k A u x = ∫ y, k (x-y) • ((A y - A x) (u y)) := by
  have hi := smooth_int hk ht hu x
  have hj := smooth_int hk ht (act_est hc hs hu).1 x
  unfold act at hj
  unfold lower act smooth
  rw [Pi.sub_apply, ← (A x).integral_comp_comm hi,
    ← integral_sub hj ((A x).integrable_comp hi)]
  simp only [ContinuousLinearMap.sub_apply, smul_sub, map_smul, act]

/-- The mean value estimate supplies the distance that compensates for differentiation. -/
private lemma principal_est (h : kernel k) (v : Space n)
    (hc : ContDiff ℝ 1 A) (hs : HasCompactSupport A) (hu : MemLp u 2 volume) :
    estimate u (lower (dir v k) A u)
      (ENNReal.ofReal (supNorm (fderiv ℝ A)) * eLpNorm (moment v k) 1 volume) := by
  obtain ⟨hd, ht⟩ := dir_reg (h.1.of_le (by simp)) h.2.1 v
  have hb := sup_le (hc.continuous_fderiv one_ne_zero) (hs.fderiv ℝ)
  have hB := (norm_nonneg _).trans (hb 0)
  refine dominated hB hu (moment_int h v)
    ((smooth_cont hd ht (act_est hc.continuous hs hu).1).sub
      (hc.continuous.clm_apply (smooth_cont hd ht hu))) ?_
  intro x hi
  rw [lower_formula hc.continuous hs hd ht hu, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  refine Filter.Eventually.of_forall fun y => ?_
  have hp : ‖A y - A x‖ ≤ supNorm (fderiv ℝ A) * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hc.differentiable one_ne_zero z) (fun z _ => hb z)
      (convex_univ) (Set.mem_univ x) (Set.mem_univ y)
  rw [norm_sub_rev y x] at hp
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (((A y - A x).le_opNorm (u y)).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (abs_nonneg _)).trans_eq ?_
  unfold moment
  ring

theorem firstBound : Spec.firstBound := by
  intro n E _ _ _ ρ h v A hc hs ε he u hu
  let k := dilate ε ρ
  have hk : kernel k := h.scale he
  have hd : ContDiff ℝ 1 k := hk.1.of_le (by simp)
  obtain ⟨hv, ht⟩ := dir_reg hd hk.2.1 v
  obtain ⟨ha, hb⟩ := dir_reg hc hs v
  have eq : first k v A u = lower (dir v k) A u - smooth k (act (dir v A) u) := by
    unfold first lower
    rw [dir_smooth hd hk.2.1 (act_est hc.continuous hs hu).1, dir_smooth hd hk.2.1 hu,
      sub_right_comm]
  have hm := moment_scale h v he
  refine ⟨fun x => ?_, hm, ?_, ?_⟩
  · rw [eq, Pi.sub_apply, lower_formula hc.continuous hs hv ht hu]
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (memLp_one_iff_integrable.mpr (moment_int h v)), ENNReal.ofReal_lt_top⟩
  · have hp := principal_est hk v hc hs hu
    rw [show eLpNorm (moment v k) 1 volume = _ from hm] at hp
    rw [eq]
    exact sub_est hp (smooth_act hk ha hb hu)

end FourVolumes.EQ01.CommutatorBound
