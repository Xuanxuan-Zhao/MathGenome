import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HessianMultiplier
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.LaplacianKernel
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
open MeasureTheory FourierTransform Filter ContinuousLinearMap
open scoped ContDiff Convolution
namespace A056.HessianMultiplier
open LaplacianKernel
variable {m : ℕ} {g : E m → ℂ}

lemma smooth_partial (i : Fin m) (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partialC i g) :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

lemma compact_partial (i : Fin m) (h : HasCompactSupport g) : HasCompactSupport (partialC i g) :=
  (h.fderiv ℝ).comp_left (g := fun L : E m →L[ℝ] ℂ => L (axis i)) rfl

lemma derivative_potential (i : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    partialC i (potential g) = potential (partialC i g) := by
  have hΓ := localKernel (show 1 ≤ m from Nat.succ_le_of_lt (Fin.pos i))
  funext x
  change fderiv ℝ (Γ m ⋆[lsmul ℝ ℝ, volume] g) x (axis i) = _
  rw [(c.hasFDerivAt_convolution_right (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    hΓ (h.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hΓ (c.fderiv ℝ) (h.continuous_fderiv (by simp)) x _

lemma w_eq (j k : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    w j k g = potential (partialC j (partialC k g)) := by
  rw [w, derivative_potential k h c, derivative_potential j (smooth_partial k h) (compact_partial k c)]

lemma smooth_w (j k : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    ContDiff ℝ ∞ (w j k g) := by
  apply smooth_partial j
  apply smooth_partial k
  exact c.contDiff_convolution_right (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (localKernel (Nat.succ_le_of_lt (Fin.pos j))) h

lemma reflected (L : ℂ →L[ℝ] ℝ) (x : E m) (h : ContDiff ℝ ∞ g) (i : Fin m) :
    D i (fun y => L (g (x-y))) = fun y => -L (partialC i g (x-y)) := by
  funext y
  have hd := (h.differentiable (by simp) (x-y)).hasFDerivAt
  unfold D
  erw [(L.hasFDerivAt.comp y (hd.comp y ((hasFDerivAt_id y).const_sub x))).fderiv]
  simp [partialC]

lemma potential_lap (hm : 1 ≤ m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) (x : E m) :
    (∑ i : Fin m, partialC i (partialC i (potential g)) x) = g x := by
  have aux (L : ℂ →L[ℝ] ℝ) :
      L (∑ i : Fin m, partialC i (partialC i (potential g)) x) = L (g x) := by
    have H := fundamental hm (fun y => L (g (x-y)))
      (L.contDiff.comp (h.comp (contDiff_const.sub contDiff_id)))
      ((c.comp_homeomorph (Homeomorph.subLeft x)).comp_left L.map_zero)
    have eq (i : Fin m) : D i (D i (fun y => L (g (x-y)))) =
        fun y => L (partialC i (partialC i g) (x-y)) := by
      rw [reflected L x h]
      funext y
      change D i (-(fun y => L (partialC i g (x-y)))) y = _
      simp only [D, fderiv_neg, neg_apply]
      exact (congrArg Neg.neg (congrFun (reflected L x (smooth_partial i h) i) y)).trans
        (neg_neg _)
    simp only [eq, sub_zero, Finset.mul_sum] at H
    rw [map_sum, ← H, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [derivative_potential i h c, derivative_potential i (smooth_partial i h)
        (compact_partial i c), potential, ← L.integral_comp_comm]
      · simp only [map_smul, smul_eq_mul]
      · exact (localKernel hm).integrable_smul_right_of_hasCompactSupport
          ((smooth_partial i (smooth_partial i h)).continuous.comp (continuous_const.sub continuous_id))
          ((compact_partial i (compact_partial i c)).comp_homeomorph (Homeomorph.subLeft x))
    · intro i _
      exact (localKernel hm).integrable_smul_right_of_hasCompactSupport
        (L.continuous.comp ((smooth_partial i (smooth_partial i h)).continuous.comp
          (continuous_const.sub continuous_id)))
        (((compact_partial i (compact_partial i c)).comp_homeomorph (Homeomorph.subLeft x)).comp_left
          L.map_zero)
  exact Complex.ext (aux Complex.reCLM) (aux Complex.imCLM)

lemma lap_w (j k : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) (x : E m) :
    (∑ i : Fin m, partialC i (partialC i (w j k g)) x) = partialC j (partialC k g) x := by
  rw [w_eq j k h c]
  exact potential_lap (Fin.pos j) (smooth_partial j (smooth_partial k h))
    (compact_partial j (compact_partial k c)) x

lemma symbol_le (j k : Fin m) (x : E m) : ‖symbol j k x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [symbol, hx]
  rw [symbol, Complex.norm_real, norm_div, norm_mul, norm_pow, norm_norm,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _), one_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le x j) (PiLp.norm_apply_le x k)
    (norm_nonneg _) (norm_nonneg _)

lemma symbol_mul_le (j k : Fin m) (x : E m) (z : ℂ) : ‖symbol j k x * z‖ ≤ ‖z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_le j k x)

private def mult (j k : Fin m) (f : L₂ m) : L₂ m :=
  (show MemLp (fun x => symbol j k x * f x) 2 volume from
    (Lp.memLp f).of_le
      ((show Measurable (symbol j k) by unfold symbol; fun_prop).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun x => symbol_mul_le j k x _)).toLp _

private lemma mult_ae (j k : Fin m) (f : L₂ m) :
    ∀ᵐ x ∂volume, mult j k f x = symbol j k x * f x :=
  MemLp.coeFn_toLp _

private def multCLM (j k : Fin m) : L₂ m →L[ℂ] L₂ m :=
  LinearMap.mkContinuous
    ({ toFun := mult j k
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [mult_ae j k (f+g), Lp.coeFn_add f g, mult_ae j k f,
           mult_ae j k g, Lp.coeFn_add (mult j k f) (mult j k g)] with x a b c d e
         simp only [a,b,e,Pi.add_apply,c,d,mul_add]
       map_smul' := by
         intro z f
         apply Lp.ext
         filter_upwards [mult_ae j k (z • f), Lp.coeFn_smul z f, mult_ae j k f,
           Lp.coeFn_smul z (mult j k f)] with x a b c d
         simp only [RingHom.id_apply,a,b,d,Pi.smul_apply,c,smul_eq_mul]
         ring } : L₂ m →ₗ[ℂ] L₂ m) 1 (by
      intro f
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mult_ae j k f] with x hx
      change ‖mult j k f x‖ ≤ _
      rw [hx]
      exact symbol_mul_le j k x _)

def T (j k : Fin m) : L₂ m →L[ℂ] L₂ m :=
  let F := Lp.fourierTransformₗᵢ (E m) ℂ
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((multCLM j k).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

lemma T_fourier (j k : Fin m) (f : L₂ m) :
    ∀ᵐ x ∂volume, 𝓕 (T j k f) x = symbol j k x * 𝓕 f x := by
  have eq : 𝓕 (T j k f) = mult j k (𝓕 f) :=
    (Lp.fourierTransformₗᵢ (E m) ℂ).apply_symm_apply _
  rw [eq]
  exact mult_ae j k _

lemma T_norm (j k : Fin m) : ‖T j k‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, ← Lp.norm_fourier_eq (T j k f), ← Lp.norm_fourier_eq f]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [T_fourier j k f] with x hx
  rw [hx]
  exact symbol_mul_le j k x _

lemma T_one (j k : Fin 1) (f : L₂ 1) : T j k f = f := by
  apply (Lp.fourierTransformₗᵢ (E 1) ℂ).injective
  change 𝓕 (T j k f) = 𝓕 f
  apply Lp.ext
  filter_upwards [T_fourier j k f, Measure.ae_ne (volume : Measure (E 1)) 0] with x hx hn
  have h : ‖x‖ ^ 2 = x j * x k := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Subsingleton.elim j 0, Subsingleton.elim k 0,
      Real.norm_eq_abs, sq_abs, ← sq]
  rw [hx, symbol, ← h, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  simp

lemma support_partial (i : Fin m) : tsupport (partialC i g) ⊆ tsupport g := by
  apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  intro x hx he
  exact hx (by simp [partialC, he])

private lemma parts (i : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g)
    (x : E m) (hx : x ∉ tsupport g) (a b : E m → ℝ) (ha : LocallyIntegrable a volume)
    (hb : ∀ y, y ≠ 0 → ContinuousAt b y)
    (hd : ∀ y, y ≠ 0 → HasLineDerivAt ℝ a (b y) y (axis i)) :
    (∫ y, a y • partialC i g (x-y)) = ∫ y, b y • g (x-y) := by
  have hs : HasCompactSupport (fun y => g (x-y)) := c.comp_homeomorph (Homeomorph.subLeft x)
  have hc : Continuous (fun y => g (x-y)) := h.continuous.comp (continuous_const.sub continuous_id)
  have hn (y) (hy : y ∈ tsupport (fun y => g (x-y))) : y ≠ 0 := by
    rintro rfl
    have ht : x - 0 ∈ tsupport g :=
      tsupport_comp_subset_preimage g (continuous_const.sub continuous_id) hy
    exact hx (by simpa using ht)
  have hi : Integrable (fun y => b y • g (x-y)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (show HasCompactSupport (b • fun y => g (x-y)) from hs.smul_left)
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ tsupport (fun y => g (x-y))
    · exact (hb y (hn y hy)).smul hc.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, smul_zero]
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := lsmul ℝ ℝ) (f := a) (f' := b) (g := fun y => g (x-y))
    (g' := fun y => -partialC i g (x-y)) hi
    (ha.integrable_smul_right_of_hasCompactSupport
      (((smooth_partial i h).continuous.comp (continuous_const.sub continuous_id)).neg)
      (((compact_partial i c).comp_homeomorph (Homeomorph.subLeft x)).neg))
    (ha.integrable_smul_right_of_hasCompactSupport hc hs)
    (fun y hy => hd y (hn y hy)) (by
      intro y _
      have d := ((h.differentiable (by simp) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)).hasLineDerivAt (axis i)
      simpa [partialC, Function.comp_def] using d)
  simpa only [lsmul_apply, smul_neg, integral_neg, neg_inj] using H

lemma off_support (hm : 2 ≤ m) (j k : Fin m) (h : ContDiff ℝ ∞ g)
    (c : HasCompactSupport g) (x : E m) (hx : x ∉ tsupport g) :
    w j k g x = ∫ y, K j k y • g (x-y) := by
  rw [w_eq j k h c, potential]
  have hm' : 1 ≤ m := by omega
  refine (parts j (smooth_partial k h) (compact_partial k c) x
    (fun ht => hx (support_partial k ht)) _ (G j) (localKernel hm') ?_
    (firstDerivative hm' j)).trans (parts k h c x hx _ _ (localGradient hm' j) ?_ (hessian hm j k))
  · intro y hy
    have hn := norm_ne_zero_iff.mpr hy
    unfold G
    fun_prop (disch := first | exact Or.inl hn | exact pow_ne_zero _ hn | exact hn)
  · intro y hy
    have hn := norm_ne_zero_iff.mpr hy
    unfold K
    fun_prop (disch := first | exact Or.inl hn | exact pow_ne_zero _ hn | exact hn)

private lemma kernel_bound (j k : Fin m) (y : E m) (hy : 0 < ‖y‖) :
    ‖K j k y‖ ≤ ((1 + m : ℝ) / ‖area m‖) / ‖y‖ ^ m := by
  have ha : ‖(if j = k then (1:ℝ) else 0)‖ ≤ 1 := by split <;> simp
  have hb : ‖(m:ℝ) * y j * y k / ‖y‖ ^ 2‖ ≤ m := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_natCast,
      div_le_iff₀ (by positivity), sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y j) (by positivity))
      (PiLp.norm_apply_le y k) (norm_nonneg _) (by positivity)
  rw [K, norm_div, norm_mul, Real.rpow_neg hy.le, Real.rpow_natCast, norm_inv,
    norm_pow, norm_norm, ← div_eq_mul_inv, div_right_comm]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add ha hb)) (norm_nonneg _)) (by positivity)

lemma decay (j k : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x : E m, R < ‖x‖ → ‖w j k g x‖ ≤ C / ‖x‖ ^ m := by
  obtain ⟨r,hr⟩ := c.isCompact.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun x : E m => x)).continuousOn
  let A := (1 + m : ℝ) / ‖area m‖ * 2 ^ m
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨1 + |A * ∫ y, ‖g y‖|, 2 * |r| + 1, by positivity, by positivity, ?_⟩
  intro x hx
  have hx' : 0 < ‖x‖ := by linarith [abs_nonneg r]
  have ho : x ∉ tsupport g := fun ht => by
    have hh : ‖x‖ ≤ r := hr x ht
    linarith [le_abs_self r, abs_nonneg r]
  by_cases hm : m = 1
  · subst m
    have e : w j k g x = g x := by
      simpa [w, Subsingleton.elim j 0, Subsingleton.elim k 0] using potential_lap (m := 1)
        (by decide) h c x
    rw [e, image_eq_zero_of_notMem_tsupport ho, norm_zero]
    positivity
  rw [off_support (by have := Fin.pos j; omega) j k h c x ho]
  have hi : Integrable (fun y => A / ‖x‖ ^ m * ‖g (x-y)‖) volume :=
    (((h.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (c.comp_homeomorph (Homeomorph.subLeft x))).norm).const_mul _
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_smul]
    by_cases ht : x-y ∈ tsupport g
    · have hh : ‖x-y‖ ≤ r := hr _ ht
      have hl : ‖x‖ ≤ 2 * ‖y‖ := by linarith [norm_sub_norm_le x y, le_abs_self r]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (kernel_bound j k y (by linarith)).trans ?_
      have hy : 0 < ‖y‖ := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      unfold A
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖g y‖), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_abs_self _).trans (by linarith)

lemma mem_w (j k : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    MemLp (w j k g) 2 volume := by
  have hw := (smooth_w j k h c).continuous
  obtain ⟨C,R,hC,hR,hd⟩ := decay j k h c
  let B := Metric.closedBall (0 : E m) (max R 1)
  rw [memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable]
  apply (integrableOn_iff_integrable_of_support_subset (s := Set.univ)
    (Set.subset_univ _)).mp
  rw [← Set.union_compl_self B]
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (hw.norm.pow 2).continuousOn).union ?_
  have hi : Integrable (fun x : E m => (1 + ‖x‖) ^ (-((↑(m*2 : ℕ)) : ℝ))) volume :=
    integrable_one_add_norm (by simp [E]; have := Fin.pos j; norm_cast; omega)
  refine ((hi.const_mul ((C * 2 ^ m)^2)).integrableOn).mono'
    ((hw.norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedBall.compl)] with x hx
  have ht : max R 1 < ‖x‖ := by simpa [B] using hx
  have hx' := (max_lt_iff.mp ht)
  have hp : 0 < ‖x‖ := by linarith
  change ‖‖w j k g x‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, pow_mul, ← div_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine (hd x hx'.1).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le

theorem test_facts : testFacts := by
  intro m j k g h c
  exact ⟨smooth_w j k h c, mem_w j k h c, decay j k h c, lap_w j k h c⟩

lemma commute (i j : Fin m) (h : ContDiff ℝ ∞ g) :
    partialC i (partialC j g) = partialC j (partialC i g) := by
  funext x
  have hd := (h.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).differentiable (by simp) x
  have e (a b : Fin m) : partialC a (partialC b g) x =
      fderiv ℝ (fderiv ℝ g) x (axis a) (axis b) := by
    unfold partialC
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma deriv_w (j k i : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g) :
    partialC i (w j k g) = w j k (partialC i g) := by
  have hp : ContDiff ℝ ∞ (potential g) :=
    c.contDiff_convolution_right (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
      (localKernel (Fin.pos j)) h
  rw [w, commute i j (smooth_partial k hp), commute i k hp, derivative_potential i h c, w]

open LineDeriv
private lemma pair_eq (hg : MemLp g 2 volume) (u : SchwartzMap (E m) ℂ) :
    (Lp.toTemperedDistribution (hg.toLp g)) u = ∫ x, u x * g x := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx,smul_eq_mul]

private lemma deriv_distribution (i : Fin m) (h : ContDiff ℝ ∞ g)
    (hg : MemLp g 2 volume) (hd : MemLp (partialC i g) 2 volume) :
    Lp.toTemperedDistribution (hd.toLp _) =
      lineDerivOp (axis i) (Lp.toTemperedDistribution (hg.toLp g)) := by
  ext u
  rw [TemperedDistribution.lineDerivOp_apply_apply, pair_eq, pair_eq]
  have hu : MemLp (partialC i u) 2 volume := by
    simpa only [show partialC i u = ⇑(lineDerivOp (axis i) u) by
      funext x; exact (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _).symm]
      using (lineDerivOp (axis i) u).memLp 2 volume
  have H := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := ⇑u) (g := g) (v := axis i) (hu.integrable_mul hg)
    ((u.memLp 2 volume).integrable_mul hd) ((u.memLp 2 volume).integrable_mul hg)
    (fun x _ => u.differentiableAt) (fun x _ => h.differentiable (by simp) x)
  simpa only [smul_eq_mul, _root_.neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    neg_mul, integral_neg, partialC] using H

private abbrev factor : ℂ := 2 * Real.pi * Complex.I

private lemma fourier_partial (i : Fin m) (h : ContDiff ℝ ∞ g)
    (hg : MemLp g 2 volume) (hd : MemLp (partialC i g) 2 volume) :
    ∀ᵐ x ∂volume, 𝓕 (hd.toLp _) x = factor * (x i : ℂ) * 𝓕 (hg.toLp _) x := by
  have H := congrArg (fun u : TemperedDistribution (E m) ℂ => 𝓕 u)
    (deriv_distribution i h hg hd)
  rw [Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at H
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hd.toLp _))).locallyIntegrable (by norm_num))
    (LocallyIntegrable.continuous_mul (g := fun x : E m => factor * (x i : ℂ))
      (by fun_prop) ((Lp.memLp (𝓕 (hg.toLp _))).locallyIntegrable (by norm_num)))
  intro φ hφ cφ
  let u := (show HasCompactSupport (Complex.ofRealCLM ∘ φ) from cφ.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have e := DFunLike.congr_fun H u
  have ht : Function.HasTemperateGrowth (fun x : E m => (inner ℝ x (axis i) : ℂ)) := by
    fun_prop
  have hi (x : E m) : inner ℝ x (axis i) = x i := by
    change inner ℝ x (EuclideanSpace.single i 1) = _
    simp [EuclideanSpace.inner_single_right]
  rw [show (∫ x, φ x • 𝓕 (hd.toLp _) x) = Lp.toTemperedDistribution (𝓕 (hd.toLp _)) u by
    simp [u], e]
  change factor * (TemperedDistribution.smulLeftCLM ℂ
    (fun x => (inner ℝ x (axis i) : ℂ)) (Lp.toTemperedDistribution (𝓕 (hg.toLp _)))) u = _
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, hi, smul_eq_mul, smul_eq_mul,
    Complex.real_smul]
  change factor * ((↑(x i) * ↑(φ x)) * _) = _
  ring

private lemma fourier_second (j k : Fin m) (h : ContDiff ℝ ∞ g)
    (hg : MemLp g 2 volume) (hd : MemLp (partialC k g) 2 volume)
    (he : MemLp (partialC j (partialC k g)) 2 volume) :
    ∀ᵐ x ∂volume, 𝓕 (he.toLp _) x =
      factor^2 * ((x j : ℂ) * x k) * 𝓕 (hg.toLp _) x := by
  filter_upwards [fourier_partial k h hg hd,
    fourier_partial j (smooth_partial k h) hd he] with x hx hy
  rw [hy, hx]
  ring

private lemma fourier_lap {u : E m → ℂ} (h : ContDiff ℝ ∞ g)
    (hg : MemLp g 2 volume) (hd : ∀ i, MemLp (partialC i g) 2 volume)
    (he : ∀ i, MemLp (partialC i (partialC i g)) 2 volume)
    (hu : MemLp u 2 volume) (eq : ∀ x, (∑ i, partialC i (partialC i g) x) = u x) :
    ∀ᵐ x ∂volume, 𝓕 (hu.toLp _) x = factor^2 * (‖x‖ : ℂ)^2 * 𝓕 (hg.toLp _) x := by
  let F : Fin m → L₂ m := fun i => (he i).toLp _
  have e : hu.toLp u = ∑ i, F i := by
    apply Lp.ext
    filter_upwards [hu.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ F,
      ae_all_iff.mpr (fun i => (he i).coeFn_toLp)] with x hx hy hz
    rw [hx,hy,← eq]
    exact Finset.sum_congr rfl fun i _ => (hz i).symm
  rw [e, fourier_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => 𝓕 (F i)),
    ae_all_iff.mpr (fun i => fourier_second i i h hg (hd i) (he i))] with x hx hy
  have hs : (‖x‖ : ℂ)^2 = ∑ i, (x i : ℂ) * x i := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, ← sq]
  rw [hx, hs, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hy i

lemma fourier_w (j k : Fin m) (h : ContDiff ℝ ∞ g) (c : HasCompactSupport g)
    (hg : MemLp g 2 volume) :
    ∀ᵐ x ∂volume, 𝓕 ((mem_w j k h c).toLp _) x = symbol j k x * 𝓕 (hg.toLp _) x := by
  have hd (i : Fin m) : MemLp (partialC i (w j k g)) 2 volume := by
    rw [deriv_w j k i h c]
    exact mem_w j k (smooth_partial i h) (compact_partial i c)
  have he (i : Fin m) : MemLp (partialC i (partialC i (w j k g))) 2 volume := by
    rw [deriv_w j k i h c, deriv_w j k i (smooth_partial i h) (compact_partial i c)]
    exact mem_w j k (smooth_partial i (smooth_partial i h))
      (compact_partial i (compact_partial i c))
  have hk : MemLp (partialC k g) 2 volume :=
    (smooth_partial k h).continuous.memLp_of_hasCompactSupport (compact_partial k c)
  have hjk : MemLp (partialC j (partialC k g)) 2 volume :=
    (smooth_partial j (smooth_partial k h)).continuous.memLp_of_hasCompactSupport
      (compact_partial j (compact_partial k c))
  let : Nonempty (Fin m) := ⟨j⟩
  filter_upwards [fourier_lap (smooth_w j k h c) (mem_w j k h c) hd he hjk (lap_w j k h c),
    fourier_second j k h hg hk hjk, Measure.ae_ne (volume : Measure (E m)) 0] with x hx hy hn
  have hf : factor ≠ 0 := by
    unfold factor
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hp : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 hp))
  rw [← hx, hy, symbol, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

theorem exists_multiplier : multiplier := by
  intro m j k
  refine ⟨T j k, T_norm j k, T_fourier j k, ?_, ?_⟩
  · intro g h c hg
    have e : T j k (hg.toLp _) = (mem_w j k h c).toLp _ := by
      apply (Lp.fourierTransformₗᵢ (E m) ℂ).injective
      apply Lp.ext
      filter_upwards [T_fourier j k (hg.toLp _), fourier_w j k h c hg] with x hx hy
      exact hx.trans hy.symm
    rw [e]
    exact (mem_w j k h c).coeFn_toLp
  · rintro rfl
    exact T_one j k

end A056.HessianMultiplier
