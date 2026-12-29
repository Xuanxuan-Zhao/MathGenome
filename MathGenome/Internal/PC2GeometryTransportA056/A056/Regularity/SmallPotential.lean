import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmallPotential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HessianWeakEndpoint

noncomputable section
open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ContDiff Convolution Pointwise
namespace A056.SmallPotential
open LaplacianKernel HessianMultiplier
variable {m : ℕ} {f : E m → ℝ} {S K : Set (E m)}

lemma ds (j : Fin m) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D j f) :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

lemma dc (j : Fin m) (c : HasCompactSupport f) : HasCompactSupport (D j f) :=
  (c.fderiv ℝ).comp_left (g := fun L : E m →L[ℝ] ℝ => L (axis j)) rfl

lemma ns (hm : 1 ≤ m) (h : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    ContDiff ℝ ∞ (newton f) :=
  c.contDiff_convolution_right (mul ℝ ℝ) (localKernel hm) h

def liftR (f : E m → ℝ) := Complex.ofRealCLM ∘ f

lemma liftD (j : Fin m) (h : ContDiff ℝ ∞ f) :
    partialC j (liftR f) = liftR (D j f) := by
  funext x
  unfold partialC liftR
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x
    (h.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

lemma liftN (f : E m → ℝ) : potential (liftR f) = liftR (newton f) := by
  funext x
  change (∫ y, Γ m y • (↑(f (x-y)) : ℂ)) = ↑(∫ y, Γ m y * f (x-y))
  rw [← integral_complex_ofReal]
  simp [Complex.real_smul]

lemma dn (j : Fin m) (h : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    D j (newton f) = newton (D j f) := by
  have H := derivative_potential j (g := liftR f) (Complex.ofRealCLM.contDiff.comp h)
    (c.comp_left Complex.ofRealCLM.map_zero)
  rw [liftN, liftD j (ns (Fin.pos j) h c), liftD j h, liftN] at H
  exact funext fun x => Complex.ofReal_injective (congrFun H x)

def lap (f : E m → ℝ) (x : E m) := ∑ i, D i (D i f) x

lemma lapN (hm : 1 ≤ m) (h : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    lap (newton f) = f := by
  funext x
  have H := potential_lap hm (g := liftR f) (Complex.ofRealCLM.contDiff.comp h)
    (c.comp_left Complex.ofRealCLM.map_zero) x
  have hn := ns hm h c
  simp only [liftN, liftD _ hn, liftD _ (ds _ hn)] at H
  apply Complex.ofReal_injective
  rw [lap, Complex.ofReal_sum]
  exact H


variable {F : ℕ → E m → ℝ}

lemma small.compact (h : small S F) (hs : IsCompact S) (n : ℕ) :
    HasCompactSupport (F n) := hs.of_isClosed_subset (isClosed_tsupport _) (h.1 n).2

lemma small.norm (h : small S F) :
    Tendsto (fun n => ∫ x, ‖F n x‖) atTop (𝓝 0) := by
  have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.2
  rw [ENNReal.toReal_zero] at H
  refine H.congr fun n => ?_
  have a := (h.1 n).1.continuous.aestronglyMeasurable (μ := volume)
  simp only [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm a, integral_norm_eq_lintegral_enorm a]

lemma grad_eq (hm : 2 ≤ m) (j : Fin m) (h : ContDiff ℝ ∞ f) (c : HasCompactSupport f)
    (x : E m) : D j (newton f) x = ∫ y, G j y * f (x-y) := by
  have H := gradientPairing hm j (fun y => f (x-y)) (h.comp (contDiff_const.sub contDiff_id))
    (c.comp_homeomorph (Homeomorph.subLeft x))
  have e : D j (fun y => f (x-y)) = fun y => -D j f (x-y) := by
    funext y
    unfold D
    erw [((h.differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).fderiv]
    simp
  rw [dn j h c]
  simpa only [e, mul_neg, integral_neg, neg_inj, newton] using H

lemma grad_one (hm : m = 1) (j : Fin m) (h : ContDiff ℝ ∞ f) (c : HasCompactSupport f)
    (x : E m) : ‖D j (newton f) x‖ ≤ (∫ y, ‖f y‖) * ‖axis j‖ := by
  apply ((fderiv ℝ (newton f) x).le_opNorm _).trans
  refine mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lip' ℝ
    (integral_nonneg fun _ => norm_nonneg _) (Eventually.of_forall fun z => ?_)) (norm_nonneg _)
  have hi (a : E m) : Integrable (fun y => Γ m (a-y) * f y) volume :=
    (show Continuous (fun y => Γ m (a-y)) by simp [Γ, hm]; fun_prop).mul h.continuous
      |>.integrable_of_hasCompactSupport c.mul_left
  have eq (a : E m) : newton f a = ∫ y, Γ m (a-y) * f y := by
    rw [newton, ← integral_sub_left_eq_self (fun y => Γ m y * f (a-y)) volume a]
    simp
  rw [eq, eq, ← integral_sub (hi z) (hi x), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((hi z).sub (hi x)).norm
    ((h.continuous.integrable_of_hasCompactSupport c).norm.mul_const _) fun y => ?_)
  simp only [← sub_mul, norm_mul, Γ, hm, ite_true, ← sub_div, norm_div]
  rw [mul_comm _ ‖f y‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have H := norm_sub_norm_le (z-y) (x-y)
  have H' := norm_sub_norm_le (x-y) (z-y)
  rw [sub_sub_sub_cancel_right] at H
  rw [sub_sub_sub_cancel_right, norm_sub_rev x z] at H'
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (abs_le.mpr ⟨by linarith, H⟩)

lemma localGrad (hs : IsCompact S) (h : small S F) (j : Fin m) (hk : IsCompact K) :
    Tendsto (fun n => ∫ x in K, ‖D j (newton (F n)) x‖) atTop (𝓝 0) := by
  have sm (n) := (h.1 n).1
  have cp := h.compact hs
  have di (n) := (ds j (ns (Fin.pos j) (sm n) (cp n))).continuous.norm.continuousOn.integrableOn_compact (μ := volume) hk
  by_cases hm : m = 1
  · have H := (h.norm.mul_const ‖axis j‖).const_mul (volume.real K)
    rw [zero_mul, mul_zero] at H
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) H
    rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono (di n) (integrableOn_const hk.measure_lt_top.ne)
      (fun x => grad_one hm j (sm n) (cp n) x)
  have hd : 2 ≤ m := by have := Fin.pos j; omega
  let A := K + -S
  have ha := hk.add hs.neg
  let B := A.indicator (G j)
  have hb : Integrable B volume :=
    (integrable_indicator_iff ha.measurableSet).mpr ((localGradient (Fin.pos j) j).integrableOn_isCompact ha)
  have H := h.norm.const_mul (∫ y, ‖B y‖)
  rw [mul_zero] at H
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) H
  have hf := ((sm n).continuous.integrable_of_hasCompactSupport (cp n) (μ := volume)).norm
  rw [← show (mul ℝ ℝ) (∫ y, ‖B y‖) (∫ y, ‖F n y‖) = _ * _ from rfl,
    ← integral_convolution (mul ℝ ℝ) hb.norm hf]
  have hi := hb.norm.integrable_convolution (mul ℝ ℝ) hf
  refine le_trans ?_ (setIntegral_le_integral (s := K) hi (Eventually.of_forall fun x =>
    integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine integral_mono_ae (di n) hi.integrableOn ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [grad_eq hd j (sm n) (cp n)]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with y
  change ‖G j y * F n (x-y)‖ = ‖B y‖ * ‖F n (x-y)‖
  by_cases hy : F n (x-y) = 0
  · simp [hy]
  have hy' : y ∈ A := ⟨x,hx,-(x-y),neg_mem_neg.mpr ((h.1 n).2
    (subset_tsupport _ hy)), by abel⟩
  rw [norm_mul, show B y = G j y from indicator_of_mem hy' _]


def Paired (F : ℕ → E m → ℝ) : Prop :=
  ∀ φ : E m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ K : Set (E m), IsCompact K →
      TendstoUniformlyOn (fun n a => ∫ x, F n x * φ (x - a)) 0 atTop K

lemma paired_of_local (sm : ∀ n, ContDiff ℝ ∞ (F n))
    (h : ∀ K : Set (E m), IsCompact K →
      Tendsto (fun n => ∫ x in K, ‖F n x‖) atTop (𝓝 0)) : Paired F := by
  intro φ hφ c K hk
  obtain ⟨C,hC⟩ := c.exists_bound_of_continuous hφ.continuous
  have ha := c.isCompact.add hk
  have H := (h _ ha).mul_const C
  rw [zero_mul] at H
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [H.eventually (gt_mem_nhds he)] with n hn
  intro a ha'
  rw [Pi.zero_apply, dist_zero_left]
  refine lt_of_le_of_lt ?_ hn
  rw [← integral_mul_const]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ + K)
    (f := fun x => F n x * φ (x-a)) (by
      intro x hx
      have ht : x-a ∉ tsupport φ := fun ht => hx ⟨x-a,ht,a,ha',sub_add_cancel _ _⟩
      rw [image_eq_zero_of_notMem_tsupport ht, mul_zero])]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (((sm n).continuous.mul (hφ.continuous.comp (continuous_id.sub continuous_const))).norm.continuousOn.integrableOn_compact ha)
    (((sm n).continuous.norm.continuousOn.integrableOn_compact ha).mul_const C) fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

lemma intPair {φ : E m → ℝ} (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (c : HasCompactSupport φ) (a : E m) :
    Integrable (fun x => f x * φ (x-a)) volume :=
  (hf.continuous.mul (hφ.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport (c.comp_homeomorph (Homeomorph.subRight a)).mul_left

lemma Paired.deriv (p : Paired F) (sm : ∀ n, ContDiff ℝ ∞ (F n)) (j : Fin m) :
    Paired (fun n => D j (F n)) := by
  intro φ hφ c K hk
  have H := (p _ (ds j hφ) (dc j c) K hk).neg
  rw [neg_zero] at H
  have eq (a : E m) : D j (fun x => φ (x-a)) = fun x => D j φ (x-a) := by
    funext x
    unfold D
    erw [((hφ.differentiable (by simp) (x-a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a)).fderiv]
    rfl
  convert H using 1
  funext n a
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := F n) (g := fun x => φ (x-a)) (v := axis j)
    (intPair (ds j (sm n)) hφ c a)
    (by change Integrable (fun x => F n x * D j (fun y => φ (y-a)) x) volume
        rw [eq]; exact intPair (sm n) (ds j hφ) (dc j c) a)
    (intPair (sm n) hφ c a) (fun x _ => (sm n).differentiable (by simp) x)
    (fun x _ => (hφ.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x)
  change (∫ x, F n x * D j (fun y => φ (y-a)) x) = -∫ x, D j (F n) x * φ (x-a) at hh
  rw [eq] at hh
  exact (neg_eq_iff_eq_neg.mp hh.symm)


def Vanish (F : ℕ → E m → ℝ) :=
  ∀ K : Set (E m), IsCompact K → TendstoInMeasure (volume.restrict K) F atTop 0

lemma Vanish.sub {H : ℕ → E m → ℝ} (hf : Vanish F) (hh : Vanish H) :
    Vanish (F - H) := by
  intro K hk
  refine tendstoInMeasure_iff_norm.mpr fun ε he => ?_
  have h := (tendstoInMeasure_iff_norm.mp (hf K hk) (ε/2) (by positivity)).add
    (tendstoInMeasure_iff_norm.mp (hh K hk) (ε/2) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun n => le_trans (measure_mono ?_) (measure_union_le _ _))
  intro x hx
  simp only [mem_ofPred_eq, mem_union, Pi.zero_apply, sub_zero, Pi.sub_apply] at *
  by_contra! hn
  linarith [norm_sub_le (F n x) (H n x)]

lemma vanish_w (hs : IsCompact S) (h : small S F) (j k : Fin m) :
    Vanish (fun n => D j (D k (newton (F n)))) := by
  obtain ⟨C,_,hw⟩ := HessianWeakEndpoint.weak_endpoint m
  intro K _
  refine tendstoInMeasure_iff_norm.mpr fun ε he => ?_
  have H := ENNReal.Tendsto.const_mul h.2 (a := ENNReal.ofReal (C / (ε/2))) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) ?_
  intro n
  have sm := (h.1 n).1
  have cp := h.compact hs n
  have W := hw j k (liftR (F n)) (Complex.ofRealCLM.contDiff.comp sm)
    (cp.comp_left Complex.ofRealCLM.map_zero) (ε/2) (by positivity)
  have hn := ns (Fin.pos j) sm cp
  have e : eLpNorm (liftR (F n)) 1 volume = eLpNorm (F n) 1 volume :=
    eLpNorm_congr_norm_ae (Complex.ofRealCLM.continuous.comp sm.continuous).aestronglyMeasurable
      sm.continuous.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  rw [e, w, liftN, liftD k hn, liftD j (ds k hn)] at W
  refine le_trans (Measure.restrict_le_self _) (le_trans (measure_mono ?_) W)
  intro x hx
  simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hx
  change ε / 2 < ‖(↑(D j (D k (newton (F n))) x) : ℂ)‖
  rw [Complex.norm_real]
  exact (half_lt_self he).trans_le hx

structure Good (F R : ℕ → E m → ℝ) : Prop where
  sm : ∀ n, ContDiff ℝ ∞ (F n)
  eq : ∀ n, lap (F n) = R n
  vanish : Vanish F
  paired : Paired F

lemma Good.sub {H R T : ℕ → E m → ℝ} (a : Good F R) (b : Good H T) :
    Good (F-H) (R-T) := by
  refine ⟨fun n => (a.sm n).sub (b.sm n), ?_, a.vanish.sub b.vanish, ?_⟩
  · intro n
    have aux {p q : E m → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (i : Fin m) :
        D i (p-q) = D i p - D i q := by
      funext x
      rw [D, fderiv_sub (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
      rfl
    rw [Pi.sub_apply, Pi.sub_apply, ← a.eq, ← b.eq]
    funext x
    simp only [lap, aux (a.sm n) (b.sm n), aux (ds _ (a.sm n)) (ds _ (b.sm n)),
      Pi.sub_apply, Finset.sum_sub_distrib]
  · intro φ hφ c K hk
    have H' := (a.paired φ hφ c K hk).sub (b.paired φ hφ c K hk)
    rw [sub_zero] at H'
    convert H' using 1
    funext n y
    simp only [Pi.sub_apply, sub_mul, integral_sub (intPair (a.sm n) hφ c y)
      (intPair (b.sm n) hφ c y)]


lemma good_zero : Good (m := m) 0 0 := by
  refine ⟨fun _ => contDiff_const, ?_, ?_, ?_⟩
  · intro n
    funext x
    have z (i : Fin m) : D i (0 : E m → ℝ) = 0 := by funext y; simp [D, Pi.zero_def]
    change (∑ i, D i (D i (0 : E m → ℝ)) x) = 0
    simp [z]
  · intro K _
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simp
  · intro φ _ _ K _
    simp [Metric.tendstoUniformlyOn_iff]
    exact fun _ he => ⟨0, fun _ _ _ _ => he⟩

lemma good_sum {ι : Type} (P R : ι → ℕ → E m → ℝ) (s : Finset ι)
    (h : ∀ i, Good (P i) (R i)) :
    Good (fun n x => ∑ i ∈ s, P i n x) (fun n x => ∑ i ∈ s, R i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (good_zero (m := m))
  | @insert i s hi ih =>
    have H := (h i).sub (good_zero.sub ih)
    simpa only [Finset.sum_insert hi, zero_sub, sub_neg_eq_add, Pi.add_def] using H

lemma good_grad (hs : IsCompact S) (h : small S F) (j : Fin m) :
    Good (fun n => D j (newton (F n))) (fun n => D j (F n)) := by
  have sm (n) := ds j (ns (Fin.pos j) (h.1 n).1 (h.compact hs n))
  have H (K : Set (E m)) (hk : IsCompact K) := localGrad hs h j hk
  refine ⟨sm, ?_, ?_, paired_of_local sm H⟩
  · intro n
    rw [dn j (h.1 n).1 (h.compact hs n)]
    exact lapN (Fin.pos j) (ds j (h.1 n).1) (dc j (h.compact hs n))
  · intro K hk
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have L := ENNReal.tendsto_ofReal (H K hk)
    rw [ENNReal.ofReal_zero] at L
    refine L.congr fun n => ?_
    have hi := (sm n).continuous.continuousOn.integrableOn_compact (μ := volume) hk
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_enorm hi]

lemma good_hess (hs : IsCompact S) (h : small S F) (j k : Fin m) :
    Good (fun n => D j (D k (newton (F n)))) (fun n => D j (D k (F n))) := by
  have H := good_grad hs h k
  refine ⟨fun n => ds j (H.sm n), ?_, vanish_w hs h j k, H.paired.deriv H.sm j⟩
  intro n
  have a := (h.1 n).1
  have b := h.compact hs n
  rw [dn k a b, dn j (ds k a) (dc k b)]
  exact lapN (Fin.pos j) (ds j (ds k a)) (dc j (dc k b))

theorem small_potential : result := by
  intro m S hs g e hg he
  have H := (good_sum _ _ Finset.univ (fun j => good_grad hs (hg j) j)).sub
    (good_sum _ _ Finset.univ (fun j => good_sum _ _ Finset.univ
      (fun k => good_hess hs (he k j) j k)))
  exact ⟨fun n => ⟨H.sm n, fun x => congrFun (H.eq n) x⟩, H.vanish, H.paired⟩

end A056.SmallPotential


