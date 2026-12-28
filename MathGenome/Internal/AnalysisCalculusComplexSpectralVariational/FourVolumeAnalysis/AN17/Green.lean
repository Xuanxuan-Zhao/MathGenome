import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Green
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set intervalIntegral
namespace FourVolumeAnalysis.AN17

local notation "J" => Icc (0 : ℝ) 1

private def A (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, s * f s
private def B (f : ℝ → ℝ) (t : ℝ) := ∫ s in t..1, (1 - s) * f s
private def F (f : ℝ → ℝ) (t : ℝ) := (1 - t) * A f t + t * B f t
private def D (f : ℝ → ℝ) (t : ℝ) := B f t - A f t

private lemma extension {h : ℝ → ℝ} (hh : ContinuousOn h J) :
    ∃ f : ℝ → ℝ, Continuous f ∧ EqOn h f J := by
  refine ⟨fun x => h (projIcc 0 1 zero_le_one x), hh.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))) (fun x => (projIcc 0 1 zero_le_one x).2), ?_⟩
  intro x hx
  simp [projIcc_of_mem zero_le_one hx]

variable {h f : ℝ → ℝ}

private lemma splitGreen (hf : Continuous f) (e : EqOn h f J) :
    EqOn (green h) (F f) J := by
  intro t ht
  let k := fun s => min t s * (1 - max t s) * f s
  have hk : Continuous k := by unfold k; fun_prop
  calc
    green h t = ∫ s in (0 : ℝ)..1, k s := by
      apply integral_congr
      rw [uIcc_of_le zero_le_one]
      intro s hs
      simp only [k, e hs]
    _ = (∫ s in (0 : ℝ)..t, k s) + ∫ s in t..1, k s :=
      (integral_add_adjacent_intervals (hk.intervalIntegrable _ _) (hk.intervalIntegrable _ _)).symm
    _ = F f t := by
      unfold F A B
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1
      · apply integral_congr
        rw [uIcc_of_le ht.1]
        intro s hs
        simp only [k, min_eq_right hs.2, max_eq_left hs.2]
        ring
      · apply integral_congr
        rw [uIcc_of_le ht.2]
        intro s hs
        simp only [k, min_eq_left hs.1, max_eq_right hs.1]
        ring

private lemma dA (hf : Continuous f) (t : ℝ) : HasDerivAt (A f) (t * f t) t := by
  have c : Continuous (fun s => s * f s) := by fun_prop
  exact integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private lemma dB (hf : Continuous f) (t : ℝ) : HasDerivAt (B f) (-((1-t) * f t)) t := by
  have c : Continuous (fun s => (1-s) * f s) := by fun_prop
  exact integral_hasDerivAt_left (c.intervalIntegrable t 1)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private lemma dF (hf : Continuous f) (t : ℝ) : HasDerivAt (F f) (D f t) t := by
  have i := hasDerivAt_id' t
  convert (((i.const_sub 1).mul (dA hf t)).add (i.mul (dB hf t))) using 1
  · rfl
  unfold D
  ring

private lemma dD (hf : Continuous f) (t : ℝ) : HasDerivAt (D f) (-f t) t := by
  convert (dB hf t).sub (dA hf t) using 1
  · rfl
  ring

private lemma smoothD (hf : Continuous f) : ContDiff ℝ 1 (D f) := by
  apply contDiff_one_iff_deriv.mpr
  exact ⟨fun t => (dD hf t).differentiableAt, (funext fun t => (dD hf t).deriv).symm ▸
    (show Continuous (fun t => -f t) from hf.neg)⟩

private lemma first (hf : Continuous f) (e : EqOn h f J) :
    EqOn (derivWithin (green h) J) (D f) J := by
  intro t ht
  exact ((dF hf t).hasDerivWithinAt.congr (fun _ hx => splitGreen hf e hx)
    (splitGreen hf e ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

theorem green_regularity : GreenRegularity := by
  intro h hh
  obtain ⟨f,hf,e⟩ := extension hh
  have eq := splitGreen hf e
  refine ⟨?_, ?_, ?_, ?_⟩
  · have cf : ContDiff ℝ (1 + 1) (F f) := by
      refine contDiff_succ_iff_deriv.mpr ⟨fun t => (dF hf t).differentiableAt,
        by simp, ?_⟩
      rw [show deriv (F f) = D f from funext fun t => (dF hf t).deriv]
      exact smoothD hf
    exact cf.contDiffOn.congr (fun _ hx => eq hx)
  · rw [eq (left_mem_Icc.mpr zero_le_one)]
    simp [F, A]
  · rw [eq (right_mem_Icc.mpr zero_le_one)]
    simp [F, B]
  · intro t ht
    have d := first hf e
    rw [((dD hf t).hasDerivWithinAt.congr (fun _ hx => d hx) (d ht)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht), neg_neg, e ht]

theorem green_weak : GreenWeak := by
  intro h hh v hv h0 h1
  obtain ⟨f,hf,e⟩ := extension hh
  have ac : AbsolutelyContinuousOnInterval (D f) 0 1 :=
    (smoothD hf).contDiffOn.absolutelyContinuousOnInterval
  have q : (∫ t in (0 : ℝ)..1, derivWithin (green h) J t * deriv v t) =
      ∫ t in (0 : ℝ)..1, D f t * deriv v t := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [first hf e ht]
  rw [q, ac.integral_mul_deriv_eq_deriv_mul hv, h0, h1, mul_zero, mul_zero,
    sub_zero, zero_sub, ← integral_neg]
  apply integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [(dD hf t).deriv, e ht, neg_mul, neg_neg]

private lemma weighted (hf : Continuous f) {M a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwf : ∀ x ∈ Icc a b, 0 ≤ w x ∧ |f x| ≤ M) :
    |∫ x in a..b, w x * f x| ≤ (∫ x in a..b, w x) * M := by
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine (norm_integral_le_integral_norm hab).trans (integral_mono_on hab
    ((hw.mul hf).norm.intervalIntegrable _ _) ((hw.mul continuous_const).intervalIntegrable _ _) ?_)
  intro x hx
  obtain ⟨hwx,hfx⟩ := hwf x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwx]
  exact mul_le_mul_of_nonneg_left hfx hwx

private lemma bounds (hf : Continuous f) {M : ℝ} (hm : ∀ s ∈ J, |f s| ≤ M)
    {t : ℝ} (ht : t ∈ J) :
    |F f t| ≤ M / 8 ∧ |D f t| ≤ M := by
  have hM := (abs_nonneg _).trans (hm 0 (left_mem_Icc.mpr zero_le_one))
  have ha : |A f t| ≤ t^2 / 2 * M := by
    have p := weighted hf ht.1 (fun x => x) continuous_id
      (fun x hx => ⟨hx.1, hm x ⟨hx.1, hx.2.trans ht.2⟩⟩)
    rw [integral_id, zero_pow (by decide), sub_zero] at p
    exact p
  have hb : |B f t| ≤ (1-t)^2 / 2 * M := by
    have p := weighted hf ht.2 (fun x => 1-x) (by fun_prop)
      (fun x hx => ⟨sub_nonneg.mpr hx.2, hm x ⟨ht.1.trans hx.1, hx.2⟩⟩)
    rw [integral_sub (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      integral_const, smul_eq_mul, integral_id] at p
    unfold B
    exact p.trans (le_of_eq (by ring))
  constructor
  · unfold F
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    refine (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1)).trans ?_
    linarith [mul_nonneg (sq_nonneg (2*t-1)) hM]
  · unfold D
    refine (abs_sub _ _).trans ((add_le_add hb ha).trans ?_)
    linarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hM]

theorem green_estimates : GreenEstimates := by
  intro h hh M hm
  obtain ⟨f,hf,e⟩ := extension hh
  have bm : ∀ s ∈ J, |f s| ≤ M := fun s hs => by rw [← e hs]; exact hm s hs
  have eq := splitGreen hf e
  constructor
  · intro t ht
    rw [eq ht]
    exact (bounds hf bm ht).1
  · intro t ht u hu
    rw [eq ht, eq hu, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (dF hf x).differentiableAt) ?_ (convex_Icc _ _) hu ht
    intro x hx
    rw [(dF hf x).deriv, Real.norm_eq_abs]
    exact (bounds hf bm hx).2

end FourVolumeAnalysis.AN17
