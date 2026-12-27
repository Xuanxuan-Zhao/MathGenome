import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Balls
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.DerivativePointwise
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open P102.U4 MeasureTheory Metric
open scoped ContDiff ENNReal
namespace JointAnalysis.AN11

variable {d : ℕ}

private lemma monomial_cont (α : MultiIndex d) : Continuous (fun x => coordMonomial α x) := by
  induction α using Multiset.induction_on with
  | empty => simp [coordMonomial, continuous_const]
  | cons i α ih =>
    simp only [coordMonomial, Multiset.map_cons, Multiset.prod_cons] at *
    exact (EuclideanSpace.proj i).continuous.mul ih

private lemma monomial_two (α : MultiIndex d) (y : Space d) :
    coordMonomial α ((2 : ℝ) • y) = 2 ^ α.card * coordMonomial α y := by
  induction α using Multiset.induction_on with
  | empty => simp [coordMonomial]
  | cons i α ih =>
    simp only [coordMonomial, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      PiLp.smul_apply, smul_eq_mul, pow_succ] at *
    rw [ih]
    ring

/- The normalized dilation scales the degree-k moments by 2⁻ᵏ. This
linear combination preserves mass and kills the degree-n moments. -/
private def cancelDegree (n : ℕ) (f : Space d → ℝ) (x : Space d) :=
  ((2 : ℝ)^n * (2 ^ Module.finrank ℝ (Space d)) * f ((2 : ℝ) • x) - f x) / (2^n - 1)

private lemma double_support {f : Space d → ℝ}
    (hf : tsupport f ⊆ closedBall 0 (1/2)) :
    Function.support (fun x => f ((2 : ℝ) • x)) ⊆ closedBall 0 (1/2) := by
  intro x hx
  have h := hf (subset_tsupport f (show (2 : ℝ) • x ∈ Function.support f from hx))
  simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at *
  linarith

private lemma cancel_moment (n : ℕ) {f : Space d → ℝ} (hc : Continuous f)
    (hf : tsupport f ⊆ closedBall 0 (1/2)) (α : MultiIndex d) :
    (∫ x, cancelDegree n f x * coordMonomial α x) =
      (2^n / (2:ℝ)^α.card - 1) * (∫ x, f x * coordMonomial α x) / (2^n - 1) := by
  have h1 : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ((subset_tsupport f).trans hf)
  have h2 : HasCompactSupport (fun x => f ((2 : ℝ) • x)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (double_support hf)
  have hi : Integrable (fun x => f x * coordMonomial α x) volume := (hc.mul (monomial_cont α)).integrable_of_hasCompactSupport (h1.mul_right)
  have hd : Integrable (fun x => f ((2 : ℝ) • x) * coordMonomial α x) volume := ((hc.comp ((continuous_const (y := (2 : ℝ))).smul (continuous_id (X := Space d)) :
    Continuous (fun x : Space d => (2 : ℝ) • x))).mul (monomial_cont α)).integrable_of_hasCompactSupport
      (h2.mul_right)
  have hs := Measure.integral_comp_smul_of_nonneg volume
    (fun x => f x * coordMonomial α x) 2 (hR := by norm_num)
  simp only [monomial_two, smul_eq_mul, mul_left_comm (f _) ((2:ℝ)^α.card), integral_const_mul] at hs
  simp only [cancelDegree, div_mul_eq_mul_div, sub_mul, mul_assoc, integral_div]
  rw [integral_sub (hd.const_mul _ |>.const_mul _) hi, integral_const_mul, integral_const_mul]
  rw [one_mul]
  congr 2
  field_simp at hs ⊢
  linear_combination hs

private lemma kernel_aux (d n : ℕ) :
    ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ closedBall 0 (1/2) ∧
      (∫ x, f x) = 1 ∧ ∀ α : MultiIndex d, 0 < α.card → α.card ≤ n →
        (∫ x, f x * coordMonomial α x) = 0 := by
  induction n with
  | zero =>
    let b : ContDiffBump (0 : Space d) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
    refine ⟨b.normed volume, b.contDiff_normed, ?_, b.integral_normed, ?_⟩
    · rw [b.tsupport_normed_eq]
    · intro α h h'
      omega
  | succ n ih =>
    obtain ⟨f, hc, hf, hi, hm⟩ := ih
    refine ⟨cancelDegree (n+1) f, ?_, ?_, ?_, ?_⟩
    · unfold cancelDegree
      have hs : ContDiff ℝ ∞ (fun x : Space d => (2 : ℝ) • x) := by fun_prop
      exact ((contDiff_const.mul (hc.comp hs)).sub hc).div_const _
    · apply closure_minimal _ isClosed_closedBall
      intro x hx
      by_contra h
      have h1 : f x = 0 := by
        by_contra hn
        exact h (hf (subset_tsupport f hn))
      have h2 : f ((2 : ℝ) • x) = 0 := by
        by_contra hn
        exact h (double_support hf hn)
      exact hx (by simp [cancelDegree, h1, h2])
    · have he := cancel_moment (n+1) hc.continuous hf 0
      have hp : (1 : ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
      simpa [coordMonomial, hi, div_self (sub_ne_zero.mpr hp.ne')] using he
    · intro α h hl
      rw [cancel_moment _ hc.continuous hf]
      rcases hl.eq_or_lt with he|he
      · rw [he, div_self (by positivity)]
        simp
      · rw [hm α h (by omega)]
        simp

theorem exists_momentKernel : Expected.MomentKernel := by
  intro d m
  obtain ⟨f,hc,hf,hi,hm⟩ := kernel_aux d m
  exact ⟨f,hc,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport f).trans hf), hf.trans (closedBall_subset_ball (by norm_num)),
    hi, fun α h hl => hm α h hl.le⟩

open Filter Set
open scoped Topology Pointwise
variable {𝕜 : Type} [RCLike 𝕜] {u : Space d → 𝕜} {w : Space d → ℝ}

private def avgAt (w : Space d → ℝ) (u : Space d → 𝕜) (x : Space d) (t : ℝ) :=
  ∫ y, w y • u (x + t • y)

private lemma avgInt (hw : Continuous w) (hk : HasCompactSupport w)
    (hu : Continuous u) (x : Space d) (t : ℝ) :
    Integrable (fun y => w y • u (x + t • y)) volume :=
  (hw.smul (hu.comp (by fun_prop : Continuous (fun y : Space d => x + t • y)))).integrable_of_hasCompactSupport
    hk.smul_right

private lemma avgDeriv (hw : Continuous w) (hk : HasCompactSupport w)
    (hu : ContDiff ℝ ∞ u) (x : Space d) (t : ℝ) :
    HasDerivAt (avgAt w u x)
      (∑ i, avgAt (fun y => w y * y i) (fun z => fderiv ℝ u z (coordinateVector d i)) x t) t := by
  let D := fun (s : ℝ) (y : Space d) => w y • fderiv ℝ u (x + s • y) y
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hD : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hk.isCompact).exists_bound_of_continuousOn
    hD.continuousOn
  have H : HasDerivAt (avgAt w u x) (∫ y, D t y) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s (y : Space d) => w y • u (x + s • y)) (F' := D)
      (closedBall_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s => (avgInt hw hk hu.continuous x s).aestronglyMeasurable)
      (avgInt hw hk hu.continuous x t) ((show Continuous (D t) by unfold D; fun_prop).aestronglyMeasurable)
      ?_ ((integrableOn_const (C := C) hk.isCompact.measure_lt_top.ne).integrable_indicator hk.isCompact.measurableSet) ?_).2
    · refine Eventually.of_forall fun y s hs => ?_
      by_cases hy : y ∈ tsupport w
      · rw [indicator_of_mem hy]
        exact hC (s,y) ⟨hs,hy⟩
      · have hz : w y = 0 := by by_contra hn; exact hy (subset_tsupport w hn)
        simp [hy,D,hz]
    · refine Eventually.of_forall fun y s _ => ?_
      have ha : HasDerivAt (fun r : ℝ => x + r • y) y s := by
        simpa using ((hasDerivAt_id' s).smul_const y).const_add x
      exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ha).const_smul (w y)
  convert H using 1
  unfold avgAt
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have he : ∑ i, y i • coordinateVector d i = y := by
      simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y
    unfold D
    have hh (L : Space d →L[ℝ] 𝕜) : (∑ i, (w y * y i) • L (coordinateVector d i)) = w y • L y := by
      simpa only [map_sum, map_smul, Finset.smul_sum, mul_smul] using congrArg (fun v => w y • L v) he
    exact hh _
  · intro i _
    exact avgInt (hw.mul (EuclideanSpace.proj i).continuous) hk.mul_right
      (hd.clm_apply continuous_const) x t

private lemma changeBall (g : Space d → ℝ) (x : Space d) {t : ℝ} (ht : 0 < t) :
    (∫ y in ball (0 : Space d) 1, g (x + t • y)) =
    (t ^ Module.finrank ℝ (Space d))⁻¹ * ∫ y in ball x t, g y := by
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => g (x+z)) _ ht,
    smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le, mul_one, smul_eq_mul]
  congr 1
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball x t).indicator g) x]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp [indicator, mem_ball]

private lemma maxBall (g : Space d → ℝ) (hg : Continuous g) (x : Space d)
    (hfin : Specs.AN06.Maximal.centeredBallMaximal g x ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (∫ y in ball (0 : Space d) 1, ‖g (x + t • y)‖) ≤
      volume.real (ball (0 : Space d) 1) * (Specs.AN06.Maximal.centeredBallMaximal g x).toReal := by
  have h := changeBall (fun _ => (1:ℝ)) x ht
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  have ha : AN06.Maximal.ballAverage g x t ≤ Specs.AN06.Maximal.centeredBallMaximal g x :=
    le_iSup₂_of_le t ht le_rfl
  rw [AN06.Maximal.ballAverage_eq_integral g hg.locallyIntegrable x ht,
    ENNReal.ofReal_le_iff_le_toReal hfin] at ha
  have hp : 0 < volume.real (ball x t) := ENNReal.toReal_pos
    (measure_ball_pos volume x ht).ne' measure_ball_lt_top.ne
  rw [changeBall (fun z => ‖g z‖) x ht,h,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hp).mp ha) (by positivity)


private lemma top_cont (m : ℕ) (hu : ContDiff ℝ ∞ u) : Continuous (topPartialSum m u) := by
  unfold topPartialSum
  exact continuous_finsetSum _ fun α _ => (partialWord_contDiff hu _).continuous.norm

private lemma word_le_top (m : ℕ) (hu : ContDiff ℝ ∞ u) (l : List (Fin d))
    (hl : l.length = m) (z : Space d) :
    ‖partialWord u l z‖ ≤ ‖topPartialSum m u z‖ := by
  let a : SobolevIndex d m := ⟨l, by simpa using hl.le⟩
  have he : partialWord u l = multiPartial u a.val :=
    partialWord_perm hu (Multiset.coe_eq_coe.mp (Multiset.sort_eq a.val (· ≤ ·)).symm)
  rw [he]
  refine le_trans ?_ (le_abs_self (topPartialSum m u z))
  exact Finset.single_le_sum (f := fun b : SobolevIndex d m => ‖multiPartial u b.val z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simpa [a]⟩)

private lemma topAvg (m : ℕ) (hu : ContDiff ℝ ∞ u) (l : List (Fin d))
    (hl : l.length = m) (x : Space d)
    (hf : Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x ≠ ⊤)
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ y, ‖w y‖ ≤ K)
    (hs : ∀ y, y ∉ ball (0 : Space d) 1 → w y = 0) {t : ℝ} (ht : 0 < t) :
    ‖avgAt w (partialWord u l) x t‖ ≤
      K * (volume.real (ball (0 : Space d) 1) *
        (Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x).toReal) := by
  let s := ball (0 : Space d) 1
  have hc : Continuous (fun y : Space d => ‖topPartialSum m u (x + t • y)‖) :=
    ((top_cont m hu).comp (by fun_prop : Continuous (fun y : Space d => x + t • y))).norm
  have hi : IntegrableOn (fun y : Space d => ‖topPartialSum m u (x + t • y)‖) s volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  unfold avgAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
    (fun y hy => by simp [hs y hy])]
  refine le_trans (norm_integral_le_of_norm_le (hi.integrable.const_mul K) (Eventually.of_forall fun y => ?_)) ?_
  · rw [norm_smul]
    exact mul_le_mul (hw y) (word_le_top m hu l hl _) (norm_nonneg _) hK
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (maxBall _ (top_cont m hu) x hf ht) hK

/- Reverse the interval so the derivative bound is only used at positive scales. -/
private lemma scaleBound {f f' : ℝ → 𝕜} {C t : ℝ} (ht : 0 < t)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hb : ∀ s, 0 < s → s ≤ t → ‖f' s‖ ≤ C) :
    ‖f t - f 0‖ ≤ C * t := by
  have h (s : ℝ) : HasDerivAt (fun r => f (t-r)) (-f' (t-s)) s := by
    simpa [Function.comp_def] using! (hd (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (f' := fun r => -f' (t-r)) (C := C)
    (fun s _ => (h s).hasDerivWithinAt) (fun s hs => by
      rw [norm_neg]; exact hb _ (sub_pos.mpr hs.2) (sub_le_self _ hs.1)) t ⟨ht.le,le_rfl⟩
  simpa [norm_sub_rev] using he

private lemma avgZero (w : Space d → ℝ) (u : Space d → 𝕜) (x : Space d) :
    avgAt w u x 0 = (∫ y, w y) • u x := by
  simp [avgAt, integral_smul_const]

/- Induction on the number of derivatives remaining. Differentiation in
scale inserts a coordinate factor into the weight. The new weight has
zero integral whenever another integration step is needed. At order m
we estimate the average itself by the centered maximal function. -/
private lemma remainder (m : ℕ) (hu : ContDiff ℝ ∞ u) (x : Space d)
    (hf : Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x ≠ ⊤)
    {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (l : List (Fin d)) (hl : l.length + n = m)
    (hc : Continuous w) (hk : HasCompactSupport w) (hw : ∀ y, ‖w y‖ ≤ K)
    (hs : ∀ y, y ∉ ball (0 : Space d) 1 → w y = 0)
    (hm : ∀ α : MultiIndex d, 0 < α.card → α.card < n →
      (∫ y, w y * coordMonomial α y) = 0) {t : ℝ} (ht : 0 < t) :
    ‖avgAt w (partialWord u l) x t -
      (if n = 0 then 0 else avgAt w (partialWord u l) x 0)‖ ≤
      d ^ n * (K * (volume.real (ball (0 : Space d) 1) *
        (Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x).toReal)) * t ^ n := by
  induction n generalizing w l t with
  | zero =>
    simpa using topAvg m hu l (by omega) x hf hK hw hs ht
  | succ n ih =>
    let A := K * (volume.real (ball (0 : Space d) 1) *
        (Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x).toReal)
    have hA : 0 ≤ A := by unfold A; positivity
    simp only [Nat.succ_ne_zero, ite_false]
    refine le_trans (scaleBound (C := d * ((d:ℝ)^n * A * t^n)) ht
      (avgDeriv hc hk (partialWord_contDiff hu l) x) ?_) ?_
    · intro s hs0 hst
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun _ => (d:ℝ)^n * A * t^n) ?_) (by simp)
      intro i _
      let v := fun y : Space d => w y * y i
      have hv : ∀ y, y ∉ ball (0 : Space d) 1 → v y = 0 :=
        fun y hy => by simp [v,hs y hy]
      have hb : ∀ y, ‖v y‖ ≤ K := by
        intro y
        by_cases hy : y ∈ ball (0 : Space d) 1
        · simp only [mem_ball, dist_zero_right] at hy
          rw [show v y = w y * y i from rfl, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le y i).trans hy.le)).trans (hw y)
        · simpa [hv y hy] using hK
      have hz (α : MultiIndex d) (hα : α.card < n) :
          (∫ y, v y * coordMonomial α y) = 0 := by
        simpa [v,coordMonomial,mul_assoc] using
          hm (i ::ₘ α) (by simp) (by simpa)
      have hh := ih (w := v) (i :: l) (by simp; omega)
        (hc.mul (EuclideanSpace.proj i).continuous) hk.mul_right hb hv
        (fun α _ => hz α) hs0
      have he : (if n = 0 then (0:𝕜) else avgAt v (partialWord u (i :: l)) x 0) = 0 := by
        split
        · rfl
        · have hi : (∫ y, v y) = 0 := by
            simpa [coordMonomial] using hz 0 (by simp; omega)
          rw [avgZero, hi, zero_smul]
      rw [he, sub_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hst n) (by positivity))
    · change _ ≤ (d:ℝ)^(n+1) * A * t^(n+1)
      ring_nf
      exact le_rfl

private lemma shiftDerivative (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hu : ContDiff ℝ ∞ u) (x : Space d) (t : ℝ) (v : Space d) :
    t • avgAt w (fun z => fderiv ℝ u z v) x t =
      -avgAt (fun y => fderiv ℝ w y v) u x t := by
  let g := fun y : Space d => u (x + t • y)
  have hg : ContDiff ℝ ∞ g := hu.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Space d => x + t • y))
  have he (y : Space d) : fderiv ℝ g y v = t • fderiv ℝ u (x + t • y) v := by
    have ha := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_add x
    have hb := (hu.differentiable (by simp) _).hasFDerivAt.comp y ha
    rw [show fderiv ℝ g y = _ from hb.fderiv]
    simp
  have hd : Continuous (fun y => fderiv ℝ w y v) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdk : HasCompactSupport (fun y => fderiv ℝ w y v) :=
    (hk.fderiv ℝ).comp_left (g := fun L : Space d →L[ℝ] ℝ => L v) (by simp)
  have H := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := w) (g := g) (v := v)
    ((hd.smul hg.continuous).integrable_of_hasCompactSupport hdk.smul_right)
    ((hw.continuous.smul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hk.smul_right)
    ((hw.continuous.smul hg.continuous).integrable_of_hasCompactSupport hk.smul_right)
    (fun y _ => hw.differentiable (by simp) y) (fun y _ => hg.differentiable (by simp) y)
  simp only [he, smul_comm (w _) t, integral_smul] at H
  exact H

/- Move each coordinate derivative onto the smooth weight. -/
private lemma lowBound (l : List (Fin d)) (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝕜 : Type} [RCLike 𝕜] (u : Space d → 𝕜), ContDiff ℝ ∞ u →
      ∀ B : ℝ, (∀ y, ‖u y‖ ≤ B) → ∀ (x : Space d) (t : ℝ), 0 < t →
        ‖avgAt w (partialWord u l) x t‖ ≤ C * (B / t ^ l.length) := by
  induction l generalizing w with
  | nil =>
    refine ⟨∫ y, ‖w y‖, integral_nonneg fun _ => norm_nonneg _, ?_⟩
    intro 𝕜 _ u hu B hB x t ht
    simp only [partialWord, List.length_nil, pow_zero, div_one, avgAt]
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le
      ((hw.continuous.integrable_of_hasCompactSupport hk).norm.mul_const B)
      (Eventually.of_forall fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  | cons i l ih =>
    let v := coordinateVector d i
    let w' := fun y => fderiv ℝ w y v
    have hw' : ContDiff ℝ ∞ w' := (hw.fderiv_right (by simp)).clm_apply contDiff_const
    have hk' : HasCompactSupport w' := (hk.fderiv ℝ).comp_left (g := fun L : Space d →L[ℝ] ℝ => L v) (by simp)
    obtain ⟨C,hC,h⟩ := ih hw' hk'
    refine ⟨C,hC,?_⟩
    intro 𝕜 _ u hu B hB x t ht
    have he := congrArg norm (shiftDerivative hw hk (partialWord_contDiff hu l) x t v)
    rw [norm_smul, Real.norm_of_nonneg ht.le, norm_neg] at he
    apply le_of_mul_le_mul_left _ ht
    rw [partialWord, List.length_cons, he]
    refine (h u hu B hB x t ht).trans_eq ?_
    field_simp
    ring

/-- Scale-dependent pointwise estimate from the proof of AN11-D03-10. -/
theorem derivativePointwise : Expected.DerivativePointwise := by
  intro d m j hj hjm
  obtain ⟨w,hw,hk,hs,hi,hm⟩ := exists_momentKernel d m
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hw.continuous
  have hK0 := (norm_nonneg _).trans (hK 0)
  choose L hL hlow using fun a : SobolevIndex d j =>
    lowBound (a.val.sort (· ≤ ·)) hw hk
  obtain ⟨D,hD⟩ := Finite.bddAbove_range L
  let R := (d:ℝ)^(m-j) * K * volume.real (ball (0 : Space d) 1)
  let C := max 1 (max D R)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro 𝕜 _ u hu B hB β hβ x t ht
  have hb : ∀ y, ‖u y‖ ≤ B := by
    have he : (fun y => max ‖u y‖ B) = fun _ => B :=
      Measure.eq_of_ae_eq (hB.mono fun y hy => max_eq_right hy)
        (hu.continuous.norm.max continuous_const) continuous_const
    exact fun y => max_eq_right_iff.mp (congrFun he y)
  have hb0 := (norm_nonneg _).trans (hb x)
  let M := Specs.AN06.Maximal.centeredBallMaximal (topPartialSum m u) x
  by_cases hf : M = ⊤
  · change _ ≤ ENNReal.ofReal C * (_ + ENNReal.ofReal (t ^ (m-j)) * M)
    rw [hf, ENNReal.mul_top (by positivity), add_top, ENNReal.mul_top (by positivity)]
    exact le_top
  let l := β.sort (· ≤ ·)
  have hl : l.length = j := by simp [l,hβ]
  let a : SobolevIndex d j := ⟨β,hβ.le⟩
  have hlo : ‖avgAt w (partialWord u l) x t‖ ≤ C * (B / t^j) := by
    have H : ‖avgAt w (partialWord u l) x t‖ ≤ L a * (B / t^l.length) :=
      hlow a u hu B hb x t ht
    rw [hl] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      ((hD (mem_range_self a)).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))
  have herr := remainder m hu x hf hK0 (m-j) l (by omega) hw.continuous hk hK
    (fun y hy => by by_contra hn; exact hy (hs (subset_tsupport w hn)))
    (fun α h h' => hm α h (by omega)) ht
  rw [ite_eq_right (by omega), avgZero, hi, one_smul] at herr
  have hr : ‖avgAt w (partialWord u l) x t - partialWord u l x‖ ≤ C * (t^(m-j) * M.toReal) := by
    refine herr.trans ?_
    refine le_trans (b := R * (t^(m-j) * M.toReal)) ?_
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    unfold R M
    exact le_of_eq (by ring)
  have H : ‖multiPartial u β x‖ ≤ C * (B/t^j + t^(m-j) * M.toReal) := by
    rw [mul_add]
    rw [norm_sub_rev] at hr
    exact (norm_le_norm_add_norm_sub' _ (avgAt w (partialWord u l) x t)).trans (add_le_add hlo hr)
  change _ ≤ ENNReal.ofReal C * (_ + ENNReal.ofReal (t ^ (m-j)) * M)
  have he := ENNReal.ofReal_le_ofReal H
  rw [ofReal_norm, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf] at he
  exact he

end JointAnalysis.AN11
