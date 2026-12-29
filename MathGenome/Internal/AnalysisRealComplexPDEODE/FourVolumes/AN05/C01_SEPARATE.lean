import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BairePatch
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_LOG_GROWTH
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_SEPARATE
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Metric Filter Topology Complex Real Set
namespace FourVolumes.AN05
namespace Hartogs
variable {m : ℕ}

lemma logBound {b : ℕ → Cn m → ℂ} {j : ℕ} (hj : 0 < j) (w : Cn m)
    {q : ℝ} (hq : 0 < q) :
    normalizedLog b j w ≤ (Real.log q : EReal) ↔ ‖b j w‖ ≤ q ^ j := by
  have h : (0 : ℝ) < j := by exact_mod_cast hj
  unfold normalizedLog
  by_cases hz : b j w = 0
  · simp [hz, EReal.coe_mul_bot_of_pos (inv_pos.mpr h), (pow_pos hq j).le]
  rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hz), ← EReal.coe_mul,
    EReal.coe_le_coe_iff, inv_mul_le_iff₀ h, ← Real.log_pow,
    Real.log_le_log_iff (norm_pos_iff.mpr hz) (pow_pos hq j)]

lemma growth {W K : Set (Cn m)} {b : ℕ → Cn m → ℂ} (ho : IsOpen W)
    (hc : IsCompact K) (hs : K ⊆ W) (hb : ∀ j, HolomorphicOn (b j) W)
    {A : ℝ} (ha : 0 < A) (hbound : ∀ w ∈ W, ∀ j : ℕ, 0 < j → ‖b j w‖ ≤ A^j)
    (ht : ∀ w ∈ W, Tendsto (fun j => b j w) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ w ∈ K, ‖b j w‖ ≤ (6/5 : ℝ)^j := by
  have h := uniformLogGrowth (b := b) (c := Real.log 1) ho (fun j _ => hb j)
    (fun w hw => ⟨Real.log A, (ho.eventually_mem hw).mono fun y hy j hj =>
      (logBound hj y ha).mpr (hbound y hy j hj)⟩)
    (fun w hw => by
      refine limsup_le_of_le (h := ?_)
      filter_upwards [eventually_gt_atTop 0, (ht w hw).norm.eventually
        (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with j hj hj'
      exact (logBound hj w one_pos).mpr (by simpa using hj'.le)) K hc hs
  have lt := h.trans_lt (EReal.coe_lt_coe_iff.mpr
    (Real.log_lt_log one_pos (show (1 : ℝ) < 6/5 by norm_num)))
  filter_upwards [eventually_lt_of_limsup_lt lt, eventually_gt_atTop 0] with j hj hj' w hw
  exact (logBound hj' w (by norm_num : (0 : ℝ) < 6/5)).mp
    ((le_iSup₂ (f := fun w (_ : w ∈ K) => normalizedLog b j w) w hw).trans hj.le)

/-- The degree j Taylor term evaluated at the scalar displacement t. -/
def coeff (f : Cn (m+1) → ℂ) (p : ℂ) (r t : ℝ) (j : ℕ) (w : Cn m) :=
  cauchyPowerSeries (fun z => f (Fin.cons z w)) p r j (fun _ => (t : ℂ))

lemma coeffHolo {f : Cn (m+1) → ℂ} {p : ℂ} {r t ε : ℝ} {W : Set (Cn m)}
    (ho : IsOpen W) (hr : 0 < r) (he : r < ε)
    (hf : HolomorphicOn f {x | x 0 ∈ ball p ε ∧ Fin.tail x ∈ W}) (j : ℕ) :
    HolomorphicOn (coeff f p r t j) W := by
  let V := W ×ˢ (ball p ε \ {p})
  have hv : IsOpen V := ho.prod (isOpen_ball.sdiff isClosed_singleton)
  have hs : W ×ˢ sphere p r ⊆ V := by
    intro x hx
    exact ⟨hx.1, sphere_subset_ball he hx.2, dist_pos.mp (hr.trans_eq (mem_sphere.mp hx.2).symm)⟩
  let g (x : Cn m × ℂ) : Cn (m+1) := Fin.cons x.2 x.1
  have dg : Differentiable ℂ g := by
    apply differentiable_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa [g] using (differentiable_snd : Differentiable ℂ (Prod.snd : Cn m × ℂ → ℂ))
    | succ i =>
      simpa [g, Function.comp_def] using (differentiable_apply i : Differentiable ℂ (fun x : Cn m => x i)).comp (differentiable_fst : Differentiable ℂ (Prod.fst : Cn m × ℂ → Cn m))
  have df := (powerDifferentiable hf).comp dg.differentiableOn
    (show MapsTo g V _ from fun x hx => by simpa only [g, Fin.cons_zero, Fin.tail_cons, Set.mem_setOf_eq] using And.intro hx.2.1 hx.1)
  let F (x : Cn m × ℂ) := ((t : ℂ) / (x.2 - p)) ^ j * ((x.2 - p)⁻¹ * f (g x))
  have dF : DifferentiableOn ℂ F V := by
    have d := (differentiable_snd (𝕜 := ℂ) (E := Cn m) (F := ℂ)).differentiableOn
      (s := V) |>.sub (differentiableOn_const p)
    have hn : ∀ x ∈ V, x.2 - p ≠ 0 := fun _ hx => sub_ne_zero.mpr hx.2.2
    simp only [F, div_eq_mul_inv]
    exact (((differentiableOn_const (t : ℂ)).mul (d.inv hn)).pow j).mul ((d.inv hn).mul df)
  apply (holomorphicIff ho).mpr
  unfold coeff
  simp only [coeff, cauchyPowerSeries_apply, smul_eq_mul]
  exact (differentiableOn_const (2 * π * I : ℂ)⁻¹).mul (paramCircle ho hv hr hs dF).1

lemma coeffBound {f : Cn (m+1) → ℂ} {p : ℂ} {r t k : ℝ} {w : Cn m}
    (hr : 0 < r) (ht : 0 < t)
    (hk : ∀ z ∈ sphere p r, ‖f (Fin.cons z w)‖ ≤ k) (j : ℕ) :
    ‖coeff f p r t j w‖ ≤ (t/r)^j * k := by
  rw [coeff, cauchyPowerSeries_apply]
  have eq : (t/r)^j * k = r * ((t/r)^j * (r⁻¹ * k)) := by field_simp
  rw [eq]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
  intro z hz
  rw [norm_smul, norm_smul, norm_pow, norm_div, norm_inv, ← dist_eq_norm,
    mem_sphere.mp hz, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk z hz) (by positivity))
    (by positivity)

/-- Uniqueness identifies the coefficients on the small integration circle with
the series valid throughout the larger disc. -/
lemma expansion {f : Cn (m+1) → ℂ} {p : ℂ} {r R t : ℝ} {w : Cn m}
    (hr : 0 < r) (hle : r ≤ R)
    (hf : DifferentiableOn ℂ (fun z : ℂ => f (Fin.cons z w)) (closedBall p R))
    (u : ℂ) (hu : ‖u * t‖ < R) :
    HasSum (fun j => u ^ j * coeff f p r t j w) (f (Fin.cons (p + u * t) w)) := by
  have hR := hr.trans_le hle
  let R₁ : NNReal := ⟨R,hR.le⟩
  let r₁ : NNReal := ⟨r,hr.le⟩
  have big := hf.hasFPowerSeriesOnBall (R := R₁) hR
  have small := (hf.mono (closedBall_subset_closedBall hle)).hasFPowerSeriesOnBall
    (R := r₁) hr
  have h := big.hasSum (y := u * t) (by rw [Metric.eball_coe, mem_ball, dist_zero_right]; exact hu)
  rw [← small.hasFPowerSeriesAt.eq_formalMultilinearSeries big.hasFPowerSeriesAt] at h
  simpa only [show (r₁ : ℝ) = r from rfl, coeff, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_const, smul_eq_mul, mul_pow, mul_assoc] using h

lemma majorant {K : Set (Cn m)} {b : ℕ → Cn m → ℂ} {a k : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (hb : ∀ w ∈ K, ∀ j, ‖b j w‖ ≤ a^j * k)
    (hg : ∀ᶠ j in atTop, ∀ w ∈ K, ‖b j w‖ ≤ (6/5 : ℝ)^j) :
    ∃ M : ℝ, ∀ w ∈ K, ∀ u : ℂ, ‖u‖ ≤ 3/4 → ∀ y : ℂ,
      HasSum (fun j => u^j * b j w) y → ‖y‖ ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  let g (j : ℕ) := if j < N then a^j * k else 0
  have sg : Summable g := summable_of_ne_finset_zero (s := Finset.range N)
    (fun j hj => by simp [g, Finset.mem_range.mpr.mt hj])
  have sp := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4 * (6/5))
    (by norm_num)
  refine ⟨_, fun w hw u hu y hy => hy.norm_le_of_bounded (sg.add sp).hasSum ?_⟩
  intro j
  rw [norm_mul, norm_pow]
  by_cases h : j < N
  · apply le_add_of_le_of_nonneg _ (by positivity)
    simp only [g, if_pos h]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (hu.trans (by norm_num)))).trans (hb w hw j)
  · simp only [g, if_neg h, zero_add, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) (hN j (le_of_not_gt h) w hw)
      (norm_nonneg _) (by positivity)

lemma patchBound {f : Cn (m+1) → ℂ} {p : ℂ} {δ : ℝ} {W K : Set (Cn m)}
    (hd : 0 < δ) (ho : IsOpen W) (hc : IsCompact K) (hs : K ⊆ W)
    (hz : ∀ w ∈ W, DifferentiableOn ℂ (fun z : ℂ => f (Fin.cons z w))
      (closedBall p (3*δ)))
    {ε : ℝ} (he : 0 < ε) {k : ℕ}
    (hk : ∀ z ∈ ball p ε, ∀ w ∈ closure W, ‖f (Fin.cons z w)‖ ≤ (k : ℝ))
    (hf : HolomorphicOn f {x | x 0 ∈ ball p ε ∧ Fin.tail x ∈ W}) :
    ∃ M : ℝ, ∀ w ∈ K, ∀ z ∈ ball p (3*δ/2), ‖f (Fin.cons z w)‖ ≤ M := by
  let r := min δ (ε/2)
  have hr : 0 < r := lt_min hd (by linarith)
  have hre : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have hle : r ≤ 3*δ := (min_le_left _ _).trans (by linarith)
  -- With this scaling the terms tend to zero pointwise. The compact growth
  -- bound gives a factor 6/5, offset by the displacement ratio at most 3/4.
  let t := 2*δ
  have ht : 0 < t := by unfold t; positivity
  let b := coeff f p r t
  have bd (w) (hw : w ∈ W) (j : ℕ) : ‖b j w‖ ≤ (t/r)^j * k :=
    coeffBound hr ht (fun z h => hk z (sphere_subset_ball hre h) w (subset_closure hw)) j
  have bt (w) (hw : w ∈ W) : Tendsto (fun j => b j w) atTop (𝓝 0) := by
    have h := expansion (t := t) hr hle (hz w hw) 1 (by
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]; unfold t; linarith)
    simpa only [one_pow, one_mul, b] using h.summable.tendsto_atTop_zero
  have bg := growth (b := b) ho hc hs (coeffHolo ho hr hre hf)
    (A := t/r * (k+1)) (by positivity) (by
      intro w hw j hj
      rw [mul_pow]
      apply (bd w hw j).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_self_pow₀ (by simp) hj.ne')) bt
  obtain ⟨M, hM⟩ := majorant (a := t/r) (k := k) (by positivity) (by positivity)
    (fun w hw => bd w (hs hw)) bg
  refine ⟨M, fun w hw z h => ?_⟩
  rw [mem_ball, dist_eq_norm] at h
  let u := (z-p)/(t : ℂ)
  have hu : u * t = z-p := div_mul_cancel₀ _ (by exact_mod_cast ht.ne')
  have hu' : ‖u‖ ≤ 3/4 := by
    unfold u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le,
      div_le_iff₀ ht]
    unfold t
    linarith
  apply hM w hw u hu'
  have e := expansion hr hle (hz w (hs hw)) u (t := t) (by rw [hu]; linarith)
  rw [hu, add_sub_cancel] at e
  exact e

end Hartogs

theorem hartogsSeparate : ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ},
    SeparatelyHolomorphicOn f U → HolomorphicOn f U := by
  intro n
  induction n with
  | zero =>
    intro U f hf
    apply holomorphicOfBoundedSeparate _ hf
    intro x _
    exact ⟨‖f x‖, Eventually.of_forall fun y => by rw [Subsingleton.elim y x]⟩
  | succ m ih =>
    intro U f hf
    apply holomorphicOfBoundedSeparate _ hf
    intro x hx
    obtain ⟨D, hD, hU⟩ := Metric.isOpen_iff.mp hf.1 x hx
    let δ := D/4
    have hd : 0 < δ := by unfold δ; positivity
    let W₁ := ball (Fin.tail x) D
    let W := ball (Fin.tail x) (D/2)
    let K := closedBall (Fin.tail x) (D/4)
    have hs : closure W ⊆ W₁ :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
    have incl (z : ℂ) (hz : z ∈ ball (x 0) (4*δ)) (w : Cn m) (hw : w ∈ W₁) :
        Fin.cons z w ∈ U := by
      apply hU
      apply (dist_pi_lt_iff hD).mpr
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact (mem_ball.mp hz).trans_le (by unfold δ; linarith)
      | succ i =>
        rw [Fin.cons_succ]
        exact (dist_pi_lt_iff hD).mp (mem_ball.mp hw) i
    have hz (w : Cn m) (hw : w ∈ W₁) :
        DifferentiableOn ℂ (fun z : ℂ => f (Fin.cons z w)) (ball (x 0) (4*δ)) := by
      intro z h
      have a := hf.2 _ (incl z h w hw) 0
      simp only [Fin.cons_zero, Fin.update_cons_zero] at a
      exact a.differentiableWithinAt
    have hw (z : ℂ) (h : z ∈ ball (x 0) (4*δ)) :
        HolomorphicOn (fun w : Cn m => f (Fin.cons z w)) W₁ := by
      apply ih
      refine ⟨isOpen_ball, ?_⟩
      intro w hw i
      simpa only [Fin.cons_succ, Fin.cons_update] using (hf.2 _ (incl z h w hw) i.succ)
    obtain ⟨p, hp, ε, he, _, ⟨k, hk⟩, hpatch⟩ :=
      bairePatch (W := W) (W₁ := W₁) (f := f) hd isOpen_ball isOpen_ball
        (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall) hs hz hw
    have hsub : closedBall p (3*δ) ⊆ ball (x 0) (4*δ) := by
      intro z h
      exact (dist_triangle z p (x 0)).trans_lt (by
        have := mem_closedBall.mp h
        have := mem_ball.mp hp
        linarith)
    obtain ⟨M, hM⟩ := Hartogs.patchBound (K := K) hd isOpen_ball
      (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))
      (fun w h => (hz w (hs (subset_closure h))).mono hsub) he hk hpatch
    have h₀ : x 0 ∈ ball p (3*δ/2) := by
      rw [mem_ball, dist_comm]
      linarith [mem_ball.mp hp]
    have ct : Continuous (fun y : Cn (m+1) => Fin.tail y) :=
      continuous_pi fun i => continuous_apply i.succ
    refine ⟨M, ?_⟩
    have c₀ : Continuous (fun y : Cn (m+1) => y 0) := continuous_apply 0
    filter_upwards [c₀.continuousAt (x := x) (isOpen_ball.mem_nhds h₀),
      ct.continuousAt (x := x) (closedBall_mem_nhds (Fin.tail x) hd)] with y hy ht
    simpa only [Fin.cons_self_tail] using hM (Fin.tail y) ht (y 0) hy

end FourVolumes.AN05
