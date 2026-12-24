import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MUni
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordNormal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Real.Pi.Bounds

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRecordNormal
open Set Function Metric Filter
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Exp (f a b D Recurs)
open Specs.YeChenExp.MRegime (StrictRecord univalenceRadius)

private theorem return_minimum (c : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ b c N = ENNReal.ofReal ‖a c j‖ := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf _ (Finset.nonempty_Icc.mpr hN)
    (fun j => ENNReal.ofReal ‖a c j‖)
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, he⟩

private theorem return_toReal_pos {c : ℂ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    0 < (b c N).toReal := by
  obtain ⟨j, hj, _, he⟩ := return_minimum c hN
  rw [he, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact norm_pos_iff.mpr (iterate_ne_zero hc hj 0)

private theorem next_record {c : ℂ} (hc : c ≠ 0) (hr : Recurs c)
    {C : ℝ} (hC : ∀ n : ℕ, 2 ≤ n → (b c (n - 1)).toReal ≤ C * (b c n).toReal)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ p, N ≤ p ∧ StrictRecord c p ∧ (b c N).toReal ≤ max 1 C * (b c p).toReal := by
  have hex : ∃ p, N ≤ p ∧ ENNReal.ofReal ‖a c p‖ < b c (N - 1) := by
    obtain ⟨n, hn⟩ := (hr.eventually_lt_const (b_pos hc (N - 1))).exists
    obtain ⟨j, hj, hjlt⟩ := Finset.inf_lt_iff.mp hn
    have hj1 := (Finset.mem_Icc.mp hj).1
    refine ⟨j, ?_, hjlt⟩
    by_contra! hjN
    have hle : b c (N - 1) ≤ ENNReal.ofReal ‖a c j‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    exact hle.not_gt hjlt
  classical
  let p := Nat.find hex
  obtain ⟨hNp, hplt⟩ := Nat.find_spec hex
  have hprev : b c (N - 1) ≤ b c (p - 1) := by
    apply Finset.le_inf
    intro j hj
    obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
    by_cases hjN : N ≤ j
    · exact le_of_not_gt (fun hh => Nat.find_min hex (show j < p by omega) ⟨hjN, hh⟩)
    · exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
  refine ⟨p, hNp, ⟨hN.trans hNp, hplt.trans_le hprev⟩, ?_⟩
  by_cases hep : p = N
  · rw [hep]
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (le_max_left _ _)
  · have hp2 : 2 ≤ p := by omega
    have hstep : b c N ≤ b c (N - 1) := by
      apply Finset.le_inf
      intro j hj
      obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
      exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    obtain ⟨j, hj1, hjp, hj⟩ := return_minimum c (show 1 ≤ p - 1 by omega)
    have ht : b c (p - 1) ≠ ⊤ := by rw [hj]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono ht (hstep.trans hprev)).trans
      ((hC p hp2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))

private theorem iterate_analytic (c : ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ ((f c)^[n]) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact ((analyticAt_const (v := c)).mul analyticAt_cexp).comp ih

/-- A small normalized exponential determines the branch of the logarithm
that is zero at the center. -/
private theorem displacement_of_exp_close {d : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z, AnalyticAt ℂ d z) (hzero : d 0 = 0)
    (hclose : ∀ z ∈ ball 0 r, ‖Complex.exp (d z) - 1‖ < 1 / 2) :
    ∀ z ∈ ball 0 (r / 2), ‖d z‖ ≤ Real.log 2 := by
  let g := fun z => Complex.exp (d z)
  have hg : ∀ z, AnalyticAt ℂ g z := fun z => analyticAt_cexp.comp (hd z)
  have hg0 : g 0 = 1 := by simp [g, hzero]
  have hlog : AnalyticOnNhd ℂ (fun z => Complex.log (g z)) (ball 0 r) := by
    intro z hz
    apply (hg z).clog
    simpa [g, add_comm (1 : ℂ)] using Complex.mem_slitPlane_of_norm_lt_one
      ((hclose z hz).trans (by norm_num))
  have hlocal : (fun z => Complex.log (g z)) =ᶠ[𝓝 0] d := by
    have hcont : ContinuousAt (fun z => (d z).im) 0 :=
      Complex.continuous_im.continuousAt.comp (hd 0).continuousAt
    have hsmall : ∀ᶠ z in 𝓝 0, (d z).im ∈ Ioo (-Real.pi) Real.pi := by
      apply hcont (Ioo_mem_nhds ?_ ?_)
      · simpa [hzero] using Real.pi_pos
      · simpa [hzero] using Real.pi_pos
    exact hsmall.mono fun z hz => Complex.log_exp hz.1 hz.2.le
  have heq := hlog.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hd z)
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hlocal
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hz
  have hm : MapsTo g (ball 0 r) (closedBall (g 0) (1 / 2)) := by
    intro w hw
    rw [mem_closedBall, hg0, dist_eq_norm_sub]
    exact (hclose w hw).le
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z _ => (hg z).differentiableAt.differentiableWithinAt) hm hz'
  rw [hg0, dist_eq_norm_sub, dist_zero_right] at hs
  have hs' : ‖g z - 1‖ ≤ 1 / 4 := by
    apply hs.trans
    have hn := mem_ball_zero_iff.mp hz
    calc
      _ ≤ (1 / 2 : ℝ) / r * (r / 2) := mul_le_mul_of_nonneg_left hn.le (by positivity)
      _ = 1 / 4 := by
        field_simp
        norm_num
  rw [← heq hz']
  have hbound := Complex.norm_log_one_add_half_le_self (hs'.trans (by norm_num))
  rw [add_sub_cancel] at hbound
  have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem prefix_univalent (c : ℂ) (hc : c ≠ 0) {r : ℝ} {N : ℕ}
    (hdisp : ∀ j < N, ∀ z ∈ ball (0 : ℂ) r, ‖(f c)^[j] z - a c j‖ ≤ Real.log 2) :
    Specs.YeChenExp.Base.UnivalentOn (ball (0 : ℂ) r) ((f c)^[N]) := by
  refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c N z).differentiableAt⟩, ?_⟩
  induction N with
  | zero => exact injOn_id _
  | succ N ih =>
    intro x hx y hy he
    rw [iterate_succ_apply', iterate_succ_apply'] at he
    apply ih (fun j hj => hdisp j (by omega)) hx hy
    have him {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
        -Real.pi < ((f c)^[N] z - a c N).im ∧ ((f c)^[N] z - a c N).im ≤ Real.pi := by
      have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      have ha := (Complex.abs_im_le_norm _).trans (hdisp N (by omega) z hz)
      have hp := Real.pi_gt_three
      exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
    have h : Complex.exp ((f c)^[N] x) = Complex.exp ((f c)^[N] y) :=
      mul_left_cancel₀ hc he
    have he' : Complex.exp ((f c)^[N] x - a c N) =
        Complex.exp ((f c)^[N] y - a c N) := by rw [Complex.exp_sub, Complex.exp_sub, h]
    exact sub_left_inj.mp (Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (him hx).1 (him hx).2 (him hy).1 (him hy).2 he')


/-- On a disk where the full iterate is univalent, its minimizing prefix
is univalent and omits zero. The quarter theorem bounds the derivative at
zero, and the two-point estimate turns this into a trapping contradiction
if the disk is too large. -/
private theorem upper_univalence_radius {c : ℂ} (hc : c ≠ 0)
    (hrep : ∀ n z, Specs.YeChenExp.Exp.PeriodicPoint c n z → Specs.YeChenExp.Exp.Repelling c n z) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
      univalenceRadius ((f c)^[N]) ≤ ENNReal.ofReal (A * (b c N).toReal) := by
  obtain ⟨_, K, _, hK, hKoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let A := max 4 (8 * K)
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  intro N hN
  obtain ⟨j, hj, hjN, hmin⟩ := return_minimum c hN
  let s := (b c N).toReal
  have hs : 0 < s := return_toReal_pos hc hN
  have ha : ‖a c j‖ = s := by
    dsimp [s]
    rw [hmin, ENNReal.toReal_ofReal (norm_nonneg _)]
  apply sSup_le
  rintro _ ⟨R, hR, rfl, huni⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlarge
  let F := (f c)^[j]
  have hu : Specs.YeChenExp.Base.UnivalentOn (ball 0 R) F := by
    refine ⟨⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c j z).differentiableAt⟩, ?_⟩
    intro x hx y hy he
    apply huni.2 hx hy
    have htime : N = (N - j) + j := by omega
    rw [htime, iterate_add_apply, iterate_add_apply]
    exact congrArg ((f c)^[N - j]) he
  have hquarter := quarter F 0 R hR hu
  have hnot : (0 : ℂ) ∉ ball (F 0) (R * ‖deriv F 0‖ / 4) := by
    intro h
    obtain ⟨w, _, he⟩ := hquarter h
    exact iterate_ne_zero hc hj w he
  rw [mem_ball, dist_zero_left, show F 0 = a c j from rfl, ha, not_lt] at hnot
  have hder : R * ‖deriv F 0‖ ≤ 4 * s := by linarith
  have h4 : 4 * s < R :=
    (mul_le_mul_of_nonneg_right (le_max_left 4 (8 * K)) hs.le).trans_lt hlarge
  have h8 : 8 * K * s < R :=
    (mul_le_mul_of_nonneg_right (le_max_right 4 (8 * K)) hs.le).trans_lt hlarge
  have htrap : MapsTo F (closedBall 0 (2 * s)) (ball 0 (2 * s)) := by
    intro z hz
    have hn : ‖z‖ ≤ 2 * s := mem_closedBall_zero_iff.mp hz
    have hdiff : ‖F z - F 0‖ < s := by
      by_cases hz0 : z = 0
      · simpa [hz0] using hs
      have hsmall : z ∈ closedBall (0 : ℂ) ((1 / 2) * R) :=
        mem_closedBall_zero_iff.mpr (by linarith)
      have hq := ((hKoebe F 0 R hR hu 0 (mem_closedBall_self (by positivity)) z hsmall).2
        (Ne.symm hz0)).2
      rw [norm_div, sub_zero] at hq
      have hb := (div_le_iff₀ (norm_pos_iff.mpr hz0)).mp hq
      apply lt_of_mul_lt_mul_right _ hR.le
      calc
        ‖F z - F 0‖ * R ≤ (K * ‖deriv F 0‖ * ‖z‖) * R :=
          mul_le_mul_of_nonneg_right hb hR.le
        _ = (K * ‖z‖) * (R * ‖deriv F 0‖) := by ring
        _ ≤ (K * (2 * s)) * (4 * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn hK.le) hder (by positivity) (by positivity)
        _ = (8 * K * s) * s := by ring
        _ < s * R := by simpa only [mul_comm s R] using mul_lt_mul_of_pos_right h8 hs
    apply mem_ball_zero_iff.mpr
    calc
      ‖F z‖ ≤ ‖F z - F 0‖ + ‖F 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F z - F 0) (F 0)
      _ < 2 * s := by
        change ‖F z - F 0‖ + ‖a c j‖ < 2 * s
        rw [ha]
        linarith
  let param : Specs.YeChenExp.Exp.Parameter := ⟨c, hc⟩
  have hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic param :=
    not_hyperbolic_of_all_repelling hrep
  exact no_trapping_closedBall hnh hj (by positivity : 0 < 2 * s) htrap

theorem return_univalence_conditional
    (adjacent : Specs.YeChenExp.MAdjacent.adjacent_return_bound_type)
    (record : Specs.YeChenExp.MRecordNormal.record_normal_type) :
    Specs.YeChenExp.MUni.return_univalence_type := by
  intro c μ hreg
  have hc := hreg.1.1
  obtain ⟨B, _, hB⟩ := adjacent c μ hreg
  obtain ⟨δ, η, hδ, _, hη, _, hrecord⟩ := record c μ hreg
  obtain ⟨A, hA, hupper⟩ := upper_univalence_radius hc hreg.1.2.2.1
  have hmax : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let κ := (δ * η / 2) / max 1 B
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let C := max A (Real.log 2 / κ)
  refine ⟨κ, C, hκ, hA.trans_le (le_max_left _ _), ?_⟩
  intro N hN
  let s := (b c N).toReal
  have hs : 0 < s := return_toReal_pos hc hN
  obtain ⟨p, hNp, hp, hratio⟩ := next_record hc hreg.2 hB hN
  let R := δ * (b c p).toReal
  have hR : 0 < R := mul_pos hδ (return_toReal_pos hc hp.1)
  have hscale : κ * s ≤ (R * η) / 2 := by
    calc
      κ * s = (δ * η / 2) * (s / max 1 B) := by dsimp [κ]; ring
      _ ≤ (δ * η / 2) * (b c p).toReal :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hmax).mpr (by simpa [mul_comm] using hratio))
          (by positivity)
      _ = R * η / 2 := by dsimp [R]; ring
  have hdisp : ∀ j < N, ∀ z ∈ ball (0 : ℂ) (κ * s), ‖(f c)^[j] z - a c j‖ ≤ Real.log 2 := by
    intro j hj z hz
    let d := fun w => (f c)^[j] w - a c j
    have hclose : ∀ w ∈ ball (0 : ℂ) (R * η), ‖Complex.exp (d w) - 1‖ < 1 / 2 := by
      intro w hw
      let v : ℂ := w / (R : ℂ)
      have hRn : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hv : v ∈ ball (0 : ℂ) η := by
        rw [mem_ball_zero_iff, show v = w / (R : ℂ) from rfl,
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        exact (div_lt_iff₀ hR).mpr (by simpa [mul_comm] using mem_ball_zero_iff.mp hw)
      have hn := hrecord p hp (j + 1) (by omega) (by omega) v hv
      have hv' : (R : ℂ) * v = w := by dsimp [v]; field_simp
      change ‖(f c)^[j + 1] ((R : ℂ) * v) / a c (j + 1) - 1‖ < 1 / 2 at hn
      rw [hv'] at hn
      have he : (f c)^[j + 1] w / a c (j + 1) = Complex.exp (d w) := by
        change (f c)^[j + 1] w / (f c)^[j + 1] 0 = _
        rw [iterate_succ_apply', iterate_succ_apply']
        change (c * Complex.exp ((f c)^[j] w)) / (c * Complex.exp ((f c)^[j] 0)) =
          Complex.exp ((f c)^[j] w - (f c)^[j] 0)
        rw [Complex.exp_sub, mul_div_mul_left _ _ hc]
      rwa [he] at hn
    exact displacement_of_exp_close (mul_pos hR hη)
      (fun w => (iterate_analytic c j w).sub analyticAt_const) (sub_self _)
      hclose z (ball_subset_ball hscale hz)
  have huni := prefix_univalent c hc hdisp
  have hr : 0 < κ * s := mul_pos hκ hs
  refine ⟨hdisp, huni, le_sSup ⟨κ * s, hr, rfl, huni⟩,
    (hupper N hN).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)), ?_⟩
  intro j hj
  have hmaps : MapsTo ((f c)^[j]) (ball (0 : ℂ) (κ * s))
      (closedBall (a c j) (Real.log 2)) := fun z hz =>
    mem_closedBall_iff_norm.mpr (hdisp j hj z hz)
  have hd := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z _ => (hasDerivAt_iterate c j z).differentiableAt.differentiableWithinAt) hmaps hr
  have hmul : ‖D c j‖ * (κ * s) ≤ Real.log 2 := (le_div_iff₀ hr).mp hd
  apply le_trans _ (le_max_right A _)
  apply (le_div_iff₀ hκ).mpr
  calc
    s * ‖D c j‖ * κ = ‖D c j‖ * (κ * s) := by ring
    _ ≤ Real.log 2 := hmul

end YeChenExp

theorem _root_.«YeChenExp».«return_univalence» : _root_.«Specs».«YeChenExp».«MUni».«return_univalence_type» :=
  @_root_.«YeChenExp».«return_univalence_conditional» (@_root_.«YeChenExp».«adjacent_return_bound») (@_root_.«YeChenExp».«record_normal»)
