import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtExtendShort
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarliest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.Analysis.Complex.HasPrimitives
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter Metric
open scoped Topology
open DiskSpec (S disk)
open RtOppDataSpec RtExtendShortSpec

open private rect_antitone rect_move rect_open rect_convex iterate_add_apply
  coord_return_holomorphic opposite_chart_univalent rat_prefix_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarliest
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem secant_error {K r : ℝ} {F : ℂ → ℂ} {z w : ℂ}
    (h : z ≠ w → ‖((F z - F w) / (z - w)) / deriv F w - 1‖ ≤ K * (‖z - w‖ / r))
    (hd : deriv F w ≠ 0) :
    ‖F z - F w - deriv F w * (z - w)‖ ≤ K * (‖z - w‖ / r) * (‖deriv F w‖ * ‖z - w‖) := by
  by_cases he : z = w
  · simp [he]
  have hz : z - w ≠ 0 := sub_ne_zero.mpr he
  have hEq : F z - F w - deriv F w * (z - w) =
      (((F z - F w) / (z - w)) / deriv F w - 1) * (deriv F w * (z - w)) := by
    field_simp
  rw [hEq, norm_mul, norm_mul (deriv F w)]
  exact mul_le_mul_of_nonneg_right (h he) (by positivity)

private theorem quotient_derivative_error {x y : ℂ} {E : ℝ}
    (hy : y ≠ 0) (h : ‖x / y - 1‖ ≤ E) :
    ‖x - y‖ ≤ E * ‖y‖ := by
  calc
    ‖x - y‖ = ‖(x / y - 1) * y‖ := by congr 1; field_simp
    _ ≤ _ := by rw [norm_mul]; gcongr

/-- A shared short secant controls the change of parameter between two
univalent disk charts. -/
private theorem local_secant_transition
    {K : ℝ} (hK : 0 < K)
    (hKoebe : ∀ (F : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R →
      DiskSpec.UnivalentOn (disk c R) F →
      ∀ z ∈ closedBall c (R / 2), ∀ w ∈ closedBall c (R / 2),
        ‖deriv F z / deriv F w - 1‖ ≤ K * (‖z - w‖ / R) ∧
        (z ≠ w → ‖((F z - F w) / (z - w)) / deriv F w - 1‖ ≤ K * (‖z - w‖ / R)))
    {P F : ℂ → ℂ} {z v t : ℂ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hsize : 100 * a ≤ r / 2) (hsmall : K * (a / r) ≤ 1 / 4)
    (hP : DiskSpec.UnivalentOn (disk v r) P)
    (hF : DiskSpec.UnivalentOn (disk z r) F)
    (ht : ‖t‖ = a) (hbase : F z = P v) (hstep : F (z + t) = P (v + t)) :
    ∀ w ∈ ball z (4 * a), ∃ y ∈ ball v (100 * a),
      F w = P y ∧ ‖y - w - (v - z)‖ ≤ (10100 * K) * a ^ 2 / r := by
  have hz : z ∈ closedBall z (r / 2) := mem_closedBall_self (by positivity)
  have hv : v ∈ closedBall v (r / 2) := mem_closedBall_self (by positivity)
  have hzt : z + t ∈ closedBall z (r / 2) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ht]; linarith
  have hvt : v + t ∈ closedBall v (r / 2) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ht]; linarith
  have hnz := univalent_deriv_ne hr hF (mem_ball_self hr)
  have hnv := univalent_deriv_ne hr hP (mem_ball_self hr)
  have ht₀ : t ≠ 0 := by intro h; rw [h, norm_zero] at ht; linarith
  let L := (F (z + t) - F z) / t
  have hL₁ : ‖L - deriv F z‖ ≤ K * (a / r) * ‖deriv F z‖ := by
    apply quotient_derivative_error hnz
    simpa [L, ht] using (hKoebe F z r hr hF _ hzt _ hz).2 (by simpa using ht₀)
  have hL₂ : ‖L - deriv P v‖ ≤ K * (a / r) * ‖deriv P v‖ := by
    apply quotient_derivative_error hnv
    simpa [L, hbase, hstep, ht] using (hKoebe P v r hr hP _ hvt _ hv).2 (by simpa using ht₀)
  have hdiff : ‖deriv F z - deriv P v‖ ≤ K * (a / r) * (‖deriv F z‖ + ‖deriv P v‖) := by
    calc
      _ ≤ ‖deriv F z - L‖ + ‖L - deriv P v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [norm_sub_rev (deriv F z), mul_add]; gcongr
  have hder : ‖deriv F z‖ ≤ 3 * ‖deriv P v‖ := by
    have h₁ := norm_le_norm_sub_add (deriv F z) (deriv P v)
    have h₂ := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ ‖deriv F z‖ + ‖deriv P v‖)
    linarith [norm_nonneg (deriv P v)]
  have hdiff' : ‖deriv F z - deriv P v‖ ≤ 4 * K * (a / r) * ‖deriv P v‖ := by
    calc
      _ ≤ K * (a / r) * (4 * ‖deriv P v‖) := hdiff.trans (by gcongr; linarith)
      _ = _ := by ring
  intro w hw
  have hw' : ‖w - z‖ < 4 * a := by simpa [mem_ball, dist_eq_norm] using hw
  have hwc : w ∈ closedBall z (r / 2) := by rw [mem_closedBall, dist_eq_norm]; linarith
  have hquadF := secant_error (hKoebe F z r hr hF w hwc z hz).2 hnz
  have hquadF' : ‖F w - F z - deriv F z * (w - z)‖ ≤
      (16 * K * (a / r) * a) * ‖deriv F z‖ := by
    refine hquadF.trans ?_
    calc
      _ ≤ K * (4 * a / r) * (‖deriv F z‖ * (4 * a)) := by gcongr
      _ = _ := by ring
  have hquadF'' : ‖F w - F z - deriv F z * (w - z)‖ ≤
      4 * a * ‖deriv F z‖ := by
    refine hquadF'.trans ?_
    have hh := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 16 * a * ‖deriv F z‖)
    linarith
  have hball : F w ∈ disk (P v) (100 * a * ‖deriv P v‖ / 4) := by
    change dist (F w) (P v) < _
    rw [dist_eq_norm, ← hbase]
    have hh := norm_le_norm_sub_add (F w - F z) (deriv F z * (w - z))
    rw [norm_mul] at hh
    have hb := mul_le_mul_of_nonneg_left hw'.le (norm_nonneg (deriv F z))
    have hc := mul_le_mul_of_nonneg_left hder (by positivity : 0 ≤ 8 * a)
    have hd : 0 < a * ‖deriv P v‖ := mul_pos ha (norm_pos_iff.mpr hnv)
    linarith
  have hPu : DiskSpec.UnivalentOn (disk v (100 * a)) P :=
    ⟨⟨isOpen_ball, fun x hx => hP.1.2 x (ball_subset_ball (by linarith) hx)⟩,
      hP.2.mono (ball_subset_ball (by linarith))⟩
  obtain ⟨y, hy, he⟩ := quarter P v (100 * a) (by positivity) hPu hball
  have hy' : ‖y - v‖ < 100 * a := by
    change dist y v < _ at hy
    rwa [dist_eq_norm] at hy
  have hyc : y ∈ closedBall v (r / 2) := by rw [mem_closedBall, dist_eq_norm]; linarith
  have hquadP := secant_error (hKoebe P v r hr hP y hyc v hv).2 hnv
  have hquadP' : ‖P y - P v - deriv P v * (y - v)‖ ≤
      (10000 * K * (a / r) * a) * ‖deriv P v‖ := by
    refine hquadP.trans ?_
    calc
      _ ≤ K * (100 * a / r) * (‖deriv P v‖ * (100 * a)) := by gcongr
      _ = _ := by ring
  refine ⟨y, hy, he.symm, ?_⟩
  have heq : deriv P v * (y - w - (v - z)) =
      (F w - F z - deriv F z * (w - z)) -
      (P y - P v - deriv P v * (y - v)) +
      (deriv F z - deriv P v) * (w - z) := by rw [he, hbase]; ring
  have H₁ := mul_le_mul_of_nonneg_left hder (by positivity : 0 ≤ 16 * K * (a / r) * a)
  have H₂ : ‖deriv F z - deriv P v‖ * ‖w - z‖ ≤
      (4 * K * (a / r) * ‖deriv P v‖) * (4 * a) := by gcongr
  have H := norm_add_le ((F w - F z - deriv F z * (w - z)) -
      (P y - P v - deriv P v * (y - v))) ((deriv F z - deriv P v) * (w - z))
  rw [← heq, norm_mul, norm_mul (deriv F z - deriv P v)] at H
  have H' := norm_sub_le (F w - F z - deriv F z * (w - z)) (P y - P v - deriv P v * (y - v))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hnv)
  have hk : 0 ≤ K * (a / r) * a * ‖deriv P v‖ := by positivity
  have hfinal : 10100 * K * a ^ 2 / r * ‖deriv P v‖ = 10100 * (K * (a / r) * a * ‖deriv P v‖) := by ring
  rw [mul_comm ‖deriv P v‖ (10100 * K * a ^ 2 / r), hfinal]
  linear_combination H + H' + hquadF' + H₁ + hquadP' + H₂ + 36 * hk


private theorem horizontal_segment {a : ℝ} (ha : 0 ≤ a) {z w : ℂ} {t : ℝ}
    (hw : w ∈ ball z (2 * a)) (ht : t ∈ uIcc 0 a) :
    w + (t : ℂ) ∈ ball z (4 * a) := by
  rw [uIcc_of_le ha] at ht
  rw [mem_ball, dist_eq_norm] at hw ⊢
  calc
    ‖w + (t : ℂ) - z‖ = ‖(w - z) + (t : ℂ)‖ := by congr 1; ring
    _ ≤ ‖w - z‖ + ‖(t : ℂ)‖ := norm_add_le _ _
    _ < _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]

private def periodMean (a : ℝ) (D : ℂ → ℂ) (w : ℂ) :=
  (a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..a, D (w + (t : ℂ))

private theorem local_mean_constant {a : ℝ} (ha : 0 < a) {D : ℂ → ℂ} {z : ℂ}
    (hD : DifferentiableOn ℂ D (ball z (4 * a)))
    (hper : ∀ w ∈ ball z (2 * a), D (w + (a : ℂ)) = D w) :
    ∀ w ∈ ball z (2 * a), periodMean a D w = periodMean a D z := by
  obtain ⟨G, hG⟩ := hD.isExactOn_ball
  let H : ℂ → ℂ := fun w => G (w + (a : ℂ)) - G w
  have hH : ∀ w ∈ ball z (2 * a), HasDerivAt H 0 w := by
    intro w hw
    have hw₁ := horizontal_segment ha.le hw (right_mem_uIcc (a := 0) (b := a))
    have hw₀ : w ∈ ball z (4 * a) := ball_subset_ball (by linarith) hw
    have h₁ := (hG _ hw₁).comp w ((hasDerivAt_id w).add_const (a : ℂ))
    change HasDerivAt (fun x => G (x + (a : ℂ))) (D (w + (a : ℂ)) * 1) w at h₁
    rw [mul_one, hper w hw] at h₁
    have hh := h₁.sub (hG _ hw₀)
    rw [sub_self] at hh
    exact hh
  have hconst : ∀ w ∈ ball z (2 * a), H w = H z := by
    intro w hw
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _ |>.isPreconnected)
      (fun x hx => (hH x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hH x hx).deriv) hw (mem_ball_self (by positivity))
  have hFTC : ∀ w ∈ ball z (2 * a),
      (∫ t in (0 : ℝ)..a, D (w + (t : ℂ))) = H w := by
    intro w hw
    have hD' : ∀ t ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun u : ℝ => G (w + (u : ℂ))) (D (w + (t : ℂ))) t := by
      intro t ht
      have hg := (hG _ (horizontal_segment ha.le hw ht)).hasFDerivAt.restrictScalars ℝ
      have ht' := Complex.ofRealCLM.hasFDerivAt.const_add w (x := t)
      have h := hg.comp t ht'
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using h.hasDerivAt
    have hcon : ContinuousOn (fun t : ℝ => D (w + (t : ℂ))) (uIcc 0 a) :=
      hD.continuousOn.comp (by fun_prop) (fun t ht => horizontal_segment ha.le hw ht)
    simpa [H] using intervalIntegral.integral_eq_sub_of_hasDerivAt hD' hcon.intervalIntegrable
  intro w hw
  unfold periodMean
  rw [hFTC w hw, hFTC z (mem_ball_self (by positivity)), hconst w hw]

private theorem mean_near {a E : ℝ} (ha : 0 < a) {D : ℂ → ℂ} {z : ℂ}
    (hD : DifferentiableOn ℂ D (ball z (4 * a)))
    (hE : ∀ w ∈ ball z (4 * a), ‖D w - D z‖ ≤ E) :
    ‖periodMean a D z - D z‖ ≤ E := by
  have hz : z ∈ ball z (2 * a) := mem_ball_self (by positivity)
  have hc : ContinuousOn (fun t : ℝ => D (z + (t : ℂ))) (uIcc 0 a) :=
    hD.continuousOn.comp (by fun_prop) (fun t ht => horizontal_segment ha.le hz ht)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
    (fun t ht => hE _ (horizontal_segment ha.le hz (uIoc_subset_uIcc ht)))
  have hconst : (∫ _ : ℝ in (0 : ℝ)..a, D z) = (a : ℂ) * D z := by
    simp [Complex.real_smul]
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : periodMean a D z - D z =
      (a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..a, (D (z + (t : ℂ)) - D z) := by
    rw [periodMean, intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
      hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ hane, one_mul]
  rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [sub_zero, abs_of_pos ha] at hi
  calc
    a⁻¹ * ‖∫ t in (0 : ℝ)..a, D (z + (t : ℂ)) - D z‖ ≤ a⁻¹ * (a * E) :=
      mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hi) (by positivity)
    _ = E := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]


private theorem propagate_from_local_estimates
    {P F : ℂ → S} {U V : Set ℂ} {a E B M : ℝ}
    (ha : 0 < a) (hE : 0 ≤ E) (hsmall : M + 2 * E < B)
    (hU : DiskSpec.PlaneSphereUnivalentOn U P)
    (hF : ContinuousOn F V) (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hmargin : ∀ z ∈ V, ∀ d ∈ closedBall (0 : ℂ) B, z + d ∈ U)
    (D : ℂ → ℂ)
    (hdef : D = fun z => LimitSpec.chartInverse U P (F z) - z)
    (hlocal : ∀ z ∈ V, F z ∈ P '' U → ‖D z‖ < B →
      DifferentiableOn ℂ D (ball z (4 * a)) ∧
      (∀ w ∈ ball z (4 * a), F w ∈ P '' U ∧ ‖D w - D z‖ ≤ E) ∧
      (∀ w ∈ ball z (2 * a), D (w + (a : ℂ)) = D w))
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hr₀ : F z₀ ∈ P '' U) (hd₀ : ‖D z₀‖ ≤ M) :
    ∀ z ∈ V, F z ∈ P '' U ∧
      ‖D z - periodMean a D z₀‖ ≤ E ∧ periodMean a D z = periodMean a D z₀ := by
  let m := periodMean a D z₀
  let G := {z ∈ V | F z ∈ P '' U ∧ ‖D z‖ < B ∧ periodMean a D z = m}
  have hG₀ : z₀ ∈ G := ⟨hz₀, hr₀, hd₀.trans_lt (by linarith), rfl⟩
  obtain ⟨hD₀, hb₀, _⟩ := hlocal z₀ hz₀ hr₀ hG₀.2.2.1
  have hm : ‖m‖ ≤ M + E := by
    calc
      ‖m‖ ≤ ‖m - D z₀‖ + ‖D z₀‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by simpa [add_comm] using add_le_add (mean_near ha hD₀ (fun w hw => (hb₀ w hw).2)) hd₀
  have hprops : ∀ z ∈ G, ‖D z - m‖ ≤ E ∧ ‖D z‖ ≤ M + 2 * E := by
    intro z hz
    obtain ⟨hD, hb, _⟩ := hlocal z hz.1 hz.2.1 hz.2.2.1
    have hn := mean_near ha hD (fun w hw => (hb w hw).2)
    rw [hz.2.2.2, norm_sub_rev] at hn
    exact ⟨hn, by linarith [norm_le_norm_sub_add (D z) m]⟩
  have hGo : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨hD, hb, hper⟩ := hlocal z hz.1 hz.2.1 hz.2.2.1
    have hzball : ball z (2 * a) ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
    have hc : ContinuousAt D z :=
      (hD.differentiableAt (ball_mem_nhds _ (by positivity))).continuousAt
    have hnorm := hc.norm (isOpen_Iio.mem_nhds hz.2.2.1)
    filter_upwards [hVo.mem_nhds hz.1, hzball, hnorm] with w hw hwb hnorm
    exact ⟨hw, (hb w (ball_subset_ball (by linarith) hwb)).1, hnorm,
      (local_mean_constant ha hD hper w hwb).trans hz.2.2.2⟩
  have hGc : closure G ∩ V ⊆ G := by
    intro z hz
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hz.1
    have hball : ∀ n, D (u n) ∈ closedBall (0 : ℂ) (M + 2 * E) := by
      intro n
      simpa [mem_closedBall, dist_zero_right] using (hprops _ (hu n)).2
    obtain ⟨v, hv, φ, hφ, hvlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
    have huz : Tendsto (u ∘ φ) atTop (𝓝 z) := hut.comp hφ.tendsto_atTop
    have hval : z + v ∈ U := hmargin z hz.2 v (closedBall_subset_closedBall hsmall.le hv)
    have hEq : ∀ x ∈ G, P (x + D x) = F x := by
      intro x hx
      rw [hdef]
      change P (x + (Function.invFunOn P U (F x) - x)) = F x
      rw [add_sub_cancel]
      exact (show Set.SurjOn P U (P '' U) from Set.surjOn_image P U).rightInvOn_invFunOn hx.2.1
    have hPlim : Tendsto (fun n => P ((u ∘ φ) n + (D ∘ u ∘ φ) n)) atTop (𝓝 (P (z + v))) :=
      (show Tendsto P (𝓝 (z+v)) (𝓝 (P (z+v))) from (hU.1.2 _ hval).1).comp (huz.add hvlim)
    have hFlim : Tendsto (fun n => F ((u ∘ φ) n)) atTop (𝓝 (F z)) :=
      (hF z hz.2).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        huz (Eventually.of_forall fun n => (hu (φ n)).1))
    have he : P (z + v) = F z :=
      tendsto_nhds_unique (hPlim.congr (fun n => hEq _ (hu (φ n)))) hFlim
    have hrz : F z ∈ P '' U := ⟨_, hval, he⟩
    have hdv : D z = v := by
      simp only [hdef, ← he]
      change Function.invFunOn P U (P (z + v)) - z = v
      rw [hU.2.leftInvOn_invFunOn hval]
      abel
    have hdb : ‖D z‖ < B := by
      rw [hdv]
      exact (mem_closedBall_zero_iff.mp hv).trans_lt hsmall
    obtain ⟨hD, _, hper⟩ := hlocal z hz.2 hrz hdb
    have hW : ∀ᶠ n in atTop, u n ∈ ball z (2 * a) := hut (ball_mem_nhds z (by positivity))
    obtain ⟨n, hn⟩ := hW.exists
    have hmz := (local_mean_constant ha hD hper _ hn).symm.trans (hu n).2.2.2
    exact ⟨hz.2, hrz, hdb, hmz⟩
  intro z hz
  have hzg := hVc.subset_of_closure_inter_subset hGo ⟨z₀, hz₀, hG₀⟩ hGc hz
  exact ⟨hzg.2.1, (hprops z hzg).1, hzg.2.2.2⟩


private theorem flatten_omitted_value {W : Set ℂ} {P F : ℂ → S} {c : S}
    (hP : DiskSpec.PlaneSphereUnivalentOn W P)
    (hF : DiskSpec.PlaneSphereUnivalentOn W F)
    (hPc : c ∉ P '' W) (hFc : c ∉ F '' W) :
    ∃ P₁ F₁ : ℂ → ℂ, DiskSpec.UnivalentOn W P₁ ∧ DiskSpec.UnivalentOn W F₁ ∧
      ∀ x ∈ W, ∀ y ∈ W, F₁ x = P₁ y ↔ F x = P y := by
  obtain ⟨N, hN, hc⟩ := exists_mobius_pole c
  let g := D12Complex.Mobius.mobiusMap N
  have hi : Function.Injective g := (D12Complex.Mobius.mobiusMap_bijective N hN).1
  have hn (J : ℂ → S) (hJ : c ∉ J '' W) (x : ℂ) (hx : x ∈ W) :
      g (J x) ≠ D12Complex.sphereInfty := by
    intro h
    exact hJ ⟨x, hx, hi (h.trans hc.symm)⟩
  let π : S → ℂ := D12Complex.finiteCoordinate ∘ g
  have he (x y : S) (hx : g x ≠ D12Complex.sphereInfty) (hy : g y ≠ D12Complex.sphereInfty) :
      π x = π y ↔ x = y := by
    refine ⟨fun h => hi ?_, congrArg π⟩
    exact (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hx).trans
      ((congrArg D12Complex.sphereFinite h).trans
        (D12Complex.sphere_eq_finiteCoordinate_of_ne_infty hy).symm)
  have hh (J : ℂ → S) (hJ : DiskSpec.PlaneSphereUnivalentOn W J) (hJc : c ∉ J '' W) :
      DiskSpec.UnivalentOn W (π ∘ J) := by
    refine ⟨⟨hJ.1.1, fun x hx => ?_⟩, fun x hx y hy h => ?_⟩
    · have h := D12Complex.Reflection.planeSphereHolomorphicAt_comp
        ((D12Complex.Mobius.mobiusMap_holomorphic N hN).2 (J x) (mem_univ _)) (hJ.1.2 x hx)
      exact (D12Complex.planeSphereHolomorphicAt_finite h (hn J hJc x hx)).differentiableAt
    · exact hJ.2 hx hy ((he _ _ (hn J hJc x hx) (hn J hJc y hy)).mp h)
  exact ⟨π ∘ P, π ∘ F, hh P hP hPc, hh F hF hFc,
    fun x hx y hy => he _ _ (hn F hFc x hx) (hn P hPc y hy)⟩

private theorem return_displacement_data {F P : ℂ → S} {U W : Set ℂ}
    (hP : DiskSpec.PlaneSphereUnivalentOn U P)
    (hF : DiskSpec.PlaneSphereHolomorphicOn W F)
    {V : Set ℂ} (hV : IsOpen V) (hVW : V ⊆ W)
    (himage : ∀ z ∈ V, F z ∈ P '' U) :
    DifferentiableOn ℂ (fun z => LimitSpec.chartInverse U P (F z) - z) V := by
  have h := coord_return_holomorphic hP ⟨hV, fun x hx => hF.2 x (hVW hx)⟩
    (M := fun z => LimitSpec.chartInverse U P (F z))
    (fun x hx => Function.invFunOn_mem (himage x hx))
    (fun x hx => ((show SurjOn P U (P '' U) from surjOn_image P U).rightInvOn_invFunOn
      (himage x hx)).symm)
  exact fun x hx => ((h.2 x hx).sub differentiableAt_id).differentiableWithinAt

private theorem periodic_from_commuting_step {P F : ℂ → S} {U W : Set ℂ}
    (hP : InjOn P U) {a : ℝ} {T : ℂ}
    (hT : T = (a : ℂ) ∨ T = -(a : ℂ))
    (hshift : ∀ x ∈ W, ∀ y ∈ W, F x = P y → y + T ∈ U ∧ F (x + T) = P (y + T))
    {w : ℂ}
    (hx : w ∈ W) (hx' : w + (a : ℂ) ∈ W)
    (hy : LimitSpec.chartInverse U P (F w) ∈ W)
    (hy' : LimitSpec.chartInverse U P (F (w + (a : ℂ))) ∈ W)
    (hr : F w ∈ P '' U) (hr' : F (w + (a : ℂ)) ∈ P '' U) :
    LimitSpec.chartInverse U P (F (w + (a : ℂ))) - (w + (a : ℂ)) =
      LimitSpec.chartInverse U P (F w) - w := by
  have eq (x : ℂ) (hx : F x ∈ P '' U) :
      F x = P (LimitSpec.chartInverse U P (F x)) :=
    ((show SurjOn P U (P '' U) from surjOn_image P U).rightInvOn_invFunOn hx).symm
  unfold LimitSpec.chartInverse at *
  rcases hT with ht | ht
  · obtain ⟨hm, he⟩ := hshift w hx _ hy (eq w hr)
    rw [ht] at hm he
    rw [he, hP.leftInvOn_invFunOn hm]
    abel
  · obtain ⟨hm, he⟩ := hshift (w + (a : ℂ)) hx' _ hy' (eq _ hr')
    rw [ht] at hm
    rw [ht, add_neg_cancel_right] at he
    rw [he, hP.leftInvOn_invFunOn hm]
    abel


private theorem displacement_of_return {P F : ℂ → S} {U : Set ℂ}
    (hP : InjOn P U) {x y : ℂ} (hy : y ∈ U) (h : F x = P y) :
    LimitSpec.chartInverse U P (F x) - x = y - x := by
  rw [h, show LimitSpec.chartInverse U P (P y) = y from hP.leftInvOn_invFunOn hy]

set_option maxHeartbeats 1000000 in
theorem extend_short_opposite_returns : extend_short_opposite_returns_type := by
  classical
  obtain ⟨K, hK, hKoebe⟩ := koebeHalfDiskQuotients
  obtain ⟨δ₀, hδ₀, hEarly⟩ := earliest_opposite_return
  let C : ℝ := 10100 * K + 2
  let γ := oppositeReturnGamma
  have hγ : 0 < γ := by norm_num [γ, oppositeReturnGamma]
  have hγ1 : γ ≤ 1 / 4 := by norm_num [γ, oppositeReturnGamma]
  have hC : 0 < C := by dsimp [C]; positivity
  let ρ := min (1 / 200) (γ / (8 * C))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨C, min δ₀ (min (1 / 10) (ρ ^ 2)), hC, by positivity, ?_⟩
  intro d hd f μ ν I A s b₁ hI hA hδ hs hb₁ hb₂
  dsimp only
  intro hS
  obtain ⟨q, p, hq, hqNear, hpre, homit, hp⟩ :=
    hEarly f μ ν I A s b₁ hI hA (hδ.trans (min_le_left _ _)) hs hb₁ hb₂ hS
  refine ⟨q, p, hq, hqNear, hpre, homit, hp, ?_⟩
  let a := A.a
  let r := Real.sqrt a
  let R := oppositeRectangle A
  let V := R (4 * r)
  let W := R (2 * r)
  let U := oppositeChartDomain I A
  let P := oppositeChart I A
  let T : ℂ := (A.sign * a : ℝ)
  let B := 4 * γ * a
  let E := C * a ^ 2 / r
  let F (l : ℕ) : ℂ → S := RatdefsSpec.ratIterate f l ∘ P
  let D (l : ℕ) (z : ℂ) := LimitSpec.chartInverse U P (F l z) - z
  rcases hA with ⟨ha, haa, hab, _, hsign, _, _, hCchart, _, hzm, hzp,
    hem, hep, hbudget, hT, _⟩
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hr2 : r ^ 2 = a := Real.sq_sqrt ha.le
  have haρ : a ≤ ρ ^ 2 := haa.trans ((hδ.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hrρ : r ≤ ρ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < r + ρ by positivity)]
  have hr200 : r ≤ 1 / 200 := hrρ.trans (min_le_left _ _)
  have hsize : 100 * a ≤ r / 2 := by nlinarith [mul_le_mul_of_nonneg_right hr200 hr.le]
  have hrC : C * r ≤ γ / 8 := by
    have hh : r ≤ γ / (8 * C) := hrρ.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 8 * C by positivity)).mp hh
    nlinarith
  have hsmall : K * (a / r) ≤ 1 / 4 := by
    have hAr : a / r = r := (div_eq_iff hr.ne').2 (by nlinarith)
    rw [hAr]
    have hx : K ≤ C := by dsimp [C]; linarith
    linarith [mul_le_mul_of_nonneg_right hx hr.le]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEbound : E ≤ γ * a / 8 := by
    dsimp [E]
    rw [div_le_iff₀ hr]
    have hmul := mul_le_mul_of_nonneg_right hrC (show 0 ≤ r * a by positivity)
    nlinarith [congrArg (fun x : ℝ => C * a * x) hr2]
  have hB₁ : B ≤ a := by dsimp [B]; nlinarith
  have hT' : T = (a : ℂ) ∨ T = -(a : ℂ) := by
    rcases hsign with h | h <;> simp [T, h]
  have hTnorm : ‖T‖ = a := by
    rcases hT' with h | h <;> simp [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < a from ha)]
  have hP := opposite_chart_univalent I A hI.1 hCchart
  have hW0 : W ⊆ R 0 := rect_antitone A (by linarith)
  have hVw : V ⊆ W := rect_antitone A (by linarith)
  have hneg : -(6 * A.b + 4 * r) ≤ 0 := by linarith
  have hWide : R 0 ⊆ R (-(6 * A.b + 4 * r)) := rect_antitone A hneg
  have hRU : R 0 ⊆ U := hWide.trans hT.1
  have hBall (z : ℂ) (hz : z ∈ V) : closedBall z (2 * r) ⊆ W := by
    intro w hw
    have hw' : ‖w-z‖ ≤ 2*r := by simpa [dist_eq_norm, mem_closedBall] using hw
    have hh := rect_move hz hw'
    change w ∈ oppositeRectangle A (2 * r)
    rwa [show 4 * r - 2 * r = 2 * r by ring] at hh
  have hshift (l : ℕ) : ∀ x ∈ W, ∀ y ∈ W, F l x = P y →
      y + T ∈ U ∧ F l (x + T) = P (y + T) := by
    intro x hx y hy hxy
    have hx' := hWide (hW0 hx)
    have hy' := hWide (hW0 hy)
    refine ⟨hT.2.1 hy', ?_⟩
    change RatdefsSpec.ratIterate f l (P (x + T)) = P (y + T)
    have hex : RatdefsSpec.ratIterate f A.exactTime (P x) = P (x + T) := hT.2.2 x hx'
    have hey : RatdefsSpec.ratIterate f A.exactTime (P y) = P (y + T) := hT.2.2 y hy'
    rw [← hex, ← hey, ← iterate_add_apply, Nat.add_comm l A.exactTime, iterate_add_apply]
    exact congrArg (RatdefsSpec.ratIterate f A.exactTime) hxy
  have hball4 (z : ℂ) (hz : z ∈ V) : ball z (4 * a) ⊆ W :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (hBall z hz)
  have hretq : ∀ z ∈ R r, F q z ∈ P '' U ∧ ‖D q z‖ ≤ γ * a / 2 := by
    intro z hz
    obtain ⟨y, hy, he, hb⟩ := hqNear.2 z hz
    refine ⟨⟨y, hy, he.symm⟩, ?_⟩
    rw [show D q z = y - z from displacement_of_return hP.2 hy he]
    simpa using hb
  have hqDiff : DifferentiableOn ℂ (D q) (R r) := by
    have hFq := rat_prefix_holomorphic f q
        (⟨rect_open A r, fun z hz => hP.1.2 z (hRU (rect_antitone A hr.le hz))⟩ :
          DiskSpec.PlaneSphereHolomorphicOn (R r) P)
    exact return_displacement_data hP hFq (rect_open A r) Subset.rfl (fun z hz => (hretq z hz).1)
  have hqDeriv : ∀ z ∈ W, ‖deriv (D q) z‖ ≤ (γ * a / 2) / r := by
    intro z hz
    have hb : closedBall z r ⊆ R r := by
      intro w hw
      have hw' : ‖w-z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
      have hh := rect_move hz hw'
      change w ∈ oppositeRectangle A r
      rwa [show 2 * r - r = r by ring] at hh
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact hqDiff.mono hb
    · exact fun w hw => (hretq w (hb (sphere_subset_closedBall hw))).2
  have hlocal (l : ℕ) (hl : l ≤ q) :
      ∀ z ∈ V, F l z ∈ P '' U → ‖D l z‖ ≤ B →
      DifferentiableOn ℂ (D l) (ball z (4 * a)) ∧
        (∀ w ∈ ball z (4 * a), F l w ∈ P '' U ∧ ‖D l w - D l z‖ ≤ E) ∧
        (∀ w ∈ ball z (2 * a), D l (w + (a : ℂ)) = D l w) := by
    intro z hz hzret hzD
    let v := LimitSpec.chartInverse U P (F l z)
    have hv : ‖v - z‖ ≤ B := hzD
    have hVb : ball v r ⊆ W := by
      intro y hy
      apply hBall z hz
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le_norm_sub_add_norm_sub y v z).trans (by linarith)
    have hvW : v ∈ W := hVb (mem_ball_self hr)
    have hZb : ball z r ⊆ W :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (hBall z hz)
    have hbase : F l z = P v :=
      ((surjOn_image P U).rightInvOn_invFunOn hzret).symm
    have hresults : ∀ w ∈ ball z (4 * a),
        F l w ∈ P '' U ∧ ‖D l w - D l z‖ ≤ E ∧
          LimitSpec.chartInverse U P (F l w) ∈ W := by
      intro w hw
      by_cases h : l = q
      · subst l
        have hwW := hball4 z hz hw
        have hwr := rect_antitone A (by linarith : r ≤ 2*r) hwW
        have hza := hVw hz
        have hLip := (rect_convex A (2 * r)).norm_image_sub_le_of_norm_deriv_le
          (fun x hx => hqDiff.differentiableAt ((rect_open A r).mem_nhds
            (rect_antitone A (by linarith : r ≤ 2*r) hx))) hqDeriv hza hwW
        have hw' : ‖w-z‖ ≤ 4*a := by
          have hh : ‖w-z‖ < 4*a := by simpa [mem_ball, dist_eq_norm] using hw
          exact hh.le
        refine ⟨(hretq w hwr).1, hLip.trans ?_, ?_⟩
        · calc
            _ ≤ (γ * a / 2) / r * (4 * a) := by gcongr
            _ ≤ E := by
              dsimp [E]
              have haux : 2 * γ ≤ C := by dsimp [C]; linarith
              apply (mul_le_mul_iff_left₀ hr).mp
              field_simp
              nlinarith [mul_le_mul_of_nonneg_right haux (sq_nonneg a)]
        · apply hBall z hz
          rw [mem_closedBall, dist_eq_norm]
          exact (norm_sub_le_norm_sub_add_norm_sub _ w z).trans
            (by change ‖D q w‖ + ‖w - z‖ ≤ _; linarith [(hretq w hwr).2])
      · have hlq : l < q := lt_of_le_of_ne hl h
        obtain ⟨c, _, _, hc, _⟩ := rat_exists_two_critical hd f
        have hPc : c ∉ P '' W := by
          have hc₀ := homit 0 hq
          change Disjoint (P '' W) _ at hc₀
          exact fun hcP => disjoint_left.mp hc₀ hcP hc
        have hFc : c ∉ F l '' W :=
          fun hcF => disjoint_left.mp (homit l hlq) hcF hc
        have hPW : DiskSpec.PlaneSphereUnivalentOn W P :=
          ⟨⟨rect_open A _, fun x hx => hP.1.2 x (hRU (hW0 hx))⟩, hP.2.mono (hW0.trans hRU)⟩
        obtain ⟨P₁, F₁, hP₁, hF₁, hEq⟩ := flatten_omitted_value hPW (hpre l hl) hPc hFc
        have hPu : DiskSpec.UnivalentOn (disk v r) P₁ :=
          ⟨⟨isOpen_ball, fun x hx => hP₁.1.2 x (hVb hx)⟩, hP₁.2.mono hVb⟩
        have hFu : DiskSpec.UnivalentOn (disk z r) F₁ :=
          ⟨⟨isOpen_ball, fun x hx => hF₁.1.2 x (hZb hx)⟩, hF₁.2.mono hZb⟩
        have hzt : z + T ∈ ball z r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hTnorm]; linarith
        have hvt : v + T ∈ ball v r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hTnorm]; linarith
        obtain ⟨y, hy, he, hdist⟩ := local_secant_transition hK hKoebe ha hr hsize hsmall hPu hFu
          hTnorm ((hEq z (hVw hz) v hvW).mpr hbase)
          ((hEq _ (hZb hzt) _ (hVb hvt)).mpr (hshift l z (hVw hz) v hvW hbase).2) w hw
        have hyW : y ∈ W := hVb (ball_subset_ball (by linarith) hy)
        have hyU : y ∈ U := hRU (hW0 hyW)
        have he' : F l w = P y := (hEq w (hball4 z hz hw) y hyW).mp he
        have hinv : LimitSpec.chartInverse U P (F l w) = y := by
          rw [he']
          exact hP.2.leftInvOn_invFunOn hyU
        refine ⟨⟨y, hyU, he'.symm⟩, ?_, hinv ▸ ?_⟩
        · change ‖LimitSpec.chartInverse U P (F l w) - w - (v-z)‖ ≤ E
          rw [hinv]
          exact hdist.trans (by dsimp [E, C]; gcongr; linarith)
        · exact hyW
    refine ⟨return_displacement_data hP (hpre l hl).1 isOpen_ball (hball4 z hz)
      (fun w hw => (hresults w hw).1), fun w hw => ⟨(hresults w hw).1, (hresults w hw).2.1⟩, ?_⟩
    intro w hw
    have hw' := horizontal_segment ha.le hw (right_mem_uIcc (a := 0) (b := a))
    have hw₀ : w ∈ ball z (4 * a) := ball_subset_ball (by linarith) hw
    exact periodic_from_commuting_step hP.2 hT' (hshift l)
      (hball4 z hz hw₀) (hball4 z hz hw') (hresults w hw₀).2.2 (hresults _ hw').2.2
        (hresults w hw₀).1 (hresults _ hw').1

  have hmargin (z : ℂ) (hz : z ∈ V) (v : ℂ) (hv : v ∈ closedBall 0 B) :
      z + v ∈ W := by
    apply hBall z hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith [mem_closedBall_zero_iff.mp hv]
  have hprop (l : ℕ) (hl : l ≤ q) (M : ℝ) (hM : M ≤ 2 * γ * a)
      (z : ℂ) (hz : z ∈ V) (hzret : F l z ∈ P '' U) (hzD : ‖D l z‖ ≤ M) :
      ∃ m, PropagatedReturn f U P V a C l m ∧ ‖m‖ ≤ M + E := by
    have hsm : M + 2 * E < B := by
      dsimp [B]
      linarith [mul_pos hγ ha]
    have hF : ContinuousOn (F l) V := fun x hx =>
      ((hpre l hl).1.2 x (hVw hx)).1.continuousWithinAt
    have hh := propagate_from_local_estimates ha hE hsm hP hF (rect_open A _)
      (rect_convex A _).isPreconnected (fun x hx v hv => hRU (hW0 (hmargin x hx v hv)))
      (D l) rfl (fun x hx hxret hdx => hlocal l hl x hx hxret hdx.le) hz hzret hzD
    let m := periodMean a (D l) z
    obtain ⟨hDiff, hb, _⟩ := hlocal l hl z hz hzret (hzD.trans (by linarith))
    have hm : ‖m‖ ≤ M + E := by
      have hnear := mean_near ha hDiff (fun w hw => (hb w hw).2)
      linarith [norm_le_norm_sub_add m (D l z)]
    have hlanding (w : ℂ) (hw : w ∈ V) : LimitSpec.chartInverse U P (F l w) ∈ W := by
      have hnorm : ‖D l w‖ ≤ B := by
        have hh' := (hh w hw).2.1
        change ‖D l w - m‖ ≤ E at hh'
        linarith [norm_le_norm_sub_add (D l w) m]
      have he : w + D l w = LimitSpec.chartInverse U P (F l w) := by dsimp [D]; abel
      rw [← he]
      exact hmargin w hw _ (mem_closedBall_zero_iff.mpr hnorm)
    refine ⟨m, ⟨fun w hw => ⟨hRU (hW0 (hVw hw)), (hh w hw).1⟩, ?_,
      fun w hw => (hh w hw).2.1, fun w hw _ => (hh w hw).2.2.symm⟩, hm⟩
    intro w hw hw'
    exact periodic_from_commuting_step hP.2 hT' (hshift l)
      (hVw hw) (hVw hw') (hlanding w hw) (hlanding _ hw') (hh w hw).1 (hh _ hw').1
  have hzero : (0 : ℂ) ∈ V := by
    have hzclose (z : ℂ) (hz : z ∈ R 0) : ‖A.change z - z‖ ≤ 1 / 10 := by
      have hneg' : -(8 * A.b + 5 * r) ≤ 0 := by linarith
      have h := (le_max_left _ _).trans (hbudget z (rect_antitone A hneg' hz))
      linarith [hδ.trans ((min_le_right _ _).trans (min_le_left _ _))]
    rcases hI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcm, hcp, _⟩
    have hm : ‖I.cMinus - -Complex.I‖ < 1 / 100 := by
      rw [← dist_eq_norm]
      change dist I.cMinus (-Complex.I) < _
      exact hcm.1
    have hp' : ‖I.cPlus - Complex.I‖ < 1 / 100 := by
      rw [← dist_eq_norm]
      change dist I.cPlus Complex.I < _
      exact hcp.1
    have hm' := (Complex.abs_im_le_norm _).trans hm.le
    have hp'' := (Complex.abs_im_le_norm _).trans hp'.le
    have h₁ := (Complex.abs_im_le_norm _).trans (hzclose _ hzm)
    have h₂ := (Complex.abs_im_le_norm _).trans (hzclose _ hzp)
    rw [hem] at h₁
    rw [hep] at h₂
    simp only [Complex.sub_im, Complex.neg_im, Complex.I_im] at hm' hp'' h₁ h₂
    change |(0 : ℝ)| < 3 / 2 + 24*r - 4*r ∧
      A.zMinus.im - 20*r + 4*r < 0 ∧ 0 < A.zPlus.im + 20*r - 4*r
    rw [abs_zero]
    exact ⟨by linarith, by linarith [(abs_le.mp hm').2, (abs_le.mp h₁).1],
      by linarith [(abs_le.mp hp'').1, (abs_le.mp h₂).2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro l _ hl ⟨⟨z, hzret⟩, hz, hD⟩
    obtain ⟨m, hm, hb⟩ := hprop l hl (2 * γ * a) le_rfl z hz hzret.2 hD
    exact ⟨m, hm, by linarith [mul_pos hγ ha]⟩
  · obtain ⟨_, hpq, _, y, hy, he⟩ := hp.1
    have hDy : ‖D p 0‖ ≤ γ * a := by
      rw [show D p 0 = y - 0 from displacement_of_return hP.2 hy.2 he.symm, sub_zero]
      exact mem_closedBall_zero_iff.mp hy.1
    obtain ⟨m, hm, hb⟩ := hprop p hpq (γ * a) (by linarith [mul_pos hγ ha])
      0 hzero ⟨y, hy.2, he⟩ hDy
    exact ⟨m, hm, by linarith [mul_pos hγ ha]⟩
  · intro l hl hpL z hz
    by_contra! hD
    have hlo : l ≤ q := hpL.le.trans hp.1.2.1
    obtain ⟨m, hm, hb⟩ := hprop l hlo (γ * a / 2) (by linarith [mul_pos hγ ha])
      z hz z.property.2 hD
    let y := LimitSpec.chartInverse U P (F l 0)
    have hret := hm.1 hzero
    have hy : y ∈ U := Function.invFunOn_mem hret.2
    have hdy : ‖D l 0‖ ≤ γ * a := by
      have hh : ‖D l 0 - m‖ ≤ E := hm.2.2.1 0 hzero
      linarith [norm_le_norm_sub_add (D l 0) m, mul_pos hγ ha]
    have hy' : y ∈ closedBall 0 (γ * a) := mem_closedBall_zero_iff.mpr (by simpa [D, y] using hdy)
    have hmem : l ∈ smallReturnTimes f U P a q :=
      ⟨hl, hlo, hret.1, y, ⟨hy', hy⟩, (surjOn_image P U).rightInvOn_invFunOn hret.2⟩
    exact (not_le_of_gt hpL) (hp.2 hmem)

end YeChenII
