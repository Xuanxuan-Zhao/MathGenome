import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtGrowth
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Vitali
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Metric
open scoped Topology

namespace YeChenII

noncomputable section

private def weight (R : ℝ) (z : ℂ) : ℝ := expNegInvGlue (R - ‖z‖)

private theorem weight_pos {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R) : 0 < weight R z :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr (by simpa using hz))

private theorem weight_lower {R S : ℝ} {z : ℂ} (hz : z ∈ closedBall 0 S) :
    expNegInvGlue (R - S) ≤ weight R z :=
  expNegInvGlue.monotone (sub_le_sub_left (by simpa using hz) _)

private theorem weighted_maximum {R : ℝ} {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall 0 R))
    {w : ℂ} (hw : w ∈ ball 0 R) (hwg : g w ≠ 0) :
    ∃ z ∈ ball 0 R, 0 < ‖g z‖ * weight R z ∧
      ∀ u ∈ closedBall 0 R, ‖g u‖ * weight R u ≤ ‖g z‖ * weight R z := by
  have hc : Continuous (weight R) :=
    (expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_const.sub continuous_norm)
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨w, ball_subset_closedBall hw⟩ (hg.norm.mul hc.continuousOn)
  have hp := (mul_pos (norm_pos_iff.mpr hwg) (weight_pos hw)).trans_le
    (hm (ball_subset_closedBall hw))
  refine ⟨z, ?_, hp, fun u hu => hm hu⟩
  by_contra h
  have hz' : R ≤ ‖z‖ := le_of_not_gt (by simpa using h)
  have hw0 : weight R z = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz')
  simp [hw0] at hp

private theorem select_increasing {P : ℕ → ℕ → Prop}
    (h : ∀ k N, ∃ n > N, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose pick hlt hP using h
  let φ : ℕ → ℕ := Nat.rec (pick 0 0) (fun k n => pick (k + 1) n)
  refine ⟨φ, strictMono_nat_of_lt_succ (fun k => hlt (k + 1) (φ k)), ?_⟩
  intro k
  cases k with
  | zero => exact hP 0 0
  | succ k => exact hP (k + 1) (φ k)

private theorem tendsToZero_on_compact_of_vitali {R : ℝ} {F : ℕ → ℂ → ℂ}
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball a r ⊆ ball 0 R)
    (hhol : ∀ n, D12Complex.HolomorphicOn (ball 0 R) (F n))
    (hbounded : Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value
      (ball 0 R) (range F))
    (hzero : ∀ w ∈ ball a r, Tendsto (fun n => F n w) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn F (fun _ => 0) atTop (ball 0 R) := by
  have ha : a ∈ ball a r := mem_ball_self hr
  have hacc : AccPt a (𝓟 (ball a r)) := by
    rw [AccPt]
    rw [inf_eq_left.mpr (le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds ha)))]
    infer_instance
  have hdom : D12Complex.IsDomain (ball (0 : ℂ) R) :=
    ⟨⟨a, hsub ha⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  obtain ⟨f, hf, hlim⟩ := D12Complex.Ch11.Vitali.vitali_convergence
    (ball 0 R) (ball a r) F a hdom hhol hbounded hsub (hsub ha) hacc
    (fun w hw => ⟨0, hzero w hw⟩)
  have hlim' : TendstoLocallyUniformlyOn F f atTop (ball 0 R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
      (fun K hKU hK => hlim K hK hKU)
  have heq : EqOn f (fun _ => 0) (ball 0 R) :=
    D12Complex.IdentityTheorem.identity_of_accPt _ _ _ _ a hdom hf
      ⟨isOpen_ball, fun _ _ => differentiableAt_const _⟩ hsub (hsub ha) hacc
      (fun w hw => tendsto_nhds_unique (hlim'.tendsto_at (hsub hw)) (hzero w hw))
  exact hlim'.congr_right heq

private def radialScale (R : ℝ) (z : ℂ) : ℂ :=
  (((R - ‖z‖)^2 : ℝ) : ℂ) * (z / (‖z‖ : ℂ))

private theorem norm_radialScale (R : ℝ) {z : ℂ} (hz : 0 < ‖z‖) :
    ‖radialScale R z‖ = (R - ‖z‖)^2 := by
  simp [radialScale, -Complex.ofReal_sub, hz.ne', sq_abs]

private theorem radial_disk {R : ℝ} {z : ℕ → ℂ} (hz : ∀ n, 0 < ‖z n‖)
    (hint : ∀ n, ‖z n‖ < R) (hlim : Tendsto (fun n => ‖z n‖) atTop (𝓝 R))
    (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ T →
      ‖z n + radialScale R (z n) * u‖ ≤ R - (R - ‖z n‖) / 2 := by
  have hρ : Tendsto (fun n => R - ‖z n‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := R)).sub hlim
  have ht : Tendsto (fun n => (R - ‖z n‖) * T) atTop (𝓝 0) := by
    simpa using hρ.mul_const T
  have hsmall := ht.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall] with n hn u hu
  have hρpos := sub_pos.mpr (hint n)
  calc
    _ ≤ ‖z n‖ + (R - ‖z n‖)^2 * ‖u‖ := by
      simpa [norm_mul, norm_radialScale R (hz n)] using
        norm_add_le (z n) (radialScale R (z n) * u)
    _ ≤ ‖z n‖ + (R - ‖z n‖)^2 * T := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn.le hρpos.le]

private theorem radial_reciprocal_limit {R : ℝ} (hR : 0 < R)
    {z : ℕ → ℂ} (hz : ∀ n, 0 < ‖z n‖) (hint : ∀ n, ‖z n‖ < R)
    (hlim : Tendsto (fun n => ‖z n‖) atTop (𝓝 R)) (u : ℂ) :
    Tendsto (fun n => (R - ‖z n + radialScale R (z n) * u‖)⁻¹ -
      (R - ‖z n‖)⁻¹) atTop (𝓝 u.re) := by
  let r := fun n => ‖z n‖
  let ρ := fun n => R - r n
  let s := fun n => ‖(r n : ℂ) + (↑(ρ n ^ 2) : ℂ) * u‖
  have hρ : Tendsto ρ atTop (𝓝 0) := by simpa [ρ] using (tendsto_const_nhds (x := R)).sub hlim
  have hs : Tendsto s atTop (𝓝 R) := by
    have h := (hlim.ofReal.add ((hρ.pow 2).ofReal.mul_const u)).norm
    simpa [s, r, ρ, abs_of_pos hR] using h
  have hs_eq (n : ℕ) : ‖z n + radialScale R (z n) * u‖ = s n := by
    have hn : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hz n).ne'
    have hh : z n + radialScale R (z n) * u =
        (z n / (r n : ℂ)) * ((r n : ℂ) + (↑(ρ n ^ 2) : ℂ) * u) := by
      dsimp [r, ρ, radialScale] at *
      field_simp
    rw [hh, norm_mul, norm_div]
    simp [s, r, (hz n).ne']
  let q := fun n => (2 * r n * u.re + ρ n ^ 2 * ‖u‖ ^ 2) / (s n + r n)
  have hq : Tendsto q atTop (𝓝 u.re) := by
    have hn : Tendsto (fun n => 2 * r n * u.re + ρ n ^ 2 * ‖u‖ ^ 2) atTop
        (𝓝 (2 * R * u.re)) := by
      simpa using ((hlim.const_mul 2).mul_const u.re).add ((hρ.pow 2).mul_const (‖u‖ ^ 2))
    have h := hn.div (hs.add hlim) (by positivity : R + R ≠ 0)
    convert h using 2
    field_simp
    ring
  have hfactor (n : ℕ) : s n - r n = ρ n ^ 2 * q n := by
    have hp : 0 < s n + r n := add_pos_of_nonneg_of_pos (norm_nonneg _) (hz n)
    have hsq : s n ^ 2 = r n ^ 2 + ρ n ^ 2 * (2 * r n * u.re + ρ n ^ 2 * ‖u‖ ^ 2) := by
      dsimp only [s]
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
      rw [Complex.sq_norm u, Complex.normSq_apply]
      ring
    dsimp only [q]
    field_simp
    nlinarith [hsq]
  have hmain := hq.div (tendsto_const_nhds.sub (hρ.mul hq)) (by simp : 1 - 0 * u.re ≠ 0)
  simp only [zero_mul, sub_zero, div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [radial_disk hz hint hlim ‖u‖] with n hn
  have hρpos : 0 < ρ n := sub_pos.mpr (hint n)
  have hspos : 0 < R - s n := by
    have hh := hn u le_rfl
    rw [hs_eq n] at hh
    change s n ≤ R - ρ n / 2 at hh
    linarith
  have heq : R - s n = ρ n * (1 - ρ n * q n) := by
    have hzero : ρ n = R - r n := rfl
    linear_combination - hfactor n - hzero
  have hd : 1 - ρ n * q n ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at heq
    exact hspos.ne' heq
  rw [hs_eq n, heq]
  change q n / (1 - ρ n * q n) =
    (ρ n * (1 - ρ n * q n))⁻¹ - (ρ n)⁻¹
  have hd' : 1 - q n * ρ n ≠ 0 := by simpa [mul_comm] using hd
  field_simp [hρpos.ne', hd, hd']
  ring

private theorem weighted_norm_le {R S : ℝ} (hS : S < R) {g : ℂ → ℂ}
    {H : ℝ} (hH : 0 < H) (hm : ∀ w ∈ closedBall 0 R, ‖g w‖ * weight R w ≤ H)
    {w : ℂ} (hw : w ∈ closedBall 0 S) :
    ‖g w / (H : ℂ)‖ ≤ Real.exp (R - S)⁻¹ := by
  have hp : 0 < R - S := sub_pos.mpr hS
  have hw' : ‖g w‖ * expNegInvGlue (R - S) ≤ H :=
    (mul_le_mul_of_nonneg_left (weight_lower hw) (norm_nonneg _)).trans
      (hm w (closedBall_subset_closedBall hS.le hw))
  rw [expNegInvGlue, ite_eq_right hp.not_ge, Real.exp_neg] at hw'
  rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH,
    div_le_iff₀ hH, mul_comm, ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv]

private theorem weighted_centers_tendsto {R : ℝ} {g : ℕ → ℂ → ℂ}
    {θ H : ℕ → ℝ} {z : ℕ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : ball a r ⊆ ball 0 R)
    (hhol : ∀ n, D12Complex.HolomorphicOn (ball 0 R) (g n))
    (hθ : ∀ n, 0 < θ n) (hH : ∀ n, 0 < H n)
    (hlarge : ∀ n : ℕ, ((n : ℝ) + 1) * θ n ≤ H n)
    (htest : ∀ w ∈ ball a r, ∃ C : ℝ, ∀ᶠ n in atTop, ‖g n w / (θ n : ℂ)‖ ≤ C)
    (hz : ∀ n, z n ∈ ball 0 R)
    (heq : ∀ n, H n = ‖g n (z n)‖ * weight R (z n))
    (hm : ∀ n w, w ∈ closedBall 0 R → ‖g n w‖ * weight R w ≤ H n) :
    Tendsto (fun n => ‖z n‖) atTop (𝓝 R) := by
  let F := fun n w => g n w / (H n : ℂ)
  have hFhol (n : ℕ) : D12Complex.HolomorphicOn (ball 0 R) (F n) :=
    ⟨isOpen_ball, fun w hw => ((hhol n).2 w hw).div_const _⟩
  have hFbound (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball 0 R) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ range F, ∀ w ∈ K, ‖f w‖ ≤ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have hS : ‖v‖ < R := by simpa using hKU hv
      refine ⟨Real.exp (R - ‖v‖)⁻¹, (Real.exp_pos _).le, ?_⟩
      rintro _ ⟨n, rfl⟩ w hw
      exact weighted_norm_le hS (hH n) (hm n) (by simpa using hmax hw)
    · refine ⟨0, le_rfl, fun f hf w hw => (hne ⟨w, hw⟩).elim⟩
  have hFzero (w : ℂ) (hw : w ∈ ball a r) : Tendsto (fun n => F n w) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := htest w hw
    have hlim : Tendsto (fun n : ℕ => max C 0 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp h).const_mul (max C 0)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
    filter_upwards [hC] with n hn
    have hC' : ‖g n w‖ ≤ max C 0 * θ n := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hθ n)] at hn
      exact (div_le_iff₀ (hθ n)).mp (hn.trans (le_max_left _ _))
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    change ‖g n w / (H n : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hH n),
      ← div_eq_mul_inv, div_le_div_iff₀ (hH n) hnpos]
    exact (mul_le_mul_of_nonneg_right hC' hnpos.le).trans (by
      rw [mul_assoc, mul_comm (θ n)]
      exact mul_le_mul_of_nonneg_left (hlarge n) (le_max_right _ _))
  have hF := tendsToZero_on_compact_of_vitali hr hsub hFhol hFbound hFzero
  refine tendsto_order.mpr ⟨?_, fun S hS => Eventually.of_forall fun n =>
    (show ‖z n‖ < R by simpa using hz n).trans hS⟩
  intro S hS
  have hK : closedBall (0 : ℂ) S ⊆ ball 0 R := closedBall_subset_ball hS
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hF
    (closedBall 0 S) hK (isCompact_closedBall _ _)
  have hsmall : ∀ᶠ n in atTop, ∀ w ∈ closedBall 0 S, dist 0 (F n w) < 1 :=
    (Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one
  filter_upwards [hsmall] with n hn
  by_contra! hzn
  have hh := hn (z n) (by simpa using hzn)
  have hp := weight_pos (hz n)
  have hw1 : weight R (z n) ≤ 1 := by
    rw [weight, expNegInvGlue, ite_eq_right (not_le.mpr (sub_pos.mpr (by simpa using hz n))),
      Real.exp_le_one_iff]
    exact neg_nonpos.mpr (inv_nonneg.mpr (by simpa using (show ‖z n‖ ≤ R from
      (show ‖z n‖ < R by simpa using hz n).le)))
  rw [dist_zero_left] at hh
  change ‖g n (z n) / (H n : ℂ)‖ < 1 at hh
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hH n), div_lt_iff₀ (hH n), one_mul, heq n] at hh
  exact (not_lt_of_ge (mul_le_of_le_one_right (norm_nonneg _) hw1)) hh

private theorem rescaled_norm_le {R : ℝ} {z w : ℂ} {g : ℂ → ℂ}
    (hz : z ∈ ball 0 R) (hw : w ∈ ball 0 R) (hg : g z ≠ 0)
    (hm : ‖g w‖ * weight R w ≤ ‖g z‖ * weight R z) :
    ‖g w / g z‖ ≤ Real.exp ((R - ‖w‖)⁻¹ - (R - ‖z‖)⁻¹) := by
  have hpos (x : ℂ) (hx : x ∈ ball 0 R) : 0 < R - ‖x‖ :=
    sub_pos.mpr (by simpa using hx)
  have he (x : ℂ) (hx : x ∈ ball 0 R) :
      weight R x = Real.exp (-(R - ‖x‖)⁻¹) := by
    rw [weight, expNegInvGlue, ite_eq_right (hpos x hx).not_ge]
  rw [he _ hz, he _ hw] at hm
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hg)]
  calc
    ‖g w‖ ≤ (‖g z‖ * Real.exp (-(R - ‖z‖)⁻¹)) / Real.exp (-(R - ‖w‖)⁻¹) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr hm
    _ = _ := by
      rw [mul_div_assoc, ← Real.exp_sub, neg_sub_neg, mul_comm]

private theorem rescaled_uniform_limit {F : ℕ → ℂ → ℂ}
    (hh : ∀ T > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      D12Complex.HolomorphicOn (ball 0 T) (F n) ∧ ∀ w ∈ ball 0 T, ‖F n w‖ ≤ M)
    (h0 : ∀ n, F n 0 = 1)
    {B : ℂ → ℕ → ℝ} (hB : ∀ w, Tendsto (B w) atTop (𝓝 (Real.exp w.re)))
    (hle : ∀ w, ∀ᶠ n in atTop, ‖F n w‖ ≤ B w n) :
    TendstoLocallyUniformlyOn F Complex.exp atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let T := max S 0 + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hKT : K ⊆ ball 0 T := by
    intro w hw
    have hw' := hS w hw
    simp only [id_eq] at hw'
    rw [mem_ball, dist_zero_right]
    dsimp [T]
    linarith [le_max_left S 0]
  obtain ⟨M, hM, hev⟩ := hh T hT
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly (fun n (w : K) => F n w) (fun w : K => Complex.exp w) atTop
  apply (UniformFun.tendsto_iff_tendstoUniformly
    (F := fun n => UniformFun.ofFun (fun w : K => F n w))
    (f := UniformFun.ofFun (fun w : K => Complex.exp w))).mp
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hev)
  let G := fun n => F (ns (n + N))
  have hG (n : ℕ) := hN (n + N) (by omega)
  have hGt : Tendsto (fun n => ns (n + N)) atTop atTop :=
    hns.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id)
  obtain ⟨ψ, f, hψ, hf, hlim⟩ :=
    D12Complex.HolomorphicCompactness.subsequence_holomorphic_limit
      (ball 0 T) (range G) isOpen_ball
      (by rintro _ ⟨n, rfl⟩; exact (hG n).1)
      (by
        intro L hL hLT
        refine ⟨M, hM, ?_⟩
        rintro _ ⟨n, rfl⟩ w hw
        exact (hG n).2 w (hLT hw))
      G (fun n => mem_range_self n)
  have hindex := hGt.comp hψ.tendsto_atTop
  have hz : f 0 = 1 := tendsto_nhds_unique (hlim.tendsto_at (mem_ball_self hT))
    (by simp [G, h0])
  have hb (w : ℂ) (hw : w ∈ ball 0 T) : ‖f w‖ ≤ Real.exp w.re :=
    le_of_tendsto_of_tendsto (hlim.tendsto_at hw).norm ((hB w).comp hindex) (hindex.eventually (hle w))
  let Q := fun w => f w / Complex.exp w
  have hQ : DifferentiableOn ℂ Q (ball 0 T) := by
    intro w hw
    exact (((hf.2 w hw).div (Complex.differentiable_exp w) (Complex.exp_ne_zero w))).differentiableWithinAt
  have hQ0 : Q 0 = 1 := by simp [Q, hz]
  have hQmax : IsMaxOn (norm ∘ Q) (ball 0 T) 0 := by
    intro w hw
    change ‖Q w‖ ≤ ‖Q 0‖
    rw [hQ0, norm_one]
    dsimp only [Q]
    rw [norm_div, Complex.norm_exp, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact hb w hw
  have hQeq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) T).isPreconnected isOpen_ball hQ (mem_ball_self hT) hQmax
  have heq : EqOn f Complex.exp (ball 0 T) := by
    intro w hw
    have h := hQeq hw
    change (f w / Complex.exp w) = Q 0 at h
    rwa [hQ0, div_eq_iff (Complex.exp_ne_zero _), one_mul] at h
  refine ⟨fun n => ψ n + N, ?_⟩
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      (hlim.congr_right heq) K hKT hK)

private theorem rescale_at_weighted_maxima {R : ℝ} (hR : 0 < R) {g : ℕ → ℂ → ℂ}
    {z : ℕ → ℂ} (hz : ∀ n, 0 < ‖z n‖) (hint : ∀ n, ‖z n‖ < R)
    (hlim : Tendsto (fun n => ‖z n‖) atTop (𝓝 R))
    (hhol : ∀ n, D12Complex.HolomorphicOn (ball 0 R) (g n))
    (hne : ∀ n, g n (z n) ≠ 0)
    (hm : ∀ n w, w ∈ ball 0 R → ‖g n w‖ * weight R w ≤ ‖g n (z n)‖ * weight R (z n)) :
    TendstoLocallyUniformlyOn
      (fun n u => g n (z n + radialScale R (z n) * u) / g n (z n)) Complex.exp atTop univ := by
  let F := fun n u => g n (z n + radialScale R (z n) * u) / g n (z n)
  let B := fun u n => Real.exp ((R - ‖z n + radialScale R (z n) * u‖)⁻¹ - (R - ‖z n‖)⁻¹)
  apply rescaled_uniform_limit (F := F) (B := B)
  · intro T hT
    refine ⟨Real.exp (2 * T), (Real.exp_pos _).le, ?_⟩
    filter_upwards [radial_disk hz hint hlim T] with n hn
    let ρ := R - ‖z n‖
    have hp : 0 < ρ := sub_pos.mpr (hint n)
    have hw (u : ℂ) (hu : u ∈ ball 0 T) : z n + radialScale R (z n) * u ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      have h := hn u (by simpa using (le_of_lt (show ‖u‖ < T by simpa using hu)))
      linarith
    refine ⟨⟨isOpen_ball, fun u hu => ?_⟩, fun u hu => ?_⟩
    · have hA : DifferentiableAt ℂ (fun w : ℂ => z n + radialScale R (z n) * w) u :=
        (differentiableAt_const _).add (differentiableAt_id.const_mul _)
      exact (((hhol n).2 _ (hw u hu)).comp u hA).div_const _
    · refine (rescaled_norm_le (by simpa using hint n) (hw u hu) (hne n)
        (hm _ _ (hw u hu))).trans (Real.exp_le_exp.mpr ?_)
      let s := ‖z n + radialScale R (z n) * u‖
      have hd : ρ / 2 ≤ R - s := by
        have h := hn u (show ‖u‖ ≤ T from (show ‖u‖ < T by simpa using hu).le)
        change s ≤ R - ρ / 2 at h
        linarith
      have hs : 0 < R - s := (half_pos hp).trans_le hd
      have ht : s - ‖z n‖ ≤ ρ ^ 2 * T := by
        have h := norm_add_le (z n) (radialScale R (z n) * u)
        rw [norm_mul, norm_radialScale R (hz n)] at h
        have hmul := mul_le_mul_of_nonneg_left
          (show ‖u‖ ≤ T from (show ‖u‖ < T by simpa using hu).le) (sq_nonneg ρ)
        change s ≤ ‖z n‖ + ρ ^ 2 * ‖u‖ at h
        linarith
      change (R - s)⁻¹ - ρ⁻¹ ≤ 2 * T
      have he : (R - s)⁻¹ - ρ⁻¹ = (s - ‖z n‖) / ((R - s) * ρ) := by
        field_simp [hs.ne', hp.ne']
        dsimp [ρ]
        ring
      rw [he, div_le_iff₀ (mul_pos hs hp)]
      refine ht.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg (by positivity : 0 ≤ 2 * T) hp.le)]
  · intro n
    simp [F, hne n]
  · intro u
    exact Real.continuous_exp.continuousAt.tendsto.comp (radial_reciprocal_limit hR hz hint hlim u)
  · intro u
    filter_upwards [radial_disk hz hint hlim ‖u‖] with n hn
    have hp := sub_pos.mpr (hint n)
    have hw : z n + radialScale R (z n) * u ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      linarith [hn u le_rfl]
    exact rescaled_norm_le (by simpa using hint n) hw (hne n) (hm _ _ hw)

private theorem small_rescaled_step {R : ℝ}
    {domains : ℕ → Set ℂ} {g : ℕ → ℂ → ℂ} {z b : ℕ → ℂ}
    (hz : ∀ n, z n ∈ closedBall 0 R) (hne : ∀ n, g n (z n) ≠ 0)
    (hh : ∀ᶠ n in atTop, D12Complex.HolomorphicOn (domains n) (g n))
    (hg : LimitSpec.TendstoLocallyUniformlyOn atTop dist domains g univ (fun _ => 0))
    (hU : ∀ᶠ n in atTop, MapsTo (fun w => z n + b n * w) (ball 0 1) (domains n))
    (hF : TendstoLocallyUniformlyOn
      (fun n w => g n (z n + b n * w) / g n (z n)) Complex.exp atTop univ) :
    Tendsto (fun n => ‖g n (z n) / b n‖) atTop (𝓝 0) := by
  let F := fun n w => g n (z n + b n * w) / g n (z n)
  have hg' : TendstoLocallyUniformlyOn g (fun _ => (0 : ℂ)) atTop (ball 0 (R + 1)) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K _ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hg.2 K hK (subset_univ K) ε hε] with n hn x hx
    rw [dist_comm]
    exact hn x hx
  have hgd : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball 0 (R + 1)) := by
    filter_upwards [hh, hg.1 (closedBall 0 (R + 1)) (isCompact_closedBall _ _) (subset_univ _)]
      with n hn hsub w hw
    exact (hn.2 w (hsub (ball_subset_closedBall hw))).differentiableWithinAt
  have hd := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    (hg'.deriv hgd isOpen_ball) (closedBall 0 R) (closedBall_subset_ball (by linarith))
    (isCompact_closedBall _ _)
  have hdz : Tendsto (fun n => deriv (g n) (z n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hd) ε hε] with n hn
    simpa [dist_comm] using hn (z n) (hz n)
  have hfd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (ball 0 1) := by
    filter_upwards [hh, hU] with n hn hs w hw
    have ha : DifferentiableAt ℂ (fun x : ℂ => z n + b n * x) w :=
      (differentiableAt_const _).add (differentiableAt_id.const_mul _)
    exact (((hn.2 _ (hs hw)).comp w ha).div_const _).differentiableWithinAt
  have hdF := (hF.mono (subset_univ (ball (0 : ℂ) 1))).deriv hfd isOpen_ball
  have hdF0 := hdF.tendsto_at (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have hdF' : Tendsto (fun n => deriv (F n) 0) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Complex.deriv_exp, Complex.exp_zero] using hdF0
  have hh' : Tendsto (fun n => deriv (g n) (z n) / deriv (F n) 0) atTop (𝓝 0) := by
    change Tendsto ((fun n => deriv (g n) (z n)) / (fun n => deriv (F n) 0)) atTop (𝓝 0)
    simpa only [zero_div] using hdz.div hdF' one_ne_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  refine hh'.congr' ?_
  filter_upwards [hh, hU, hdF'.eventually_ne one_ne_zero] with n hn hs hdn
  have hzn : z n ∈ domains n := by simpa using hs (mem_ball_self (by norm_num))
  have ha : HasDerivAt (fun w : ℂ => z n + b n * w) (b n) 0 := by
    exact (hasDerivAt_const_mul (x := (0 : ℂ)) (b n)).const_add (z n)
  have hhder : deriv (F n) 0 = deriv (g n) (z n) * b n / g n (z n) := by
    have h : HasDerivAt (g n) (deriv (g n) (z n)) (z n + b n * 0) := by
      simpa using (hn.2 _ hzn).hasDerivAt
    have hj := h.comp 0 ha
    simpa [F, Function.comp_def] using (hj.div_const (g n (z n))).deriv
  rw [hhder] at hdn ⊢
  have hprod : deriv (g n) (z n) * b n ≠ 0 := (div_ne_zero_iff.mp hdn).1
  field_simp [hne n, (mul_ne_zero_iff.mp hprod).1, (mul_ne_zero_iff.mp hprod).2]

/-- Failure of boundedness of the normalized displacements gives an exponential
limit after rescaling near the boundary of a fixed disk. -/
theorem exponentialRescaling : RtGrowthSpec.exponentialRescaling_type := by
  intro domains g θ hhol hg hθ _ boundedOn htest hfail
  dsimp only [boundedOn] at htest hfail
  obtain ⟨a, r, hr, htest⟩ := htest
  push Not at hfail
  obtain ⟨K, hK, _, hunbdd⟩ := hfail
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R := max S (‖a‖ + r) + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right S (‖a‖ + r), norm_nonneg a]
  have hSR : S < R := by dsimp [R]; linarith [le_max_left S (‖a‖ + r)]
  have hTK : ball a r ⊆ ball 0 R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    have hh := norm_add_le (w - a) a
    rw [sub_add_cancel] at hh
    dsimp [R]
    linarith [le_max_right S (‖a‖ + r)]
  let c := expNegInvGlue (R - S)
  have hc : 0 < c := expNegInvGlue.pos_of_pos (sub_pos.mpr hSR)
  have hgood : ∀ᶠ n in atTop, D12Complex.HolomorphicOn (domains n) (g n) ∧
      closedBall 0 (R + 1) ⊆ domains n ∧ 0 < θ n := by
    filter_upwards [hhol, hg.1 (closedBall 0 (R + 1)) (isCompact_closedBall _ _) (subset_univ _), hθ]
      with n hn hd ht
    exact ⟨hn.2, hd, ht⟩
  let P := fun k n =>
    D12Complex.HolomorphicOn (domains n) (g n) ∧ closedBall 0 (R + 1) ⊆ domains n ∧
    0 < θ n ∧ ∃ w ∈ K, ((k : ℝ) + 1) / c < ‖g n w / (θ n : ℂ)‖
  have hsel (k N : ℕ) : ∃ n > N, P k n := by
    have hev := hunbdd (((k : ℝ) + 1) / c)
    have hfreq : ∃ᶠ n in atTop, P k n := by
      refine (hev.and_eventually hgood).mono ?_
      rintro n ⟨⟨w, hw, hb⟩, hgn, hd, ht⟩
      exact ⟨hgn, hd, ht, w, hw, hb⟩
    obtain ⟨n, hn, hp⟩ := frequently_atTop.mp hfreq (N + 1)
    exact ⟨n, by omega, hp⟩
  obtain ⟨φ, hφ, hP⟩ := select_increasing hsel
  have hcD (n : ℕ) : closedBall 0 R ⊆ domains (φ n) :=
    (closedBall_subset_closedBall (by linarith)).trans (hP n).2.1
  have hdata (n : ℕ) :
      ∃ z ∈ ball 0 R, 0 < ‖g (φ n) z‖ * weight R z ∧
        ((n : ℝ) + 1) * θ (φ n) ≤ ‖g (φ n) z‖ * weight R z ∧
        ∀ w ∈ closedBall 0 R, ‖g (φ n) w‖ * weight R w ≤ ‖g (φ n) z‖ * weight R z := by
    obtain ⟨hh, hd, ht, w, hw, hb⟩ := hP n
    have hwS : w ∈ closedBall 0 S := by simpa using hS w hw
    have hwR := closedBall_subset_ball hSR hwS
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    change ((n : ℝ) + 1) / c < ‖g (φ n) w / (θ (φ n) : ℂ)‖ at hb
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      div_lt_div_iff₀ hc ht] at hb
    have hne : g (φ n) w ≠ 0 := by
      intro he
      rw [he, norm_zero, zero_mul] at hb
      exact (not_lt_of_ge (mul_nonneg hnpos.le ht.le)) hb
    obtain ⟨z, hz, hp, hm⟩ := weighted_maximum
      (fun x hx => (hh.2 x (hcD n hx)).continuousAt.continuousWithinAt) hwR hne
    refine ⟨z, hz, hp, hb.le.trans ?_, hm⟩
    exact (mul_le_mul_of_nonneg_left (weight_lower hwS) (norm_nonneg _)).trans
      (hm w (ball_subset_closedBall hwR))
  choose z hz hp hlarge hm using hdata
  let H := fun n => ‖g (φ n) (z n)‖ * weight R (z n)
  have hholR (n : ℕ) : D12Complex.HolomorphicOn (ball 0 R) (g (φ n)) :=
    ⟨isOpen_ball, fun w hw => (hP n).1.2 w (hcD n (ball_subset_closedBall hw))⟩
  have htest' (w : ℂ) (hw : w ∈ ball a r) :
      ∃ C : ℝ, ∀ᶠ n in atTop, ‖g (φ n) w / (θ (φ n) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := htest {w} isCompact_singleton (singleton_subset_iff.mpr hw)
    exact ⟨C, hφ.tendsto_atTop.eventually (hC.mono fun n hn => hn w (mem_singleton w))⟩
  have hzlim := weighted_centers_tendsto hr hTK hholR (fun n => (hP n).2.2.1)
    hp hlarge htest' hz (fun _ => rfl) hm
  have he := (tendsto_order.mp hzlim).1 0 hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let shift := fun n : ℕ => n + N
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  let ψ := φ ∘ shift
  let ζ := z ∘ shift
  let b := fun n => radialScale R (ζ n)
  have hψ := hφ.comp hshift
  have hζlim := hzlim.comp hshift.tendsto_atTop
  have hζ (n : ℕ) : 0 < ‖ζ n‖ := hN (n + N) (by omega)
  have hζR (n : ℕ) : ‖ζ n‖ < R := by
    simpa [ζ, Function.comp_def] using hz (shift n)
  have hζD (n : ℕ) : ζ n ∈ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right]
    exact (hζR n).le
  have hne (n : ℕ) : g (ψ n) (ζ n) ≠ 0 := by
    intro h
    have hpos := hp (shift n)
    change g (φ (shift n)) (z (shift n)) = 0 at h
    simp [h] at hpos
  have hlim := rescale_at_weighted_maxima hR hζ hζR hζlim
    (fun n => hholR (shift n)) hne
    (fun n w hw => hm (shift n) w (ball_subset_closedBall hw))
  have hball (T : ℝ) : ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ T →
      ζ n + b n * u ∈ domains (ψ n) := by
    filter_upwards [radial_disk hζ hζR hζlim T] with n hn u hu
    apply hcD (shift n)
    rw [mem_closedBall, dist_zero_right]
    have hρ := sub_pos.mpr (hζR n)
    linarith [hn u hu]
  have hgψ : LimitSpec.TendstoLocallyUniformlyOn atTop dist
      (domains ∘ ψ) (g ∘ ψ) univ (fun _ => 0) :=
    ⟨fun K hK hu => hψ.tendsto_atTop.eventually (hg.1 K hK hu),
      fun K hK hu ε hε => hψ.tendsto_atTop.eventually (hg.2 K hK hu ε hε)⟩
  refine ⟨R, ψ, ζ, b, hR, hψ, fun n => ⟨hcD (shift n) (hζD n), hζ n, hζR n,
    hne n, rfl⟩, hζlim, ⟨?_, ?_⟩, ?_⟩
  · intro L hL _
    obtain ⟨T, hT⟩ := hL.exists_bound_of_continuousOn (continuous_id.continuousOn)
    filter_upwards [hball T] with n hn u hu
    exact hn u (hT u hu)
  · intro L hL hLU ε hε
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hlim L hLU hL
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh ε hε] with n hn u hu
    rw [dist_comm]
    exact hn u hu
  · exact small_rescaled_step hζD hne
      (Eventually.of_forall fun n => (hP (shift n)).1) hgψ
      ((hball 1).mono fun n hn u hu => hn u (by
        rw [mem_ball, dist_zero_right] at hu
        exact hu.le)) hlim

end

end YeChenII
