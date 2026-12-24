import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontalLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVertical
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

noncomputable section

open Filter Set Function MeasureTheory D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.M131
open Specs.YeChenExp.MHorizontal.HorizontalChart (B w)

open private chart_deriv_ne_zero normalized_chart_properties from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
open private component_nonconstant pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem leftHalfPlane_isDomain : IsDomain leftHalfPlane := by
  have h : (-1 : ℂ) ∈ leftHalfPlane := by change (-1 : ℂ).re < 0; norm_num
  exact ⟨⟨-1, h⟩, isOpen_lt Complex.continuous_re continuous_const,
    (convex_halfSpace_lt Complex.reLm.isLinear 0).isPreconnected⟩

private theorem horizontalChartDomain_real (s : ℝ) (hs : 0 ≤ s) :
    horizontalChartDomain (ENNReal.ofReal s) =
      Metric.ball (⟨-Real.cosh s, 0⟩ : ℂ) (Real.sinh s) := by
  have h := (hyperbolicBall_halfPlane 0 (-1) s hs).1 (by norm_num)
  simpa [horizontalChartDomain, Specs.YeChenExp.MHorizontal.horizontalChartDomain,
    leftHalfPlane, Specs.YeChenExp.MHorizontal.leftHalfPlane, Specs.YeChenExp.Base.disk] using h

private theorem horizontalChartDomain_mono : Monotone horizontalChartDomain :=
  fun _ _ h _ hz => lt_of_lt_of_le hz h

private theorem eventually_subset_horizontalChartDomain {S : ℕ → ℝ≥0∞}
    (hS : Tendsto S atTop (𝓝 ⊤)) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ leftHalfPlane) :
    ∀ᶠ n in atTop, K ⊆ horizontalChartDomain (S n) := by
  let O (n : ℕ) := horizontalChartDomain (ENNReal.ofReal n)
  have hOpen (n : ℕ) : IsOpen (O n) := by
    dsimp [O]
    rw [horizontalChartDomain_real _ (Nat.cast_nonneg _)]
    exact Metric.isOpen_ball
  have hcover : K ⊆ ⋃ n, O n := by
    intro z hz
    have hz' : z.re < 0 := hKH hz
    have hlim : Tendsto (fun n : ℕ => Real.exp n / 2) atTop atTop :=
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop ((z.re ^ 2 + z.im ^ 2 + 1) / (-2 * z.re))).exists
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change z ∈ horizontalChartDomain (ENNReal.ofReal (n : ℝ))
    rw [horizontalChartDomain_real _ (Nat.cast_nonneg _), Metric.mem_ball, Complex.dist_eq]
    have hn' : (z.re ^ 2 + z.im ^ 2 + 1) / (-2 * z.re) < Real.cosh n := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(n : ℝ))]
    have hmul := (div_lt_iff₀ (by linarith : 0 < -2 * z.re)).mp hn'
    have hs := Real.sinh_nonneg_iff.mpr (Nat.cast_nonneg n)
    rw [← sq_lt_sq₀ (norm_nonneg _) hs, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sub_zero]
    nlinarith [Real.cosh_sq_sub_sinh_sq (n : ℝ)]
  obtain ⟨n, hn⟩ := hK.elim_directed_cover O hOpen hcover
    (Monotone.directed_le (show Monotone O from fun a b hab =>
      horizontalChartDomain_mono (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hab))))
  have hfinite : ENNReal.ofReal (n : ℝ) < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hlarge : ∀ᶠ i in atTop, ENNReal.ofReal (n : ℝ) < S i :=
    hS.eventually (lt_mem_nhds hfinite)
  exact hlarge.mono fun _ hi =>
    hn.trans (horizontalChartDomain_mono hi.le)

private theorem uniformDiskError_const {μ : ℂ → ℂ} {x : ℂ} (hx : IsLebesguePoint μ x) :
    UniformDiskError μ (fun _ => x) := by
  obtain ⟨⟨r, hr, hint⟩, hlim⟩ := hx
  intro ε hε
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), meanNormError μ x t < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨min r δ, lt_min hr hδ, fun n t ht htr => ?_⟩
  have htδ : t ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htr.trans_le (min_le_right r δ)
  have hterr := hsub htδ ht
  have hi : IntegrableOn (fun z => μ z - μ x) (disk x t) planeArea :=
    (hint.mono_set (Metric.ball_subset_ball (htr.le.trans (min_le_left r δ)))).sub
      (integrableOn_const (measure_ball_lt_top.ne))
  change (∫ z in disk x t, ‖μ z - μ x‖ ∂planeArea) / (Real.pi * t ^ 2) < ε at hterr
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.pi * t ^ 2 * ε) |>.2
    (by simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < Real.pi * t ^ 2)).mp hterr)

private abbrev horizontalAffine {c : Parameter} {x : ℂ} (A : HorizontalChart c x) (z : ℂ) :=
  (A.h : ℂ) + (B A : ℂ) * z + Complex.I * ((w A).im : ℂ)

private theorem horizontal_iterate_eq {c : Parameter} {x : ℂ} (A : HorizontalChart c x) :
    EqOn ((f c)^[A.k + 1] ∘ A.P) (f c ∘ horizontalAffine A) (horizontalChartDomain A.S) := by
  intro z hz
  simp only [comp_apply]
  rw [iterate_succ_apply']
  exact congrArg (f c) (A.lift_eq z hz)

private theorem horizontal_returns_zero {c : Parameter} {x : ℂ} (A : ℕ → HorizontalChart c x)
    (hh : Tendsto (fun n => (A n).h) atTop atBot)
    (hB : Tendsto (fun n => B (A n)) atTop atTop)
    (hS : Tendsto (fun n => (A n).S) atTop (𝓝 ⊤)) :
    TendstoLocallyUniformlyOn (fun n => (f c)^[((A n).k + 1)] ∘ (A n).P)
      (fun _ => 0) atTop leftHalfPlane := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact leftHalfPlane_isDomain.2.1).2
  intro K hKH hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hbound : Tendsto (fun n => ‖(c : ℂ)‖ * Real.exp (A n).h) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hh).const_mul ‖(c : ℂ)‖
  filter_upwards [eventually_subset_horizontalChartDomain hS hK hKH, hB.eventually_ge_atTop 0,
    hbound.eventually (gt_mem_nhds hε)] with n hn hb he z hz
  have hz' : z.re < 0 := hKH hz
  rw [horizontal_iterate_eq (A n) (hn hz)]
  simp only [dist_zero_left, comp_apply, f, norm_mul, Complex.norm_exp]
  apply lt_of_le_of_lt ?_ he
  gcongr
  simp [horizontalAffine, Complex.mul_re]
  exact mul_nonpos_of_nonneg_of_nonpos hb hz'.le

private theorem horizontal_pullbacks_ae {c : Parameter} {x : ℂ} (A : HorizontalChart c x)
    {μ : ℂ → ℂ} (hμ : InvariantCoefficient (f c) μ) :
    pullback (f c ∘ horizontalAffine A) μ =ᵐ[planeArea.restrict (horizontalChartDomain A.S)]
      pullback A.P μ := by
  let O := horizontalChartDomain A.S
  let p := A.P
  let F := f c
  have hc (j : ℕ) : ConformalOn univ (F^[j]) := iterate_conformal c.property j
  have hF : ConformalOn univ F := by simpa using hc 1
  have hiter : pullback (F^[A.k + 1]) μ =ᵐ[planeArea.restrict univ] μ :=
    invariant_pullback_iterate univ F μ hF.1 (component_nonconstant hF.1.1 hF.2)
      (mapsTo_univ _ _) (by rw [Measure.restrict_univ]; exact hμ) (A.k + 1)
  have hp : HolomorphicOn O p := A.univalent.1
  have he := pullback_congr_ae O univ p _ _ hp
    (component_nonconstant hp.1 fun z hz => chart_deriv_ne_zero A.univalent hz)
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) hiter
  have heq : pullback (f c ∘ horizontalAffine A) μ =ᵐ[planeArea.restrict O]
      pullback p (pullback (F^[A.k + 1]) μ) := by
    apply (ae_restrict_iff' hp.1.measurableSet).2
    exact Eventually.of_forall fun z hz =>
      ((pullback_eqOn_of_eqOn hp.1 (horizontal_iterate_eq A)) hz).symm.trans
        (pullback_comp O univ p (F^[A.k + 1]) μ hp (hc _).1 (mapsTo_univ _ _) hz)
  exact heq.trans he

private abbrev verticalShift (t : ℝ) (z : ℂ) := z + (t : ℂ) * Complex.I

private theorem verticalShift_hasDerivAt (t : ℝ) (z : ℂ) :
    HasDerivAt (verticalShift t) 1 z :=
  (hasDerivAt_id z).add_const _

private theorem rounded_periods {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) (t : ℝ) :
    ∃ (j : ℕ → ℤ) (s : ℕ → ℝ), Tendsto s atTop (𝓝 t) ∧
      ∀ᶠ n in atTop, B n * s n = (j n : ℝ) * (2 * Real.pi) := by
  let p (n : ℕ) := 2 * Real.pi / B n
  let j (n : ℕ) := ⌊t / p n⌋
  let s (n : ℕ) := (j n : ℝ) * p n
  have hπ : 0 < 2 * Real.pi := by positivity
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa [p, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hB).const_mul (2 * Real.pi)
  refine ⟨j, s, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [hp.eventually (gt_mem_nhds hε), hB.eventually_gt_atTop 0] with n hn hb
    have hpn : 0 < p n := div_pos hπ hb
    have hle := (le_div_iff₀ hpn).mp (Int.floor_le (t / p n))
    have hlt := (div_lt_iff₀ hpn).mp (Int.lt_floor_add_one (t / p n))
    rw [Real.dist_eq, abs_of_nonpos (show s n - t ≤ 0 from sub_nonpos.mpr hle)]
    dsimp [s, j]
    linarith
  · filter_upwards [hB.eventually_gt_atTop 0] with n hn
    dsimp [s, p]
    field_simp

private theorem horizontal_period {c : Parameter} {x : ℂ} (A : HorizontalChart c x)
    {s : ℝ} {j : ℤ} (hs : B A * s = (j : ℝ) * (2 * Real.pi)) :
    (f c ∘ horizontalAffine A) ∘ verticalShift s = f c ∘ horizontalAffine A := by
  funext z
  apply (f_eq_iff c.property _ _).2
  refine ⟨j, ?_⟩
  have hsc : (B A : ℂ) * (s : ℂ) = (j : ℂ) * (2 * (Real.pi : ℂ)) := by exact_mod_cast hs
  change horizontalAffine A (verticalShift s z) =
    horizontalAffine A z + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  dsimp [horizontalAffine, verticalShift]
  rw [mul_add, ← mul_assoc, hsc]
  ring

private theorem horizontal_period_ae {c : Parameter} {x : ℂ} (A : HorizontalChart c x)
    {μ : ℂ → ℂ} (hμ : InvariantCoefficient (f c) μ)
    {s : ℝ} {j : ℤ} (hs : B A * s = (j : ℝ) * (2 * Real.pi)) :
    let O := horizontalChartDomain A.S
    let W := O ∩ verticalShift s ⁻¹' O
    pullback (verticalShift s) (pullback A.P μ) =ᵐ[planeArea.restrict W] pullback A.P μ := by
  intro O W
  let F := f c ∘ horizontalAffine A
  let T := verticalShift s
  have hO : IsOpen O := A.univalent.1.1
  have hT (z : ℂ) := verticalShift_hasDerivAt s z
  have hW : IsOpen W :=
    hO.inter ((continuous_id.add continuous_const).isOpen_preimage O hO)
  have hThol : HolomorphicOn W T := ⟨hW, fun z _ => (hT z).differentiableAt⟩
  have hFhol : HolomorphicOn univ F := ⟨isOpen_univ, fun z _ =>
    (hasDerivAt_f c (horizontalAffine A z)).differentiableAt.comp z
      ((((hasDerivAt_id z).const_mul (B A : ℂ)).const_add (A.h : ℂ)).add_const _).differentiableAt⟩
  have he := horizontal_pullbacks_ae A hμ
  have ht := pullback_congr_ae W O T _ _ hThol
    (component_nonconstant hW (fun z _ => by rw [(hT z).deriv]; exact one_ne_zero))
    hO.measurableSet.nullMeasurableSet (fun _ hz => hz.2) he
  have hper := pullback_comp W univ T F μ hThol hFhol (mapsTo_univ _ _)
  rw [horizontal_period A hs] at hper
  have hper' : pullback T (pullback F μ) =ᵐ[planeArea.restrict W] pullback F μ :=
    (ae_restrict_iff' hW.measurableSet).2 (Eventually.of_forall fun z hz => (hper hz).symm)
  exact ht.symm.trans (hper'.trans
    (he.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))))

private theorem verticalShift_converges {l : Filter ℕ} {s : ℕ → ℝ} {t : ℝ}
    (hs : Tendsto s l (𝓝 t)) {W : ℕ → Set ℂ} (hW : ∀ n, IsOpen (W n))
    (hsub : ∀ K : Set ℂ, IsCompact K → K ⊆ leftHalfPlane → ∀ᶠ n in l, K ⊆ W n) :
    HolomorphicConvergesOn l W leftHalfPlane (fun n => verticalShift (s n)) (verticalShift t) := by
  refine ⟨⟨leftHalfPlane_isDomain.2.1, fun z _ => (verticalShift_hasDerivAt t z).differentiableAt⟩,
    Eventually.of_forall fun n => ⟨hW n, fun z _ => (verticalShift_hasDerivAt (s n) z).differentiableAt⟩,
    fun K hK hKH => ⟨hsub K hK hKH, Metric.tendstoUniformlyOn_iff.mpr ?_⟩⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hs ε hε] with n hn z hz
  simpa [verticalShift, dist_add_left, Complex.dist_eq, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
    Real.dist_eq, abs_sub_comm t (s n)] using hn

private theorem verticalShift_exhausts {l : Filter ℕ} {s : ℕ → ℝ} {t : ℝ} {O : ℕ → Set ℂ}
    (hs : Tendsto s l (𝓝 t))
    (hO : ∀ K : Set ℂ, IsCompact K → K ⊆ leftHalfPlane → ∀ᶠ n in l, K ⊆ O n) {K : Set ℂ}
    (hK : IsCompact K) (hKH : K ⊆ leftHalfPlane) :
    ∀ᶠ n in l, K ⊆ O n ∩ verticalShift (s n) ⁻¹' O n := by
  let L := (fun p : ℂ × ℝ => verticalShift p.2 p.1) '' (K ×ˢ Set.Icc (t - 1) (t + 1))
  have hL : IsCompact L := (hK.prod isCompact_Icc).image
    (by unfold verticalShift; fun_prop)
  have hLH : L ⊆ leftHalfPlane := by
    rintro _ ⟨⟨z, u⟩, hz, rfl⟩
    change (verticalShift u z).re < 0
    simpa [verticalShift, Complex.mul_re] using (show z.re < 0 from hKH hz.1)
  have hint : Set.Icc (t - 1) (t + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hO K hK hKH, hO L hL hLH, hs.eventually hint] with n hn hm hu z hz
  exact ⟨hn hz, hm ⟨(z, s n), ⟨hz, hu⟩, rfl⟩⟩

private theorem limit_horizontal_pullback_affine {l : Filter ℕ} [l.NeBot]
    {c : Parameter} {x : ℂ} (A : ℕ → HorizontalChart c x)
    {μ Q : ℂ → ℂ} {ω : ℂ} (hμ : InvariantCoefficient (f c) μ)
    (hB : Tendsto (fun n => B (A n)) atTop atTop) (hl : l ≤ atTop)
    (hL : PullbackLimit l (fun n => horizontalChartDomain (A n).S) leftHalfPlane
      (fun n => (A n).P) (-1) μ Q ω) :
    ∃ a b : ℂ, EqOn Q (fun z => a * z + b) leftHalfPlane := by
  have heH : leftHalfPlane = {z : ℂ | 0 < (-1 : ℝ) * z.re} := by
    ext z
    change z.re < 0 ↔ 0 < (-1 : ℝ) * z.re
    rw [neg_one_mul, neg_pos]
  rw [heH]
  apply affine_of_vertical_translation_invariance (-1) (Or.inr rfl) Q ω ⊤
  · rw [← heH]
    exact hL.1
  · exact hL.2.2.2.1
  · simp
  intro t _
  rw [← heH]
  obtain ⟨j, s, hs, hj⟩ := rounded_periods hB t
  let O (n : ℕ) := horizontalChartDomain (A n).S
  let W (n : ℕ) := O n ∩ verticalShift (s n) ⁻¹' O n
  let ν (n : ℕ) := pullback (A n).P μ
  let g := limitCoefficient Q ω
  have hν : LocallyL1ConvergesOn l O leftHalfPlane ν g := hL.2.2.2.2
  have ho (n : ℕ) : IsOpen (O n) := (A n).univalent.1.1
  have hw (n : ℕ) : IsOpen (W n) :=
    (ho n).inter ((continuous_id.add continuous_const).isOpen_preimage _ (ho n))
  have hs' := hs.mono_left hl
  have hc := verticalShift_converges hs' hw
    (fun K hk hkh => verticalShift_exhausts hs' (fun _ hK hKH => ((hν hK hKH).2.1).mono fun _ h => h.1) hk hkh)
  have hmaps : MapsTo (verticalShift t) leftHalfPlane leftHalfPlane := by
    intro z hz
    change (verticalShift t z).re < 0
    simpa [verticalShift, Complex.mul_re] using (show z.re < 0 from hz)
  have hconv := pullback_locallyL1_of_conformal l W O leftHalfPlane leftHalfPlane
    (fun n => verticalShift (s n)) (verticalShift t) ν g hc
    (fun z _ => by rw [(verticalShift_hasDerivAt t z).deriv]; exact one_ne_zero)
    leftHalfPlane_isDomain.2.1 hmaps hν
  apply ae_invariance_of_locallyL1 l W O leftHalfPlane leftHalfPlane
    (fun n => verticalShift (s n)) (verticalShift t) ν g
    leftHalfPlane_isDomain.2.1 (Subset.rfl) hν hconv
  filter_upwards [hl hj] with n hn
  have hWO : W n ⊆ O n := inter_subset_left
  rw [inter_eq_left.mpr hWO]
  exact horizontal_period_ae (A n) hμ hn

private theorem deriv_tendsto_of_compactConvergesOn {l : Filter ℕ} {O : ℕ → Set ℂ}
    {P : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {z : ℂ} (hz : z ∈ leftHalfPlane)
    (hp : ∀ᶠ n in l, HolomorphicOn (O n) (P n))
    (hc : CompactConvergesOn l O leftHalfPlane P Q) :
    Tendsto (fun n => deriv (P n) z) l (𝓝 (deriv Q z)) := by
  have ho := leftHalfPlane_isDomain.2.1
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have hs : Metric.closedBall z (r / 2) ⊆ leftHalfPlane :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hb : Metric.ball z (r / 2) ⊆ leftHalfPlane := Metric.ball_subset_closedBall.trans hs
  have hcu : TendstoLocallyUniformlyOn P Q l leftHalfPlane :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2 fun K hKH hK => (hc hK hKH).2
  have hpd : ∀ᶠ n in l, DifferentiableOn ℂ (P n) (Metric.ball z (r / 2)) := by
    filter_upwards [hp, (hc (isCompact_closedBall z (r / 2)) hs).1] with n hn hcont w hw
    exact (hn.2 w (hcont (Metric.ball_subset_closedBall hw))).differentiableWithinAt
  exact ((hcu.mono hb).deriv hpd Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self (half_pos hr))

/-- The lifts at each fixed stretch level converge to the mark, and their
complex derivatives are asymptotically equal to the derivative at the mark. -/
theorem horizontal_chart_limit : Specs.YeChenExp.MHorizontalLimit.horizontal_chart_limit_type := by
  intro c x μ hc hx hμ hLeb hunit A hh hB hS N hN
  let O (n : ℕ) := horizontalChartDomain (A n).S
  let P (n : ℕ) := (A n).P
  let v : ℂ := -1
  let a : ℕ → ℂ := fun _ => v
  let m (n : ℕ) := (A n).k + 1
  let z : ℂ := -(N : ℂ)
  have hv : v ∈ leftHalfPlane := by change (-1 : ℂ).re < 0; norm_num
  have hz : z ∈ leftHalfPlane := by
    change (-(N : ℂ)).re < 0
    simpa using (show -N < 0 by linarith)
  have hmark (n : ℕ) : P n (a n) = x := (A n).mark
  have hreturns := horizontal_returns_zero A hh hB hS
  have hdata (l : Filter ℕ) (hl : l ≤ atTop) :
      ChartPullbackData l c O leftHalfPlane P a v m μ := by
    refine ⟨hc, leftHalfPlane_isDomain, hv, fun K hK hKH => hl
      (eventually_subset_horizontalChartDomain hS hK hKH), Eventually.of_forall fun n => (A n).univalent,
      tendsto_const_nhds, Eventually.of_forall fun n => ?_, ⟨‖x‖, Eventually.of_forall fun n => ?_⟩,
      ⟨leftHalfPlane, leftHalfPlane_isDomain.2.1, hv,
        Or.inl (fun u hu y hy => by
          obtain ⟨t, ht, he⟩ := hreturns u hu y hy
          exact ⟨t, ht, hl he⟩)⟩,
      hμ.1.1, fun n => ?_, ?_⟩
    · simpa only [hmark] using hx
    · simp only [hmark, le_refl]
    · simpa only [hmark] using hunit
    · simpa only [hmark] using uniformDiskError_const hLeb
  have hLimits (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
      Tendsto (fun n => P n z) u (𝓝 x) ∧
        Tendsto (fun n => deriv (P n) z / deriv (P n) v) u (𝓝 1) := by
    let U : FreeUltrafilter := ⟨u, hu⟩
    let l := freeFilter U
    have hl : l ≤ atTop := hu
    let : l.NeBot := u.neBot
    have hdata' := hdata l hl
    obtain ⟨Q, ω, hQ, _, hlim⟩ :=
      lebesgue_chart_pullback_ultralimit U c O leftHalfPlane P a v m μ hdata'
    obtain ⟨b, d, hb⟩ := limit_horizontal_pullback_affine A hμ.2 hB hl hlim
    have hderiv (w : ℂ) (hw : w ∈ leftHalfPlane) : deriv Q w = b := by
      have he : Q =ᶠ[𝓝 w] (fun z => b * z + d) :=
        (show ∀ᶠ y in 𝓝 w, y ∈ leftHalfPlane from leftHalfPlane_isDomain.2.1.mem_nhds hw).mono
          fun y hy => hb hy
      rw [he.deriv_eq]
      simp
    have h1 : deriv Q z = 1 := (hderiv z hz).trans ((hderiv v hv).symm.trans hlim.2.2.1)
    have hzero := (lebesgue_chart_pullback l c O leftHalfPlane P a v m μ hdata').1
    have hnorm (w : ℂ) (hw : w ∈ leftHalfPlane) :
        ∀ᶠ n in l, w ∈ O n :=
      ((hQ isCompact_singleton (singleton_subset_iff.mpr hw)).1).mono
        fun _ hn => hn (mem_singleton _)
    have hprop : ∀ᶠ n in l, chartScale P a n ≠ 0 ∧
        UnivalentOn (O n) (normalizedChart P a n) := by
      filter_upwards [hnorm v hv] with n hn
      have h := normalized_chart_properties (O := O) (I := P) (a := a) (A n).univalent hn
      exact ⟨h.1, h.2.1⟩
    have hval := (hQ isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at (mem_singleton z)
    have hval' : Tendsto (fun n => chartScale P a n * normalizedChart P a n z + x)
        l (𝓝 x) := by simpa using (hzero.mul hval).add_const x
    refine ⟨hval'.congr' ?_, ?_⟩
    · filter_upwards [hprop] with n hn
      dsimp [normalizedChart]
      rw [hmark, mul_div_cancel₀ _ hn.1]
      ring
    · have hd := deriv_tendsto_of_compactConvergesOn hz (hprop.mono fun _ hn => hn.2.1) hQ
      rw [h1] at hd
      apply hd.congr'
      filter_upwards [hnorm z hz] with n hn
      exact (((((A n).univalent.1.2 z hn).hasDerivAt.sub_const (P n (a n))).div_const
        (chartScale P a n)).deriv)
  exact ⟨(tendsto_iff_ultrafilter _ _ _).2 fun u hu => (hLimits u hu).1,
    (tendsto_iff_ultrafilter _ _ _).2 fun u hu => (hLimits u hu).2⟩

end YeChenExp
