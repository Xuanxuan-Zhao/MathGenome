import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Metric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicFoundation
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function MeasureTheory InnerProductSpace
open scoped Topology ENNReal ContDiff Laplacian unitInterval ContinuousMap BigOperators
open private analytic_germ chart_inverse_open_preimage density_pos
  chart_inverse_continuous chart_continuous chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private pointed_exists density_eq cover_mapsTo id_norm holContinuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

open private diskDistance_triangle diskDistance_zero diskDistance_continuousAt diskDistance_self
  diskDistance_comm euclidean_le_diskDistance norm_in_artanh inDisk_iff
  phase_for_projection radialPrimitive radialPrimitive_deriv diskAutomorphism_density continuousOn_path_deriv
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz

namespace YeChenII

open GermSpec RadiusSpec LiftSpec MetricSpec SchwarzSpec
open DiskSpec (unitDisk)
open D12Complex.HarmonicFoundation (laplacian_eq_hessian_trace laplacian_comp_analyticAt)

private theorem chartDensity_eq {M : Model} (U : Set M.Point) (c : M.Chart) (z : ℂ) :
    chartDensity U c z = metricDensity U ((chart c).symm z) * density M z := by
  cases M <;> simp [chartDensity, density, CoverdefsSpec.hyperbolicDensityIn, chart]

private theorem metricDensity_pos {M : Model} {U : Set M.Point} {x : M.Point}
    (hU : Hyperbolic U) (hx : x ∈ U) : 0 < metricDensity U x := by
  obtain ⟨p, hp⟩ := pointed_exists hU hx
  rw [density_eq]
  exact div_pos (by norm_num) (pointedDiskCover_radius hp).2

private theorem density_deriv_le {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} (hU : Hyperbolic U) (hV : Hyperbolic V)
    (hf : Holomorphic U f) (hm : MapsTo f U V) {x : M.Point} (hx : x ∈ U)
    (c : M.Chart) (d : N.Chart) (hc : x ∈ (chart c).source)
    (hd : f x ∈ (chart d).source) :
    chartDensity V d (chart d (f x)) * ‖deriv (coordinateMap c d f) (chart c x)‖ ≤
      chartDensity U c (chart c x) := by
  have h := coveringRadius_comp_le hU hV hf hm x hx
  have hp := metricDensity_pos hU hx
  have hq := metricDensity_pos hV (hm hx)
  rw [density_eq] at hp hq
  have hp' : 0 < radius U x := by
    rcases (div_pos_iff.mp hp) with h | h <;> linarith [h.1, h.2]
  have hq' : 0 < radius V (f x) := by
    rcases (div_pos_iff.mp hq) with h | h <;> linarith [h.1, h.2]
  rw [Germs.derivative_norm_in_charts c d hf hx hc hd] at h
  rw [chartDensity_eq, chartDensity_eq, (chart c).left_inv hc, (chart d).left_inv hd,
    density_eq, density_eq]
  have hc' := density_pos M (chart c x)
  rw [div_mul_eq_mul_div] at h
  have hh := (div_le_iff₀ hc').1 h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hq' hp']
  calc
    _ = 2 * (‖deriv (coordinateMap c d f) (chart c x)‖ *
        density N (chart d (f x)) * radius U x) := by ring
    _ ≤ 2 * (radius V (f x) * density M (chart c x)) :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

theorem length_contract : length_contract_type := by
  intro M N U V f hU hV hf hm c d γ hγ hγU _ hγd
  unfold arcLength
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hx := hγU ht
  have hc := (chart c).map_target hx.1
  have hd : f ((chart c).symm (γ t)) ∈ (chart d).source := hγd ht
  have he := (chart c).right_inv hx.1
  have ha := ((Germs.holomorphic_iff U f).mp hf).2 _ hx.2 |>.2 c d hc hd
  rw [he] at ha
  have hF := (analytic_germ.mp ha).differentiableAt.hasDerivAt
  have hγ' := (hγ t ht).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one) t ht
  have hdγ := (hF.complexToReal_fderiv.comp_hasDerivWithinAt t hγ'.hasDerivWithinAt).derivWithin huniq
  have hb := density_deriv_le hU hV hf hm hx.2 c d hc hd
  rw [he] at hb
  apply ENNReal.ofReal_le_ofReal
  rw [hdγ]
  change chartDensity V d (coordinateMap c d f (γ t)) *
    ‖deriv (coordinateMap c d f) (γ t) * derivWithin γ (Icc 0 1) t‖ ≤ _
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private theorem disk_gap_pos {z : ℂ} (hz : z ∈ unitDisk) : 0 < 1 - ‖z‖ ^ 2 := by
  have hn : ‖z‖ < 1 := by simpa [unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
  nlinarith [norm_nonneg z]

private theorem diskDensity_smooth {z : ℂ} (hz : z ∈ unitDisk) :
    ContDiffAt ℝ ∞ diskDensity z := by
  exact contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_id.norm_sq ℂ))
    (disk_gap_pos hz).ne'

private theorem chart_lift_formula {M : Model} {U : Set M.Point} (hU : Hyperbolic U)
    (c : M.Chart) {z : ℂ} (hz : z ∈ chartRegion U c) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = 0 ∧ deriv g z ≠ 0 ∧
      chartDensity U c =ᶠ[𝓝 z] (fun w => diskDensity (g w) * ‖deriv g w‖) := by
  let x := (chart c).symm z
  have hcx : x ∈ (chart c).source := (chart c).map_target hz.1
  have hcz : chart c x = z := (chart c).right_inv hz.1
  obtain ⟨p, hp⟩ := pointed_exists hU hz.2
  obtain ⟨W, Z, k, hW, hZ, h0W, hxZ, hWD, hZC, hpW, hkZ, hkp, hpk, hk⟩ :=
    hp.2.1.2.2.2 0 (Metric.mem_ball_self zero_lt_one)
  rw [hp.2.2] at hxZ
  let g := coordinateMap c () k
  have hk0 : k x = 0 := by simpa only [hp.2.2] using hkp h0W
  have hg0 : g z = 0 := hk0
  have hg : AnalyticAt ℂ g z := by
    rw [← hcz]
    exact analytic_germ.mp (((Germs.holomorphic_iff Z k).mp hk).2 x hxZ |>.2 c () hcx (by trivial))
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ chartRegion Z c :=
    (chart_inverse_open_preimage c hZ).mem_nhds ⟨hz.1, hxZ⟩
  have heq : chartDensity U c =ᶠ[𝓝 z] (fun w => diskDensity (g w) * ‖deriv g w‖) := by
    filter_upwards [hnear] with w hw
    let y := (chart c).symm w
    have hy : y ∈ Z := hw.2
    have hcy : y ∈ (chart c).source := (chart c).map_target hw.1
    have hcw : chart c y = w := (chart c).right_inv hw.1
    have hkd : k y ∈ unitDisk := hWD (hkZ hy)
    have hnorm := Germs.derivative_norm_in_charts c () hk hy hcy (by trivial)
    rw [hcw] at hnorm
    change derivativeNorm k y = ‖deriv g w‖ * 1 / density M w at hnorm
    rw [mul_one] at hnorm
    have hmap : MapsTo k Z unitDisk := fun _ hw => hWD (hkZ hw)
    have hchain := Germs.derivative_norm_comp hk hp.2.1.1 hmap hy
    have hnormid : derivativeNorm (p ∘ k) y = 1 :=
      id_norm (Germs.holomorphic_comp hk hp.2.1.1 hmap) hy hpk
    rw [hnormid] at hchain
    have hld := coveringRadius_liftedDensity hp (k y) hkd
    rw [hpk hy] at hld
    have hcancel := (eq_div_iff (density_pos M w).ne').mp hnorm
    have hrel : density M w = derivativeNorm (M := .plane) p (k y) * ‖deriv g w‖ := by
      rw [← hcancel, ← mul_assoc, ← hchain, one_mul]
    rw [chartDensity_eq, hrel, ← mul_assoc, hld]
    rfl
  refine ⟨g, hg, hg0, ?_, heq⟩
  intro he
  have hpz := mul_pos (metricDensity_pos hU hz.2) (density_pos M z)
  rw [← chartDensity_eq U c z, heq.eq_of_nhds, he, norm_zero, mul_zero] at hpz
  exact (lt_irrefl 0) hpz

private theorem chartDensity_smooth_pos {M : Model} {U : Set M.Point} (hU : Hyperbolic U)
    (c : M.Chart) {z : ℂ} (hz : z ∈ chartRegion U c) :
    ContDiffAt ℝ ∞ (chartDensity U c) z ∧ 0 < chartDensity U c z := by
  obtain ⟨g, hg, hg0, hn, he⟩ := chart_lift_formula hU c hz
  have hgD : g z ∈ unitDisk := hg0 ▸ Metric.mem_ball_self zero_lt_one
  have hs : ContDiffAt ℝ ∞ (fun w => diskDensity (g w) * ‖deriv g w‖) z :=
    ((diskDensity_smooth hgD).comp z (hg.contDiffAt.restrict_scalars ℝ)).mul
      ((hg.deriv.contDiffAt.restrict_scalars ℝ).norm ℂ hn)
  exact ⟨hs.congr_of_eventuallyEq he, by
    rw [chartDensity_eq]
    exact mul_pos (metricDensity_pos hU hz.2) (density_pos M z)⟩

private theorem laplacian_log_disk_zero :
    Δ (fun w => Real.log (diskDensity w)) 0 = 4 := by
  let gap : ℂ → ℝ := fun w => 1 - ‖w‖ ^ 2
  let linear : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := 2 • innerSL ℝ
  have hgap (w : ℂ) : HasFDerivAt gap (-linear w) w := by
    simpa [gap, linear, Pi.sub_def] using (hasFDerivAt_const (1 : ℝ) w).sub
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have he : (fun w => Real.log (diskDensity w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => Real.log 2 - Real.log (gap w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one : (0 : ℂ) ∈ unitDisk)] with w hw
    exact Real.log_div (by norm_num) (disk_gap_pos hw).ne'
  have hder : fderiv ℝ (fun w => Real.log 2 - Real.log (gap w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => (gap w)⁻¹ • linear w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one : (0 : ℂ) ∈ unitDisk)] with w hw
    have hn : gap w ≠ 0 := (disk_gap_pos hw).ne'
    simpa [Pi.sub_def] using ((hasFDerivAt_const (Real.log 2) w).sub ((hgap w).log hn)).fderiv
  have hi := (hasFDerivAt_inv (show gap 0 ≠ 0 by simp [gap])).comp (0 : ℂ) (hgap 0)
  have hh := hi.smul linear.hasFDerivAt
  change HasFDerivAt (fun w => (gap w)⁻¹ • linear w) _ 0 at hh
  have hsec : fderiv ℝ (fun w => (gap w)⁻¹ • linear w) 0 = linear := by
    simpa [gap, Function.comp_def] using hh.fderiv
  rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_eq_hessian_trace, hder.fderiv_eq, hsec]
  simp only [linear, two_nsmul, add_apply]
  change inner ℝ (1 : ℂ) 1 + inner ℝ (1 : ℂ) 1 +
    (inner ℝ Complex.I Complex.I + inner ℝ Complex.I Complex.I) = 4
  norm_num [real_inner_self_eq_norm_sq]

theorem density_regularity : density_regularity_type := by
  intro M U hU c
  refine ⟨fun z hz => (chartDensity_smooth_pos hU c hz).1.contDiffWithinAt, ?_⟩
  intro z hz
  refine ⟨(chartDensity_smooth_pos hU c hz).2, ?_⟩
  obtain ⟨g, hg, hg0, hn, he⟩ := chart_lift_formula hU c hz
  have hgD : g z ∈ unitDisk := hg0 ▸ Metric.mem_ball_self zero_lt_one
  have hnearD := hg.continuousAt (Metric.isOpen_ball.mem_nhds hgD)
  have hnearN : ∀ᶠ w in 𝓝 z, deriv g w ≠ 0 :=
    hg.deriv.continuousAt (isOpen_compl_singleton.mem_nhds hn)
  let u : ℂ → ℝ := fun w => Real.log (diskDensity w)
  let v : ℂ → ℝ := fun w => Real.log ‖deriv g w‖
  have hlog : (fun w => Real.log (chartDensity U c w)) =ᶠ[𝓝 z]
      ((u ∘ g) + v) := by
    filter_upwards [he, hnearD, hnearN] with w hw hwD hwN
    rw [hw]
    exact Real.log_mul (show diskDensity (g w) ≠ 0 from
      (div_pos (by norm_num) (disk_gap_pos hwD)).ne') (norm_ne_zero_iff.mpr hwN)
  have hu : ContDiffAt ℝ 2 u (g z) :=
    ((diskDensity_smooth hgD).of_le (by simp)).log (div_pos (by norm_num) (disk_gap_pos hgD)).ne'
  have hv : HarmonicAt v z := hg.deriv.harmonicAt_log_norm hn
  have hzero : Δ v z = 0 := hv.2.eq_of_nhds
  rw [(laplacian_congr_nhds hlog).eq_of_nhds,
    (hu.comp z (hg.contDiffAt.restrict_scalars ℝ)).laplacian_add (hv.1.of_le (by simp)),
    laplacian_comp_analyticAt u g z hu hg, hzero, add_zero, hg0]
  change ‖deriv g z‖ ^ 2 * Δ (fun w => Real.log (diskDensity w)) 0 = _
  rw [laplacian_log_disk_zero, he.eq_of_nhds, hg0]
  norm_num [SchwarzSpec.diskDensity, YeChenII.diskDensity, diskDensity_conditional]
  ring

private theorem diskBall_compact (a : unitDisk) (r : ℝ) :
    IsCompact {b : unitDisk | SchwarzSpec.diskDistance a b ≤ r} := by
  have hclosed : IsClosed {b : unitDisk | SchwarzSpec.diskDistance a b ≤ r} :=
    isClosed_le (continuous_iff_continuousAt.mpr (diskDistance_continuousAt a)) continuous_const
  let R := (SchwarzSpec.diskDistance 0 a + r) / 2
  let K := Metric.closedBall (0 : ℂ) (Real.tanh R)
  have hKD : K ⊆ unitDisk := by
    intro z hz
    exact (inDisk_iff _).2 ((by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz :
      ‖z‖ ≤ Real.tanh R).trans_lt (Real.tanh_lt_one R))
  have hsub : {b : unitDisk | SchwarzSpec.diskDistance a b ≤ r} ⊆ Subtype.val ⁻¹' K := by
    intro b hb
    have h := (diskDistance_triangle (Metric.mem_ball_self zero_lt_one) a.property b.property).trans
      (add_le_add (le_refl _) (show SchwarzSpec.diskDistance a b ≤ r from hb))
    rw [diskDistance_zero] at h
    have hb' : ‖(b : ℂ)‖ ≤ Real.tanh R := by
      apply (Real.artanh_le_artanh_iff (norm_in_artanh b.property)
        ⟨Real.neg_one_lt_tanh R, Real.tanh_lt_one R⟩).1
      rw [Real.artanh_tanh]
      dsimp [R]
      linarith
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hb'
  have hK : IsCompact (Subtype.val ⁻¹' K : Set unitDisk) := by
    rw [Subtype.isCompact_iff]
    have himage : Subtype.val '' (Subtype.val ⁻¹' K : Set unitDisk) = K := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hKD]
    rw [himage]
    exact isCompact_closedBall _ _
  exact hK.of_isClosed_subset hclosed hsub

private theorem closest_lift {M : Model} {U : Set M.Point} {x : M.Point} {p : ℂ → M.Point}
    (hp : PointedDiskCover U x p) (a : unitDisk) {y : M.Point}
    (hy : y ∈ connectedComponentIn U x) :
    ∃ b : unitDisk, p b = y ∧ ∀ b' : unitDisk, p b' = y → SchwarzSpec.diskDistance a b ≤ SchwarzSpec.diskDistance a b' := by
  obtain ⟨hm, hs, _⟩ := hp.2.1.2.2.1
  obtain ⟨c, hc⟩ := hs ⟨y, hy⟩
  have hc' : p c = y := congrArg Subtype.val hc
  let K : Set unitDisk := {b | SchwarzSpec.diskDistance a b ≤ SchwarzSpec.diskDistance a c}
  let F : Set unitDisk := {b | p b = y}
  have hcont : Continuous (fun b : unitDisk => p b) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact (((Germs.holomorphic_iff (M := .plane) (N := M) unitDisk p).mp hp.2.1.1).2 _ b.property).1.comp
      continuous_subtype_val.continuousAt
  have hF : IsClosed F := isClosed_eq hcont continuous_const
  have hK := (diskBall_compact a (SchwarzSpec.diskDistance a c)).inter_right hF
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn (show (K ∩ F).Nonempty from ⟨c, show SchwarzSpec.diskDistance a c ≤ SchwarzSpec.diskDistance a c from le_rfl, hc'⟩)
    (continuous_iff_continuousAt.mpr (diskDistance_continuousAt a)).continuousOn
  refine ⟨b, hb.2, fun b' hb' => ?_⟩
  by_cases h : b' ∈ K
  · exact hmin ⟨h, hb'⟩
  · exact hb.1.trans (le_of_not_ge h)

private theorem lift_distance_witness (hl : distance_lift_type)
    {M : Model} {U : Set M.Point} {x : M.Point} {p : ℂ → M.Point}
    (hp : PointedDiskCover U x p) (a : unitDisk) {y : M.Point}
    (hy : y ∈ connectedComponentIn U x) :
    (∃ b : unitDisk, p b = y ∧ domainDistance U (p a) y =
      ENNReal.ofReal (SchwarzSpec.diskDistance a b)) ∧
    ∀ b : unitDisk, p b = y → domainDistance U (p a) y ≤
      ENNReal.ofReal (SchwarzSpec.diskDistance a b) := by
  obtain ⟨hmin, hfin⟩ := hl hp a a.property y hy
  obtain ⟨b, hb, hby, he⟩ := hmin.1
  have hD : ENNReal.ofReal (domainDistance U (p a) y).toReal = domainDistance U (p a) y :=
    ENNReal.ofReal_toReal hfin
  exact ⟨⟨⟨b, hb⟩, hby, hD.symm.trans (congrArg ENNReal.ofReal he)⟩,
    fun b hby => hD ▸ ENNReal.ofReal_le_ofReal (hmin.2 ⟨b, b.property, hby, rfl⟩)⟩

private theorem balls_of_lift (hl : distance_lift_type) : pointedCover_balls_type := by
  intro M U x p hp r hr
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have haux (rel : ℝ → ℝ → Prop) (hmono : ∀ {a b}, a ≤ b → rel b r → rel a r) :
      p '' {z ∈ unitDisk | rel (SchwarzSpec.diskDistance 0 z) r} =
        {y ∈ connectedComponentIn U x | rel (domainDistance U x y).toReal r} := by
    ext y
    constructor
    · rintro ⟨b, ⟨hb, hbr⟩, rfl⟩
      have hy := cover_mapsTo hp.2.1 hb
      have hh := (hl hp 0 h0 (p b) hy).1.2 ⟨b, hb, rfl, rfl⟩
      rw [hp.2.2] at hh
      exact ⟨hy, hmono hh hbr⟩
    · rintro ⟨hy, hyr⟩
      obtain ⟨b, hb, hby, he⟩ := (hl hp 0 h0 y hy).1.1
      rw [hp.2.2] at he
      exact ⟨b, ⟨hb, he ▸ hyr⟩, hby⟩
  exact ⟨haux (· < ·) fun hab hbr => hab.trans_lt hbr, haux (· ≤ ·) fun hab hbr => hab.trans hbr⟩

private theorem local_isometry_of_lift (hl : distance_lift_type) : pointedCover_localIsometry_type := by
  intro M U x p hp
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨W, Z, g, hW, _, h0W, _, _, _, _, _, hleft, _, _⟩ := hp.2.1.2.2.2 0 h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
  have hsmall (z : ℂ) (hz : z ∈ unitDisk) (hd : SchwarzSpec.diskDistance 0 z < r) : z ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_comm]
    exact (euclidean_le_diskDistance h0 hz).trans_lt hd
  refine ⟨r / 3, by positivity, fun a ha b hb hra hrb => ?_⟩
  have hy := cover_mapsTo hp.2.1 hb
  obtain ⟨⟨b', hb', he⟩, hmin⟩ := lift_distance_witness hl hp ⟨a, ha⟩ hy
  have hb'le := (hl hp a ha (p b) hy).1.2 ⟨b, hb, rfl, rfl⟩
  rw [he, ENNReal.toReal_ofReal (le_trans dist_nonneg (euclidean_le_diskDistance ha b'.property))]
    at hb'le
  have hb'r : SchwarzSpec.diskDistance 0 b' < r := by
    have ht := diskDistance_triangle h0 ha b'.property
    have ht' := diskDistance_triangle ha h0 hb
    rw [diskDistance_comm a 0] at ht'
    linarith
  have hbW := hsmall b hb (by linarith)
  have hb'W := hsmall b' b'.property hb'r
  have hbb' : (b' : ℂ) = b := (hleft hb'W).symm.trans
    ((congrArg g hb').trans (hleft hbW))
  rwa [hbb'] at he

private theorem distance_off_component {M : Model} (U : Set M.Point) (x y : M.Point)
    (hy : y ∉ connectedComponentIn U x) : domainDistance U x y = ⊤ := by
  cases M <;> simp [domainDistance, CoverdefsSpec.planeHyperbolicDistance,
    CoverdefsSpec.hyperbolicDistance, CoverdefsSpec.chartLengthDistance, hy]

private theorem contraction_of_lift (hl : distance_lift_type) : distance_contract_type := by
  intro M N U V f hU hV hf hm x hx y hy
  by_cases hyC : y ∈ connectedComponentIn U x
  · obtain ⟨p, hp⟩ := pointed_exists hU hx
    obtain ⟨q, hq⟩ := pointed_exists hV (hm hx)
    have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
    have hpU := (cover_mapsTo hp.2.1).mono_right (connectedComponentIn_subset U x)
    have hgH := Germs.holomorphic_comp hp.2.1.1 hf hpU
    have hgV : MapsTo (f ∘ p) unitDisk V := hm.comp hpU
    have hgC : MapsTo (f ∘ p) unitDisk (connectedComponentIn V (f x)) := by
      refine mapsTo_iff_image_subset.mpr ?_
      apply ((convex_ball (0 : ℂ) 1).isPreconnected.image _ (holContinuous hgH)).subset_connectedComponentIn
      · exact ⟨0, h0, congrArg f hp.2.2⟩
      · exact mapsTo_iff_image_subset.mp hgV
    obtain ⟨g, hg, hgD, hg0, hge, _⟩ :=
      Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := N)
        Lift.unitDisk_simplyConnected hq.2.1 hgH hgC h0 h0 (by rw [hq.2.2, comp_apply, hp.2.2])
    obtain ⟨⟨b, hby, hdb⟩, _⟩ := lift_distance_witness hl hp ⟨0, h0⟩ hyC
    have hgb : q (g b) = f y := (hge b.property).trans (congrArg f hby)
    have hfy : f y ∈ connectedComponentIn V (f x) := hgb ▸ cover_mapsTo hq.2.1 (hgD b.property)
    have hle := (lift_distance_witness hl hq ⟨0, h0⟩ hfy).2 ⟨g b, hgD b.property⟩ hgb
    have hSP := (diskSchwarzPick g hg hgD 0 h0).1 b b.property
    change SchwarzSpec.diskDistance (g 0) (g b) ≤ SchwarzSpec.diskDistance 0 b at hSP
    rw [hg0] at hSP
    simpa only [hq.2.2, hp.2.2] using hle.trans ((ENNReal.ofReal_le_ofReal hSP).trans_eq hdb.symm)
  · rw [distance_off_component U x y hyC]
    exact le_top

private theorem complete_of_lift (hl : distance_lift_type) : distance_complete_type := by
  intro M U hU x hx
  let C := connectedComponentIn U x
  change ∃ m : MetricSpace C, _
  obtain ⟨p, hp⟩ := pointed_exists hU hx
  obtain ⟨hm, hs, hc⟩ := hp.2.1.2.2.1
  let q : unitDisk → C := fun a => ⟨p a, hm a.property⟩
  have hq : IsCoveringMap q := hc
  let D : C → C → ℝ := fun a b => (domainDistance U a b).toReal
  have hmin (u : unitDisk) (b : C) :
      (∃ v : unitDisk, q v = b ∧ D (q u) b = SchwarzSpec.diskDistance u v) ∧
      ∀ v : unitDisk, q v = b → D (q u) b ≤ SchwarzSpec.diskDistance u v := by
    have h := (hl hp u u.property b b.property).1
    obtain ⟨v, hv, hqv, he⟩ := h.1
    exact ⟨⟨⟨v, hv⟩, Subtype.ext hqv, he⟩, fun v hv =>
      h.2 ⟨v, v.property, congrArg Subtype.val hv, rfl⟩⟩
  have hnon (a b : C) : 0 ≤ D a b := ENNReal.toReal_nonneg
  have hself (a : C) : D a a = 0 := by
    obtain ⟨u, rfl⟩ := hs a
    exact le_antisymm ((hmin u (q u)).2 u rfl |>.trans_eq (diskDistance_self u)) (hnon _ _)
  have hone (a b : C) : D a b ≤ D b a := by
    obtain ⟨v, rfl⟩ := hs b
    obtain ⟨u, rfl, hu⟩ := (hmin v a).1
    rw [hu, diskDistance_comm]
    exact (hmin u (q v)).2 v rfl
  have hsymm (a b : C) : D a b = D b a := le_antisymm (hone a b) (hone b a)
  have htri (a b c : C) : D a c ≤ D a b + D b c := by
    obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl, hv⟩ := (hmin u b).1
    obtain ⟨w, rfl, hw⟩ := (hmin v c).1
    rw [hv, hw]
    exact ((hmin u (q w)).2 w rfl).trans (diskDistance_triangle u.property v.property w.property)
  have hsep (a b : C) (he : D a b = 0) : a = b := by
    obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl, hv⟩ := (hmin u b).1
    have huv : u = v := Subtype.ext (dist_le_zero.mp
      ((euclidean_le_diskDistance u.property v.property).trans_eq (hv.symm.trans he)))
    rw [huv]
  have hopen (s : Set C) : IsOpen s ↔
      ∀ a ∈ s, ∃ ε > (0 : ℝ), ∀ b, D a b < ε → b ∈ s := by
    constructor
    · intro h a ha
      obtain ⟨u, rfl⟩ := hs a
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hq.continuous.isOpen_preimage s h) u ha
      refine ⟨r, hr, fun b hb => ?_⟩
      obtain ⟨v, rfl, hv⟩ := (hmin u b).1
      apply hsub
      rw [Metric.mem_ball, dist_comm]
      exact (euclidean_le_diskDistance u.property v.property).trans_lt (hv ▸ hb)
    · intro h
      rw [← hs.image_preimage s]
      apply hq.isOpenMap
      apply isOpen_iff_mem_nhds.mpr
      intro u hu
      obtain ⟨ε, hε, hsub⟩ := h (q u) hu
      have he : ∀ᶠ v : unitDisk in 𝓝 u, SchwarzSpec.diskDistance u v < ε :=
        (diskDistance_continuousAt u u).eventually_lt continuousAt_const
          (by rw [diskDistance_self]; exact hε)
      exact he.mono fun v hv => hsub (q v) (((hmin u (q v)).2 v rfl).trans_lt hv)
  let m : MetricSpace C := MetricSpace.ofDistTopology D hself hsymm htri hopen hsep
  have hcompact (a : C) (r : ℝ) : IsCompact {b : C | D a b ≤ r} := by
    obtain ⟨u, rfl⟩ := hs a
    have heq : {b : C | D (q u) b ≤ r} =
        q '' {v : unitDisk | SchwarzSpec.diskDistance u v ≤ r} := by
      ext b
      constructor
      · intro hb
        obtain ⟨v, rfl, hv⟩ := (hmin u b).1
        exact ⟨v, show SchwarzSpec.diskDistance u v ≤ r from hv ▸ hb, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ((hmin u (q v)).2 v rfl).trans hv
    rw [heq]
    exact (diskBall_compact u r).image hq.continuous
  have hproper : @ProperSpace C m.toPseudoMetricSpace :=
    ⟨fun a r => by
      change IsCompact {b : C | D b a ≤ r}
      simpa only [hsymm a] using hcompact a r⟩
  refine ⟨m, fun a b => ?_, rfl, @complete_of_proper C m.toPseudoMetricSpace hproper, hproper⟩
  obtain ⟨u, rfl⟩ := hs a
  exact ENNReal.ofReal_toReal ((hl hp u u.property b b.property).2)

private theorem ofReal_intervalIntegral_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ f t) :
    ENNReal.ofReal (∫ t in a..b, f t) = ∫⁻ t in Icc a b, ENNReal.ofReal (f t) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  exact ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hn))

private theorem holomorphic_arc_comp {γ : ℝ → ℂ} {f : ℂ → ℂ} {A : Set ℝ}
    (hγ : ContDiffOn ℝ 1 γ A) {t : ℝ} (ht : t ∈ A) (hA : UniqueDiffWithinAt ℝ A t)
    (hf : AnalyticAt ℂ f (γ t)) :
    ContDiffWithinAt ℝ 1 (f ∘ γ) A t ∧
      derivWithin (f ∘ γ) A t = deriv f (γ t) * derivWithin γ A t := by
  have hγd := (hγ t ht).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hd := (hf.differentiableAt.hasDerivAt.complexToReal_fderiv.comp_hasDerivWithinAt
    t hγd.hasDerivWithinAt).derivWithin hA
  exact ⟨(hf.contDiffAt.restrict_scalars ℝ).comp_contDiffWithinAt t (hγ t ht), hd⟩

private theorem disk_arc_radial_lower {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hD : MapsTo γ (Icc a b) unitDisk) (h0 : γ a = 0) :
    SchwarzSpec.diskDistance 0 (γ b) ≤
      ∫ t in a..b, SchwarzSpec.diskDensity (γ t) * ‖derivWithin γ (Icc a b) t‖ := by
  obtain ⟨u, hu, hub⟩ := phase_for_projection (γ b)
  let l : ℝ → ℝ := fun t => (u * γ t).re
  have hl : ContDiffOn ℝ 1 l (Icc a b) :=
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hγ)
  have hnorm (t : ℝ) : |l t| ≤ ‖γ t‖ := by
    simpa [l, norm_mul, hu] using Complex.abs_re_le_norm (u * γ t)
  have hlI (t : ℝ) (ht : t ∈ Icc a b) : l t ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.mp ((hnorm t).trans_lt ((inDisk_iff _).mp (hD ht)))
  have hgap (t : ℝ) (ht : t ∈ Icc a b) : 0 < 1 - l t ^ 2 := by
    have h := hlI t ht
    nlinarith [mul_pos (show 0 < 1 + l t by linarith [h.1])
      (show 0 < 1 - l t by linarith [h.2])]
  have hud := uniqueDiffOn_Icc hab
  let L : ℝ → ℝ := fun t => 2 / (1 - l t ^ 2) * derivWithin l (Icc a b) t
  have hL : ContinuousOn L (Icc a b) :=
    (continuousOn_const.div (continuousOn_const.sub (hl.continuousOn.pow 2))
      fun t ht => (hgap t ht).ne').mul (hl.continuousOn_derivWithin hud le_rfl)
  have hS : ContinuousOn (fun t => SchwarzSpec.diskDensity (γ t) *
      ‖derivWithin γ (Icc a b) t‖) (Icc a b) :=
    (continuousOn_const.div (continuousOn_const.sub (hγ.continuousOn.norm.pow 2))
      fun t ht => (disk_gap_pos (hD ht)).ne').mul
        (hγ.continuousOn_derivWithin hud le_rfl).norm
  have hint (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable_of_Icc hab.le
  have hFTC : (∫ t in a..b, L t) = radialPrimitive (l b) - radialPrimitive (l a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab.le
    · intro t ht
      exact (radialPrimitive_deriv (hlI t ht)).continuousAt.comp_continuousWithinAt
        (hl.continuousOn t ht)
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      have hd := (hl t ht').differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
      have hh := (radialPrimitive_deriv (hlI t ht')).scomp_hasDerivWithinAt t hd.hasDerivWithinAt
      exact (by simpa [L, smul_eq_mul, mul_comm, Function.comp_def] using
        (hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    · exact hint L hL
  have hm := intervalIntegral.integral_mono_on hab.le (hint L hL) (hint _ hS) (fun t ht => by
    have hd := (hγ t ht).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hld : derivWithin l (Icc a b) t = (u * derivWithin γ (Icc a b) t).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hd.hasDerivWithinAt.const_mul u)).derivWithin (hud t ht)
    have hle : derivWithin l (Icc a b) t ≤ ‖derivWithin γ (Icc a b) t‖ := by
      rw [hld, ← show ‖u * derivWithin γ (Icc a b) t‖ = ‖derivWithin γ (Icc a b) t‖ by simp [hu]]
      exact Complex.re_le_norm _
    have hsq : l t ^ 2 ≤ ‖γ t‖ ^ 2 := by
      rw [← sq_abs (l t)]
      gcongr
      exact hnorm t
    calc
      L t ≤ (2 / (1 - l t ^ 2)) * ‖derivWithin γ (Icc a b) t‖ :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (by norm_num) (hgap t ht).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (disk_gap_pos (hD ht)) (by linarith))
        (norm_nonneg _))
  have hla : l a = 0 := by simp [l, h0]
  have hlb : l b = ‖γ b‖ := hub
  rw [hFTC, hla, hlb, show radialPrimitive 0 = 0 by simp [radialPrimitive], sub_zero] at hm
  rw [diskDistance_zero]
  exact hm

private theorem disk_arc_lower {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hD : MapsTo γ (Icc 0 1) unitDisk) :
    ENNReal.ofReal (SchwarzSpec.diskDistance (γ 0) (γ 1)) ≤
      arcLength SchwarzSpec.diskDensity γ := by
  have h0 : γ 0 ∈ unitDisk := hD (by simp)
  let f := D12Complex.DiskPhi (γ 0)
  obtain ⟨hp, hpa, _⟩ := diskAutomorphism_normalized (γ 0) h0
  have hauto : D12Complex.IsBiholomorphism unitDisk unitDisk f := ⟨_, hp⟩
  have hdiff : DifferentiableOn ℂ f unitDisk := fun z hz => (hp.1.2 z hz).differentiableWithinAt
  have hfa (t : ℝ) (ht : t ∈ Icc 0 1) : AnalyticAt ℂ f (γ t) :=
    hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (hD ht))
  have hcomp (t : ℝ) (ht : t ∈ Icc 0 1) :=
    holomorphic_arc_comp hγ ht ((uniqueDiffOn_Icc zero_lt_one) t ht) (hfa t ht)
  have hrad := disk_arc_radial_lower zero_lt_one (fun t ht => (hcomp t ht).1)
    (hp.2.2.1.comp hD) hpa
  have he : (∫ t in (0 : ℝ)..1, SchwarzSpec.diskDensity ((f ∘ γ) t) *
      ‖derivWithin (f ∘ γ) (Icc 0 1) t‖) =
      ∫ t in (0 : ℝ)..1, SchwarzSpec.diskDensity (γ t) * ‖derivWithin γ (Icc 0 1) t‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only [Function.comp_apply]
    rw [(hcomp t ht).2, norm_mul, ← mul_assoc]
    exact congrArg (· * ‖derivWithin γ (Icc 0 1) t‖) (diskAutomorphism_density hauto (hD ht))
  rw [he] at hrad
  have hd : SchwarzSpec.diskDistance 0 (f (γ 1)) = SchwarzSpec.diskDistance (γ 0) (γ 1) :=
    diskDistance_zero _
  simp only [Function.comp_apply, hd] at hrad
  refine (ENNReal.ofReal_le_ofReal hrad).trans_eq ?_
  apply ofReal_intervalIntegral_eq zero_le_one
  · exact (continuousOn_const.div (continuousOn_const.sub (hγ.continuousOn.norm.pow 2))
      fun t ht => (disk_gap_pos (hD ht)).ne').mul
        (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  · intro t ht
    exact mul_nonneg (div_pos (by norm_num) (disk_gap_pos (hD ht))).le (norm_nonneg _)

private theorem lifted_arc_density {M : Model} {U : Set M.Point} {x : M.Point}
    {p : ℂ → M.Point} (hp : PointedDiskCover U x p) {a : ℂ}
    (ha : a ∈ unitDisk) (c : M.Chart) (hc : p a ∈ (chart c).source) :
    chartDensity U c (chart c (p a)) * ‖deriv (coordinateMap (M := .plane) () c p) a‖ =
      SchwarzSpec.diskDensity a := by
  have h := Germs.derivative_norm_in_charts (M := .plane) () c hp.2.1.1 ha (by trivial) hc
  change derivativeNorm (M := .plane) p a = ‖deriv (coordinateMap (M := .plane) () c p) a‖ * density M (chart c (p a)) / 1 at h
  rw [div_one] at h
  rw [chartDensity_eq, (chart c).left_inv hc, mul_right_comm, mul_assoc, ← h, coveringRadius_liftedDensity hp a ha]
  rfl

private theorem lift_chart_arc {M : Model} {U : Set M.Point} {x : M.Point}
    {p : ℂ → M.Point} (hp : PointedDiskCover U x p) (c : M.Chart) (γ : ℝ → ℂ)
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hC : MapsTo γ (Icc 0 1) (chartRegion U c))
    (a : unitDisk) (hstart : p a = (chart c).symm (γ 0)) :
    ∃ b : unitDisk, p b = (chart c).symm (γ 1) ∧
      ENNReal.ofReal (SchwarzSpec.diskDistance a b) ≤ arcLength (chartDensity U c) γ := by
  let k : ℝ → M.Point := (chart c).symm ∘ γ
  let C := connectedComponentIn U x
  obtain ⟨hm, _, hcov⟩ := hp.2.1.2.2.1
  have hcon : ContinuousOn k (Icc 0 1) := fun t ht =>
    (chart_inverse_continuous c (hC ht).1).comp_continuousWithinAt (hγ.continuousOn t ht)
  have hmap : MapsTo k (Icc 0 1) C := by
    apply mapsTo_iff_image_subset.mpr
    have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
    have hc0 : (chart c).symm (γ 0) ∈ connectedComponentIn U x := hstart ▸ hm a.property
    change k 0 ∈ connectedComponentIn U x at hc0
    change k '' Icc 0 1 ⊆ connectedComponentIn U x
    rw [connectedComponentIn_eq hc0]
    exact ((convex_Icc (0 : ℝ) 1).isPreconnected.image k hcon).subset_connectedComponentIn
      (mem_image_of_mem _ h0) (fun _ ⟨t, ht, he⟩ => he ▸ (hC ht).2)
  let K : C(I, C) := ⟨fun t => ⟨k t, hmap t.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hcon).subtype_mk _⟩
  obtain ⟨Γ, hΓ, hΓ0⟩ := hcov.exists_path_lifts K a (Subtype.ext hstart.symm)
  let η : ℝ → ℂ := fun t => (Γ (projIcc 0 1 zero_le_one t) : ℂ)
  have hηcont : Continuous η :=
    continuous_subtype_val.comp (Γ.continuous.comp continuous_projIcc)
  have hηD : MapsTo η (Icc 0 1) unitDisk := fun t _ => (Γ (projIcc 0 1 zero_le_one t)).property
  have hproj (t : ℝ) (ht : t ∈ Icc 0 1) : p (η t) = k t := by
    have he := congrArg Subtype.val (congr_fun hΓ (⟨t, ht⟩ : I))
    change p (Γ (⟨t, ht⟩ : I)) = k t at he
    simpa only [η, projIcc_of_mem _ ht] using he
  have hη0 : η 0 = a := by
    change (Γ (projIcc 0 1 zero_le_one 0) : ℂ) = a
    rw [show projIcc 0 1 zero_le_one 0 = (0 : I) from Subtype.ext (by simp)]
    exact congrArg Subtype.val hΓ0
  have hη : ContDiffOn ℝ 1 η (Icc 0 1) := by
    intro t ht
    obtain ⟨W, Z, g, hW, _, htW, htZ, _, _, _, _, hleft, _, hg⟩ :=
      hp.2.1.2.2.2 (η t) (hηD ht)
    have heq : η =ᶠ[𝓝[Icc 0 1] t] coordinateMap c () g ∘ γ := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (hηcont.continuousAt (hW.mem_nhds htW))] with s hs hsW
      exact (hleft hsW).symm.trans (congrArg g (hproj s hs))
    have hsrc := (chart c).map_target (hC ht).1
    rw [hproj t ht] at htZ
    have ha := ((Germs.holomorphic_iff Z g).mp hg).2 _ htZ |>.2 c () hsrc (by trivial)
    change D12Complex.HolomorphicGermAt (coordinateMap c () g) (chart c ((chart c).symm (γ t))) at ha
    rw [(chart c).right_inv (hC ht).1] at ha
    exact ((holomorphic_arc_comp hγ ht ((uniqueDiffOn_Icc zero_lt_one) t ht)
      (analytic_germ.mp ha)).1).congr_of_eventuallyEq_of_mem heq ht
  have hηlength : arcLength SchwarzSpec.diskDensity η = arcLength (chartDensity U c) γ := by
    unfold arcLength
    apply le_antisymm <;> apply setLIntegral_mono' measurableSet_Icc <;> intro t ht
    all_goals
      have hpc : p (η t) ∈ (chart c).source := by
        rw [hproj t ht]
        exact (chart c).map_target (hC ht).1
      let F := coordinateMap (M := .plane) () c p
      have hFγ : EqOn (F ∘ η) γ (Icc 0 1) := by
        intro s hs
        change chart c (p (η s)) = γ s
        rw [hproj s hs]
        exact (chart c).right_inv (hC hs).1
      have hFa := analytic_germ.mp (((Germs.holomorphic_iff (M := .plane) (N := M) unitDisk p).mp hp.2.1.1).2 _ (hηD ht)
        |>.2 () c (by trivial) hpc)
      have hu := (uniqueDiffOn_Icc zero_lt_one) t ht
      have hd := (derivWithin_congr hFγ (hFγ ht)).symm.trans (holomorphic_arc_comp hη ht hu hFa).2
      have hρ := lifted_arc_density hp (hηD ht) c hpc
      rw [show chart c (p (η t)) = γ t from hFγ ht] at hρ
      have he : chartDensity U c (γ t) * ‖derivWithin γ (Icc 0 1) t‖ =
          SchwarzSpec.diskDensity (η t) * ‖derivWithin η (Icc 0 1) t‖ := by
        rw [hd, norm_mul, ← mul_assoc, hρ]
      rw [he]
  refine ⟨⟨η 1, hηD (by simp)⟩, hproj 1 (by simp), ?_⟩
  simpa only [hη0, hηlength] using disk_arc_lower hη hηD

private abbrev domainStep {M : Model} (U : Set M.Point) :=
  CoverdefsSpec.ChartLengthStep U (fun c : M.Chart => (chart c).target)
    (fun c => (chart c).symm) (chartDensity U)

private theorem domainDistance_eq {M : Model} (U : Set M.Point) (x y : M.Point)
    (hy : y ∈ connectedComponentIn U x) :
    domainDistance U x y =
      sInf {L | Relation.ReflTransGen (domainStep U) (x, 0) (y, L)} := by
  cases M <;> simp only [domainDistance, CoverdefsSpec.hyperbolicDistance,
    CoverdefsSpec.planeHyperbolicDistance, CoverdefsSpec.chartLengthDistance, ite_eq_left hy] <;> rfl

private theorem lift_chain {M : Model} {U : Set M.Point} {x : M.Point}
    {p : ℂ → M.Point} (hp : PointedDiskCover U x p) (a : unitDisk)
    {B : M.Point × ℝ≥0∞} (hB : Relation.ReflTransGen (domainStep U) (p a, 0) B) :
    ∃ b : unitDisk, p b = B.1 ∧ ENNReal.ofReal (SchwarzSpec.diskDistance a b) ≤ B.2 := by
  induction hB with
  | refl => exact ⟨a, rfl, by simp [diskDistance_self]⟩
  | @tail A B _ hs ih =>
    obtain ⟨b, hb, hbal⟩ := ih
    obtain ⟨c, γ, hγ, hγT, hγU, h1, h2, h3⟩ := hs
    have hC : MapsTo γ (Icc 0 1) (chartRegion U c) := fun _ ht => ⟨hγT ht, hγU ht⟩
    obtain ⟨d, hd, hbd⟩ := lift_chart_arc hp c γ hγ hC b (hb.trans h1)
    refine ⟨d, hd.trans h2.symm, ?_⟩
    rw [h3]
    calc
      _ ≤ ENNReal.ofReal (SchwarzSpec.diskDistance a b + SchwarzSpec.diskDistance b d) :=
        ENNReal.ofReal_le_ofReal (diskDistance_triangle a.property b.property d.property)
      _ = _ + _ := ENNReal.ofReal_add (dist_nonneg.trans (euclidean_le_diskDistance a.property b.property))
        (dist_nonneg.trans (euclidean_le_diskDistance b.property d.property))
      _ ≤ _ := add_le_add hbal hbd

private theorem project_chart_arc {M : Model} {U : Set M.Point} {x : M.Point}
    {p : ℂ → M.Point} (hp : PointedDiskCover U x p) {γ : ℝ → ℂ}
    (hγ : IsSmoothPath unitDisk (γ 0) (γ 1) γ) {s t : ℝ} (hst : s < t)
    (hs : 0 ≤ s) (ht : t ≤ 1) (c : M.Chart)
    (hc : MapsTo (p ∘ γ) (Icc s t) (chart c).source) (r : ℝ≥0∞) :
    domainStep U (p (γ s), r)
      (p (γ t), r + ENNReal.ofReal (∫ w in s..t, SchwarzSpec.diskDensity (γ w) * ‖deriv γ w‖)) := by
  let A : ℝ → ℝ := fun w => (t - s) * w + s
  let F := coordinateMap (M := .plane) () c p
  let η := F ∘ γ ∘ A
  have hA (w : ℝ) (hw : w ∈ Icc 0 1) : A w ∈ Icc s t := by
    constructor
    · have := mul_nonneg (sub_nonneg.mpr hst.le) hw.1
      dsimp [A]
      linarith
    · have := mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr hst.le)
      dsimp [A]
      linarith
  have hAs : A 0 = s := by simp [A]
  have hAt : A 1 = t := by simp [A]
  have hγD (w : ℝ) (hw : w ∈ Icc s t) : γ w ∈ unitDisk :=
    hγ.2.2.1 ⟨hs.trans hw.1, hw.2.trans ht⟩
  have hF (w : ℝ) (hw : w ∈ Icc s t) : AnalyticAt ℂ F (γ w) :=
    analytic_germ.mp (((Germs.holomorphic_iff (M := .plane) (N := M) unitDisk p).mp hp.2.1.1).2
      _ (hγD w hw) |>.2 () c (by trivial) (hc hw))
  have hη (w : ℝ) (hw : w ∈ Icc 0 1) : ContDiffAt ℝ 1 η w := by
    have hw' := hA w hw
    exact ((hF (A w) hw').contDiffAt.restrict_scalars ℝ).comp w
      ((hγ.2.2.2 (A w) ⟨hs.trans hw'.1, hw'.2.trans ht⟩).comp w (by dsimp [A]; fun_prop))
  have hchart (w : ℝ) (hw : w ∈ Icc 0 1) : (chart c).symm (η w) = p (γ (A w)) :=
    (chart c).left_inv (hc (hA w hw))
  have hpU := (cover_mapsTo hp.2.1).mono_right (connectedComponentIn_subset U x)
  refine ⟨c, η, fun w hw => (hη w hw).contDiffWithinAt,
    fun w hw => (chart c).map_source (hc (hA w hw)),
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    change (chart c).symm (η w) ∈ U
    rw [hchart w hw]
    exact hpU (hγD _ (hA w hw))
  · change p (γ s) = (chart c).symm (η 0)
    rw [hchart 0 (by simp), hAs]
  · change p (γ t) = (chart c).symm (η 1)
    rw [hchart 1 (by simp), hAt]
  · apply congrArg (r + ·)
    change ENNReal.ofReal (∫ w in s..t, SchwarzSpec.diskDensity (γ w) * ‖deriv γ w‖) =
      arcLength (chartDensity U c) η
    have hspeed (w : ℝ) (hw : w ∈ Icc 0 1) :
        chartDensity U c (η w) * ‖derivWithin η (Icc 0 1) w‖ =
          (t - s) * (SchwarzSpec.diskDensity (γ (A w)) * ‖deriv γ (A w)‖) := by
      have hw' := hA w hw
      have hAd : HasDerivAt A (t - s) w := by
        simpa [A] using ((hasDerivAt_id w).const_mul (t - s)).add_const s
      have hγd := (hγ.2.2.2 (A w) ⟨hs.trans hw'.1, hw'.2.trans ht⟩).differentiableAt (by simp)
      have hd := (hF _ hw').differentiableAt.hasDerivAt.comp w
        (hγd.hasDerivAt.scomp w hAd)
      have hdd := hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) w hw)
      have hρ := lifted_arc_density hp (hγD _ hw') c (hc hw')
      change derivWithin η (Icc 0 1) w = deriv F (γ (A w)) * ((t - s) • deriv γ (A w)) at hdd
      change chartDensity U c (F (γ (A w))) * ‖derivWithin η (Icc 0 1) w‖ = _
      rw [hdd, norm_mul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst.le)]
      change chartDensity U c (F (γ (A w))) * ‖deriv F (γ (A w))‖ =
        SchwarzSpec.diskDensity (γ (A w)) at hρ
      rw [← hρ]
      ring
    unfold arcLength
    let g : ℝ → ℝ := fun w => SchwarzSpec.diskDensity (γ w) * ‖deriv γ w‖
    have hgc : ContinuousOn g (Icc s t) := by
      have hγc : ContinuousOn γ (Icc s t) := fun w hw =>
        (hγ.2.2.2 w ⟨hs.trans hw.1, hw.2.trans ht⟩).continuousAt.continuousWithinAt
      have hγdc : ContinuousOn (deriv γ) (Icc s t) := fun w hw =>
        ((hγ.2.2.2 w ⟨hs.trans hw.1, hw.2.trans ht⟩).derivWithin (m := 0)
          (by simp)).continuousAt.continuousWithinAt
      exact (continuousOn_const.div (continuousOn_const.sub (hγc.norm.pow 2))
        fun w hw => (disk_gap_pos (hγD w hw)).ne').mul hγdc.norm
    have hAg : ContinuousOn (fun w => (t - s) * g (A w)) (Icc 0 1) :=
      continuousOn_const.mul (hgc.comp (by dsimp [A]; fun_prop) hA)
    calc
      _ = ENNReal.ofReal (∫ w in (0 : ℝ)..1, (t - s) * g (A w)) := by
        congr 1
        rw [intervalIntegral.integral_const_mul]
        change (∫ w in s..t, g w) = (t - s) * ∫ w in (0 : ℝ)..1, g (A w)
        simpa only [A, smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
          (intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) g (t - s) s).symm
      _ = ∫⁻ w in Icc (0 : ℝ) 1, ENNReal.ofReal ((t - s) * g (A w)) :=
        ofReal_intervalIntegral_eq zero_le_one hAg fun w hw =>
          mul_nonneg (sub_nonneg.mpr hst.le) (mul_nonneg
            (div_pos (by norm_num) (disk_gap_pos (hγD _ (hA w hw)))).le (norm_nonneg _))
      _ = _ := le_antisymm
        (setLIntegral_mono' measurableSet_Icc fun w hw => le_of_eq (congrArg ENNReal.ofReal (hspeed w hw).symm))
        (setLIntegral_mono' measurableSet_Icc fun w hw => le_of_eq (congrArg ENNReal.ofReal (hspeed w hw)))

private theorem project_minimizer {M : Model} {U : Set M.Point} {x : M.Point}
    {p : ℂ → M.Point} (hp : PointedDiskCover U x p) (a b : unitDisk) :
    Relation.ReflTransGen (domainStep U) (p a, 0)
      (p b, ENNReal.ofReal (SchwarzSpec.diskDistance a b)) := by
  obtain ⟨γ, hγ, hl⟩ := (diskDistance_pathLength a a.property b b.property).1
  have hγ' : IsSmoothPath unitDisk (γ 0) (γ 1) γ :=
    ⟨rfl, rfl, hγ.2.2⟩
  let path : I → M.Point := fun t => p (γ t)
  have hpath : Continuous path := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hγcont := (hγ'.2.2.2 t t.property).continuousAt.comp continuous_subtype_val.continuousAt
    exact ContinuousAt.comp (f := γ ∘ Subtype.val) (g := p)
      (((Germs.holomorphic_iff (M := .plane) (N := M) unitDisk p).mp hp.2.1.1).2
        _ (hγ'.2.2.1 t.property)).1 hγcont
  let charts : M.Chart → Set I := fun c => path ⁻¹' (chart c).source
  have ho (c : M.Chart) : IsOpen (charts c) := (chart_open c).preimage hpath
  have hcover : univ ⊆ ⋃ c, charts c := fun t _ =>
    mem_iUnion.mpr ⟨chosenChart M (path t), Germs.chart_valid M (path t)⟩
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hcover
  let g : ℝ → ℝ := fun w => SchwarzSpec.diskDensity (γ w) * ‖deriv γ w‖
  have hgc : ContinuousOn g (Icc 0 1) := by
    have hγc : ContinuousOn γ (Icc 0 1) := fun w hw =>
      (hγ.2.2.2 w hw).continuousAt.continuousWithinAt
    exact (continuousOn_const.div (continuousOn_const.sub (hγc.norm.pow 2))
      fun w hw => (disk_gap_pos (hγ.2.2.1 hw)).ne').mul
      (continuousOn_path_deriv hγ.2.2.2).norm
  have hgi {s t : I} (hst : s ≤ t) : IntervalIntegrable g volume s t :=
    (hgc.mono (Icc_subset_Icc s.property.1 t.property.2)).intervalIntegrable_of_Icc hst
  have hgn {s t : I} (hst : s ≤ t) : 0 ≤ ∫ w in (s : ℝ)..t, g w := by
    apply intervalIntegral.integral_nonneg hst
    intro w hw
    exact mul_nonneg (div_pos (by norm_num)
      (disk_gap_pos (hγ.2.2.1 ⟨s.property.1.trans hw.1, hw.2.trans t.property.2⟩))).le (norm_nonneg _)
  let P : I → M.Point × ℝ≥0∞ := fun z => (path z, ENNReal.ofReal (∫ w in (0 : ℝ)..z, g w))
  have hP0 : P 0 = (p a, 0) := by simp [P, path, hγ.1]
  have hP1 : P 1 = (p b, ENNReal.ofReal (SchwarzSpec.diskDistance a b)) := by
    refine Prod.ext (by simpa [P, path] using congrArg p hγ.2.1) ?_
    exact congrArg ENNReal.ofReal hl
  have hchain (j : ℕ) : Relation.ReflTransGen (domainStep U) (P 0) (P (t j)) := by
    induction j with
    | zero => rw [ht0]
    | succ n ih =>
      have hst := htmono (Nat.le_succ n)
      rcases hst.eq_or_lt with he | hlt
      · rw [← he]
        exact ih
      · obtain ⟨c, hc⟩ := hsub n
        have hγc : MapsTo (p ∘ γ) (Icc (t n : ℝ) (t (n + 1) : ℝ)) (chart c).source := by
          intro w hw
          exact hc (show (⟨w, (Icc_subset_Icc (t n).property.1 (t (n + 1)).property.2) hw⟩ : I)
            ∈ Icc (t n) (t (n + 1)) from hw)
        have hh := project_chart_arc hp hγ' hlt (t n).property.1 (t (n + 1)).property.2 c hγc
          (ENNReal.ofReal (∫ w in (0 : ℝ)..(t n : ℝ), g w))
        have hAdd : ENNReal.ofReal (∫ w in (0 : ℝ)..(t n : ℝ), g w) +
            ENNReal.ofReal (∫ w in (t n : ℝ)..(t (n+1) : ℝ), g w) =
            ENNReal.ofReal (∫ w in (0 : ℝ)..(t (n+1) : ℝ), g w) := by
          have hn0 : 0 ≤ ∫ w in (0 : ℝ)..(t n : ℝ), g w := hgn (s := 0) (t n).property.1
          have hi0 : IntervalIntegrable g volume 0 (t n : ℝ) := hgi (s := 0) (t n).property.1
          calc
            _ = ENNReal.ofReal ((∫ w in (0 : ℝ)..(t n : ℝ), g w) +
                (∫ w in (t n : ℝ)..(t (n+1) : ℝ), g w)) :=
              (ENNReal.ofReal_add hn0 (hgn hst)).symm
            _ = _ := congrArg ENNReal.ofReal
              (intervalIntegral.integral_add_adjacent_intervals hi0 (hgi hst))
        change domainStep U (P (t n)) (path (t (n+1)), _) at hh
        rw [hAdd] at hh
        exact ih.tail hh
  rw [← hP0, ← hP1, ← hn n le_rfl]
  exact hchain n

theorem distance_lift : distance_lift_type := by
  intro M U x p hp a ha y hy
  let A : unitDisk := ⟨a, ha⟩
  obtain ⟨b, hby, hmin⟩ := closest_lift hp A hy
  have hpC := cover_mapsTo hp.2.1 ha
  have hyC : y ∈ connectedComponentIn U (p a) := connectedComponentIn_eq hpC ▸ hy
  rw [domainDistance_eq U (p a) y hyC]
  have hc := project_minimizer hp A b
  rw [hby] at hc
  have hEq : sInf {L | Relation.ReflTransGen (domainStep U) (p a, 0) (y, L)} =
      ENNReal.ofReal (SchwarzSpec.diskDistance a b) := by
    have hm : ENNReal.ofReal (SchwarzSpec.diskDistance a b) ∈
        {L | Relation.ReflTransGen (domainStep U) (p a, 0) (y, L)} := hc
    apply le_antisymm (sInf_le hm)
    apply le_sInf
    intro L hL
    obtain ⟨d, hdy, hd⟩ := lift_chain hp A hL
    exact (ENNReal.ofReal_le_ofReal (hmin d hdy)).trans hd
  rw [hEq, ENNReal.toReal_ofReal (dist_nonneg.trans (euclidean_le_diskDistance ha b.property))]
  exact ⟨⟨⟨b, b.property, hby, rfl⟩, by
    rintro _ ⟨d, hd, hdy, rfl⟩
    exact hmin ⟨d, hd⟩ hdy⟩, ENNReal.ofReal_ne_top⟩

theorem distance_complete : distance_complete_type := complete_of_lift distance_lift

theorem distance_contract : distance_contract_type := contraction_of_lift distance_lift

theorem pointedCover_balls : pointedCover_balls_type := balls_of_lift distance_lift

theorem pointedCover_localIsometry : pointedCover_localIsometry_type :=
  local_isometry_of_lift distance_lift

def metricPathLength : metricPathLength_type := MetricSpec.metricPathLength

theorem path_length_contract : path_length_contract_type := by
  intro M N U V f hU hV hf hm γ hγ
  unfold MetricSpec.metricPathLength
  apply sSup_le
  rintro L ⟨n, t, ht, ht0, ht1, rfl⟩
  calc
    _ ≤ ∑ i : Fin n, domainDistance U (γ (t i.castSucc)) (γ (t i.succ)) :=
      Finset.sum_le_sum fun i _ =>
        distance_contract hU hV hf hm _ (hγ (t i.castSucc).property)
          _ (hγ (t i.succ).property)
    _ ≤ _ := by
      have hmem : (∑ i : Fin n, domainDistance U (γ (t i.castSucc)) (γ (t i.succ))) ∈
          {L | ∃ (m : ℕ) (s : Fin (m + 1) → Icc (0 : ℝ) 1),
            Monotone s ∧ s 0 = 0 ∧ s (Fin.last m) = 1 ∧
              L = ∑ i : Fin m, domainDistance U (γ (s i.castSucc)) (γ (s i.succ))} :=
        ⟨n, t, ht, ht0, ht1, rfl⟩
      exact le_sSup hmem

end YeChenII
