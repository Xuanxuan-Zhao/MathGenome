import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMarkedVariation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainVelocity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section

open Set Filter Metric D12Complex MeasureTheory
open scoped Topology NNReal

namespace YeChenExp

open private disk_open mem_disk chain_pair chain_transition_data disk_schwarz
  compact_disk_radius closedDisk_subset_unit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private holomorphic_limit_of_dense realSlope_eq_quotient from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainVelocity
open private pair_deriv_mul pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private ball_riemann ball_component from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem interval_subset_chain {A B J : ℝ} (hA : 0 ≤ A) (hB : B ≤ J) :
    Icc A B ⊆ Icc 0 J :=
  fun _ ht => ⟨hA.trans ht.1, ht.2.trans hB⟩

private theorem chart_transition_of_mem {U : ℝ → Set ℂ} {s t : ℝ}
    (ht : IsChainDomain (U t)) {x : ℂ} (hx : x ∈ U t) :
    chainTransition U s t (chainChart U t x) = chainChart U s x :=
  congrArg (chainChart U s) ((chain_pair ht).2.2.2.2.2 hx)

private theorem chart_at_time_lipschitz {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ chainEndTime Ω)
    {S : Set ℂ} (hc : IsCompact S) (hS : S ⊆ U B) :
    ∃ C : ℝ≥0, ∀ x ∈ S, LipschitzOnWith C (fun t => chainChart U t x) (Icc A B) := by
  have sub := interval_subset_chain hA hB
  have hB' := sub ⟨hAB.le, le_rfl⟩
  have hpair := chain_pair (hU.2.1 B hB').1
  have hcont : ContinuousOn (chainChart U B) (U B) :=
    fun x hx => (hpair.2.1.2 x hx).continuousAt.continuousWithinAt
  obtain ⟨r, _, hr, hrS⟩ :=
    compact_disk_radius (hc.image_of_continuousOn (hcont.mono hS))
      (image_subset_iff.mpr (hS.trans hpair.2.2.2.1))
  obtain ⟨C, hC⟩ :=
    chainTransition_displacement hΩ hU (closedBall 0 r) (isCompact_closedBall 0 r)
      (closedDisk_subset_unit hr)
  have bound (s t : ℝ) (hs : s ∈ Icc A B) (ht : t ∈ Icc A B) (hst : s ≤ t)
      (x : ℂ) (hx : x ∈ S) : dist (chainChart U t x) (chainChart U s x) ≤ C * (t - s) := by
    have hdom := (hU.2.1 t (sub ht)).1
    have htr := chain_transition_data hdom (hU.2.1 B hB').1 (hU.1 (sub ht) hB' ht.2)
    have hzx := hpair.2.2.2.1 (hS hx)
    have hnorm := disk_schwarz htr.1 htr.2.1 htr.2.2.2 hzx
    rw [chart_transition_of_mem (hU.2.1 B hB').1 (hS hx)] at hnorm
    have hz : chainChart U t x ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right]
      exact hnorm.trans (by simpa using hrS (mem_image_of_mem _ hx))
    rw [dist_comm, dist_eq_norm, ← chart_transition_of_mem hdom (hU.1 (sub ht) hB' ht.2 (hS hx))]
    exact hC s (sub hs) t (sub ht) hst _ hz
  refine ⟨C, fun x hx => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  rcases le_total s t with h | h
  · rw [dist_comm (chainChart U s x), Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound s t hs ht h x hx
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound t s ht hs h x hx

theorem chainMarkedChart_lipschitz :
    Specs.YeChenExp.CMarkedVariation.chainMarkedChart_lipschitz_type := by
  intro n Ω U hΩ hU A B hA hAB hB S hc hS
  have sub := interval_subset_chain hA hB
  have hB' := sub ⟨hAB.le, le_rfl⟩
  have hopen := (hU.2.1 B hB').1.1
  obtain ⟨δ, hδ, hδS⟩ := hc.exists_cthickening_subset_open hopen hS
  obtain ⟨C, hC⟩ := chart_at_time_lipschitz hΩ hU hA hAB hB hc.cthickening hδS
  let D : ℝ≥0 := ⟨δ, hδ.le⟩
  have hD : (D : ℝ) = δ := rfl
  refine ⟨max C (C / D), fun x hx => ⟨(hC x (self_subset_cthickening S hx)).weaken le_sup_left,
    (LipschitzOnWith.of_dist_le_mul ?_).weaken le_sup_right⟩⟩
  intro s hs t ht
  have hsub := (closedBall_subset_cthickening hx δ).trans hδS
  have hol (a : ℝ) (ha : a ∈ Icc A B) (y : ℂ) (hy : y ∈ closedBall x δ) :
      DifferentiableAt ℂ (chainChart U a) y :=
    (chain_pair (hU.2.1 a (sub ha)).1).2.1.2 y (hU.1 (sub ha) hB' ha.2 (hsub hy))
  let f : ℂ → ℂ := fun y => chainChart U s y - chainChart U t y
  have hfd (y : ℂ) (hy : y ∈ closedBall x δ) : DifferentiableAt ℂ f y :=
    (hol s hs y hy).sub (hol t ht y hy)
  have hcont : DiffContOnCl ℂ f (ball x δ) := by
    refine ⟨fun y hy => (hfd y (ball_subset_closedBall hy)).differentiableWithinAt,
      fun y hy => (hfd y (closure_ball_subset_closedBall hy)).continuousAt.continuousWithinAt⟩
  have est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hcont
    (C := (C : ℝ) * dist s t) (fun y hy => by
      have hn := (hC y (closedBall_subset_cthickening hx δ (sphere_subset_closedBall hy))).dist_le_mul s hs t ht
      simpa [f, dist_eq_norm] using hn)
  rw [show deriv f x = deriv (chainChart U s) x - deriv (chainChart U t) x from
    ((hol s hs x (mem_closedBall_self hδ.le)).hasDerivAt.sub
      (hol t ht x (mem_closedBall_self hδ.le)).hasDerivAt).deriv] at est
  simpa [dist_eq_norm, NNReal.coe_div, hD, div_mul_eq_mul_div] using est

private theorem marked_point_slope {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : B ≤ chainEndTime Ω) (hK : K ∈ Ioo A B)
    {V p : ℂ → ℂ} (hV : ∀ z ∈ unitDisk,
      V z = -(z * deriv (chainInitialTransition U K) z * p z))
    (hlim : TendstoLocallyUniformlyOn
      (fun t : ℝ => fun z =>
        (chainInitialTransition U t z - chainInitialTransition U K z) / (↑(t - K) : ℂ))
      V (𝓝[≠] K) unitDisk)
    {x : ℂ} (hx : x ∈ U B)
    (hcont : ContinuousWithinAt (fun t => chainChart U t x) (Icc A B) K) :
    Tendsto (fun t : ℝ => (chainChart U t x - chainChart U K x) / (↑(t - K) : ℂ))
      (𝓝[≠] K) (𝓝 (chainChart U K x * p (chainChart U K x))) := by
  let z := fun t => chainChart U t x
  let H := chainInitialTransition U K
  let l := 𝓝[≠] K
  have sub := interval_subset_chain hA hB
  have hinterval : Icc A B ∈ 𝓝 K := Icc_mem_nhds hK.1 hK.2
  have hevent : Icc A B ∈ l := mem_nhdsWithin_of_mem_nhds hinterval
  have hzlim : Tendsto z l (𝓝 (z K)) := by
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr hinterval] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hK' := sub ⟨hK.1.le, hK.2.le⟩
  have hzero : (0 : ℝ) ∈ Icc 0 (chainEndTime Ω) := ⟨le_rfl, hK'.1.trans hK'.2⟩
  have hKK := (hU.2.1 K hK').1
  have hzK := (chain_pair hKK).2.2.2.1 (hU.1 hK' (sub ⟨hK.1.le.trans hK.2.le, le_rfl⟩) hK.2.le hx)
  have hdata := chain_transition_data (hU.2.1 0 hzero).1 hKK (hU.1 hzero hK' hK'.1)
  have hHd := hdata.1.2 _ hzK
  have hHne : deriv H (z K) ≠ 0 := by
    have hpairK := chain_pair hKK
    have hpair0 := chain_pair (hU.2.1 0 hzero).1
    have hmK := hpairK.2.2.1 hzK
    have hm0 := hU.1 hzero hK' hK'.1 hmK
    have h1 := pair_deriv_mul hpairK hzK
    have h2 := pair_deriv_mul (pair_symm hpair0) hm0
    change deriv (chainChart U 0 ∘ chainInverseChart U K) (z K) ≠ 0
    rw [deriv_comp _ (hpair0.2.1.2 _ hm0) (hpairK.1.2 _ hzK)]
    exact mul_ne_zero (right_ne_zero_of_mul (h2.trans_ne one_ne_zero))
      (right_ne_zero_of_mul (h1.trans_ne one_ne_zero))
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp disk_open (z K) hzK
  let S := closedBall (z K) (r / 2)
  have hSD : S ⊆ unitDisk := by
    intro w hw
    apply hrD
    rw [mem_ball]
    exact (mem_closedBall.mp hw).trans_lt (by linarith)
  have hzS : ∀ᶠ t in l, z t ∈ S := hzlim.eventually (closedBall_mem_nhds _ (by positivity))
  have hUV := (tendstoLocallyUniformlyOn_iff_forall_isCompact disk_open).mp hlim
    S hSD (isCompact_closedBall _ _)
  have hVdiff : DifferentiableAt ℂ V (z K) :=
    ((hlim.differentiableOn ((show ∀ᶠ t in l, t ∈ Icc A B from hevent).mono fun t ht =>
      fun w hw => (((chain_transition_data (hU.2.1 0 hzero).1 (hU.2.1 t (sub ht)).1
        (hU.1 hzero (sub ht) (sub ht).1)).1.2 w hw).sub
          (hdata.1.2 w hw)).div_const (↑(t-K) : ℂ) |>.differentiableWithinAt)
      disk_open).differentiableAt (disk_open.mem_nhds hzK))
  let F := fun t : ℝ => fun w =>
    (chainInitialTransition U t w - H w) / (↑(t - K) : ℂ)
  have hEval : Tendsto (fun t => F t (z t)) l (𝓝 (V (z K))) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hVlim := Metric.tendsto_nhds.mp (hVdiff.continuousAt.tendsto.comp hzlim)
      (ε / 2) (by positivity)
    filter_upwards [tendstoUniformlyOn_iff.mp hUV (ε / 2) (by positivity), hzS, hVlim]
      with t ht hzt hv
    have hh := ht (z t) hzt
    change dist (V (z t)) (F t (z t)) < ε / 2 at hh
    have htri := dist_triangle (F t (z t)) (V (z t)) (V (z K))
    rw [dist_comm (V (z t))] at hh
    change dist (V (z t)) (V (z K)) < ε / 2 at hv
    exact htri.trans_lt (by linarith)
  have hDS : Tendsto (fun t => dslope H (z K) (z t)) l (𝓝 (deriv H (z K))) := by
    change DifferentiableAt ℂ H (z K) at hHd
    have hds : ContinuousAt (dslope H (z K)) (z K) := continuousAt_dslope_same.mpr hHd
    simpa only [dslope_same, Function.comp_def] using hds.tendsto.comp hzlim
  have hfinal := hEval.neg.div hDS hHne
  rw [hV _ hzK] at hfinal
  have heq : -( -(z K * deriv H (z K) * p (z K))) / deriv H (z K) = z K * p (z K) := by
    field_simp
  rw [heq] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hevent, self_mem_nhdsWithin (s := ({K} : Set ℝ)ᶜ),
    hDS.eventually (isOpen_ne.mem_nhds hHne)] with t ht hne hds
  have hdom := (hU.2.1 t (sub ht)).1
  have hB' := sub ⟨hK.1.le.trans hK.2.le, le_rfl⟩
  have htx := hU.1 (sub ht) hB' ht.2 hx
  have hHt : chainInitialTransition U t (z t) = chainChart U 0 x :=
    chart_transition_of_mem hdom htx
  have hHK : H (z K) = chainChart U 0 x :=
    chart_transition_of_mem hKK (hU.1 hK' hB' hK.2.le hx)
  change -(F t (z t)) / dslope H (z K) (z t) = (z t - z K) / (↑(t - K) : ℂ)
  have ha : H (z t) - H (z K) = (z t - z K) * dslope H (z K) (z t) := by
    simpa [smul_eq_mul] using (sub_smul_dslope H (z K) (z t)).symm
  have hne' : (↑(t - K) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  dsimp only [F]
  rw [hHt, ← hHK, ← neg_div, neg_sub, ha]
  field_simp

theorem chainMarkedChart_velocity :
    Specs.YeChenExp.CMarkedVariation.chainMarkedChart_velocity_type := by
  intro n Ω U hΩ hU A B K hA hAB hB hK V p hp hV hlim
  let z := chainChart U K
  let v := fun a : ℂ => a * p a
  let F := fun t : ℝ => fun x => (chainChart U t x - z x) / (↑(t - K) : ℂ)
  let l := 𝓝[≠] K
  have sub := interval_subset_chain hA hB
  have hI : Icc A B ∈ l := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hK.1 hK.2)
  have hK' : K ∈ Icc A B := ⟨hK.1.le, hK.2.le⟩
  have hB' := sub ⟨hAB.le, le_rfl⟩
  have hOpen := (hU.2.1 B hB').1.1
  have hd (t : ℝ) (ht : t ∈ Icc A B) (x : ℂ) (hx : x ∈ U B) :
      DifferentiableAt ℂ (chainChart U t) x :=
    (chain_pair (hU.2.1 t (sub ht)).1).2.1.2 x (hU.1 (sub ht) hB' ht.2 hx)
  have hfd (t : ℝ) (ht : t ∈ Icc A B) (x : ℂ) (hx : x ∈ U B) : DifferentiableAt ℂ (F t) x :=
    ((hd t ht x hx).sub (hd K hK' x hx)).div_const _
  have hpoint (x : ℂ) (hx : x ∈ U B) : Tendsto (fun t => F t x) l (𝓝 ((v ∘ z) x)) := by
    obtain ⟨C, hC⟩ := chart_at_time_lipschitz hΩ hU hA hAB hB (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr hx)
    exact marked_point_slope hU hA hB hK hV hlim hx
      ((hC x (mem_singleton _)).continuousOn K hK')
  obtain ⟨g, _, hg⟩ := holomorphic_limit_of_dense (l := l) (A := U B) hOpen
    Subset.rfl subset_closure hI (fun t ht => ⟨hOpen, hfd t ht⟩) (v := v ∘ z)
    (by
      intro S hc hS
      obtain ⟨C, hC⟩ := chart_at_time_lipschitz hΩ hU hA hAB hB hc hS
      refine ⟨C, C.coe_nonneg, fun t ht x hx => ?_⟩
      by_cases he : t = K
      · simp [F, he]
      · have h := (hC x hx).dist_le_mul t ht K hK'
        rw [dist_eq_norm, Real.dist_eq] at h
        simpa only [F, z, norm_div, Complex.norm_real, Real.norm_eq_abs] using
          (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mpr h)
    hpoint
  have hloc : TendstoLocallyUniformlyOn F (v ∘ z) l (U B) :=
    hg.congr_right fun x hx => tendsto_nhds_unique (hg.tendsto_at hx) (hpoint x hx)
  refine ⟨hloc, (hloc.deriv ((show ∀ᶠ t in l, t ∈ Icc A B from hI).mono fun t ht x hx =>
    (hfd t ht x hx).differentiableWithinAt) hOpen).congr_inseparable ?_⟩
  refine (show ∀ᶠ t in l, t ∈ Icc A B from hI).mono fun t ht x hx => ?_
  exact .of_eq (((hd t ht x hx).hasDerivAt.sub (hd K hK' x hx).hasDerivAt).div_const _).deriv

private def diskFactor (z w : ℂ) : ℂ := 1 - star z * w

private theorem diskFactor_ne_zero {z w : ℂ} (hz : z ∈ unitDisk) (hw : w ∈ unitDisk) :
    diskFactor z w ≠ 0 := by
  intro he
  have hm : ‖star z * w‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_disk.mp hw).le).trans_lt (mem_disk.mp hz)
  rw [← eq_of_sub_eq_zero he, norm_one] at hm
  exact (lt_irrefl _ hm)

private theorem diskFactor_self {z : ℂ} (hz : z ∈ unitDisk) :
    ‖diskFactor z z‖ = 1 - ‖z‖ ^ 2 := by
  have hn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_disk.mp hz, norm_nonneg z]
  have he : diskFactor z z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    have h := Complex.mul_conj z
    change z * star z = _ at h
    rw [Complex.normSq_eq_norm_sq] at h
    rw [diskFactor, mul_comm (star z), h, Complex.ofReal_sub, Complex.ofReal_one]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

private theorem marked_chart_data {U : ℝ → Set ℂ} {t : ℝ}
    (h : IsChainDomain (U t)) {x : ℂ} (hx : x ∈ U t) :
    let z := chainChart U t x
    z ∈ unitDisk ∧ IsRiemannComponent (U t) x ∧ IsRiemannComponent unitDisk z ∧
      IsBiholomorphism (connectedComponentIn (U t) x) (connectedComponentIn unitDisk z)
        (chainChart U t) := by
  have hp := chain_pair h
  have hz := hp.2.2.2.1 hx
  refine ⟨hz, isRiemannComponent_of_domain h.1 h.2.1 h.2.2.1 hx,
    ball_riemann zero_lt_one hz, chainInverseChart U t, ?_⟩
  have hcomp : connectedComponentIn unitDisk (chainChart U t x) = unitDisk := ball_component hz
  rw [h.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx, hcomp]
  exact pair_symm hp

private theorem chart_deriv_ne_zero {U : ℝ → Set ℂ} {t : ℝ}
    (h : IsChainDomain (U t)) {x : ℂ} (hx : x ∈ U t) : deriv (chainChart U t) x ≠ 0 :=
  right_ne_zero_of_mul ((pair_deriv_mul (pair_symm (chain_pair h)) hx).trans_ne one_ne_zero)

private theorem marked_radius_log {U : ℝ → Set ℂ} {t : ℝ}
    (h : IsChainDomain (U t)) {x : ℂ} (hx : x ∈ U t) :
    let z := chainChart U t x
    Real.log (conformalRadius (U t) x) =
      Real.log ‖diskFactor z z‖ - Real.log ‖deriv (chainChart U t) x‖ := by
  obtain ⟨hz, hR, hD, hpair⟩ := marked_chart_data h hx
  have hd := norm_ne_zero_iff.mpr (chart_deriv_ne_zero h hx)
  have he := conformalRadius_covariance hR hD hpair
  rw [conformalRadius_unitDisk hz, ← diskFactor_self hz] at he
  dsimp only
  have hr : Specs.YeChenExp.Geometry.conformalRadius (U t) x ≠ 0 := (conformalRadius_pos hR).ne'
  rw [he, Real.log_mul hd hr]
  ring

private theorem marked_green_log {U : ℝ → Set ℂ} {t : ℝ}
    (h : IsChainDomain (U t)) {x y : ℂ} (hx : x ∈ U t) (hy : y ∈ U t) (hne : x ≠ y) :
    let z := chainChart U t x
    let w := chainChart U t y
    (green (U t) x y).toReal = Real.log ‖diskFactor z w‖ - Real.log ‖z - w‖ := by
  obtain ⟨hz, hR, hD, hb⟩ := marked_chart_data h hx
  have hp := chain_pair h
  have hw := hp.2.2.2.1 hy
  have hc : y ∈ connectedComponentIn (U t) x := by
    rwa [h.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx]
  have hsep := (pair_symm hp).2.2.2.2.1.injOn.ne hx hy hne
  change Specs.YeChenExp.Green.planeGreen (U t) x y = _
  rw [← planeGreen_biholomorphic hR hD hb hc, planeGreen_unitDisk hz hw, norm_div,
    norm_sub_rev (chainChart U t y) (chainChart U t x)]
  change -Real.log (‖chainChart U t x - chainChart U t y‖ /
    ‖diskFactor (chainChart U t x) (chainChart U t y)‖) = _
  rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsep))
      (norm_ne_zero_iff.mpr (diskFactor_ne_zero hz hw))]
  ring

private theorem lipschitzOnWith_of_eqOn {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {C : ℝ≥0} {f g : α → β} (hf : LipschitzOnWith C f s) (h : EqOn f g s) :
    LipschitzOnWith C g s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [h hx, h hy] using hf.dist_le_mul x hx y hy

private theorem lipschitz_chart_factor {s : Set ℝ}
    {z w : ℝ → ℂ} {C D : ℝ≥0}
    (hz : LipschitzOnWith C z s) (hw : LipschitzOnWith D w s)
    (hzD : MapsTo z s unitDisk) (hwD : MapsTo w s unitDisk) :
    ∃ M : ℝ≥0, LipschitzOnWith M (fun t => diskFactor (z t) (w t)) s := by
  refine ⟨C + D, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  have hs := hz.dist_le_mul a ha b hb
  have ht := hw.dist_le_mul a ha b hb
  have h1 := (mem_disk.mp (hwD ha)).le
  have h2 : ‖star (z b)‖ ≤ 1 := by simpa using (mem_disk.mp (hzD hb)).le
  rw [dist_eq_norm] at hs ht ⊢
  rw [show diskFactor (z a) (w a) - diskFactor (z b) (w b) =
    -((star (z a) - star (z b)) * w a + star (z b) * (w a - w b)) from by
      unfold diskFactor
      ring, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← star_sub, norm_star, NNReal.coe_add, add_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hs)
    ((mul_le_of_le_one_left (norm_nonneg _) h2).trans ht)

private theorem lipschitz_log_norm {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    {f : ℝ → ℂ} {C : ℝ≥0} (hf : LipschitzOnWith C f s) (hpos : ∀ t ∈ s, f t ≠ 0) :
    ∃ M : ℝ≥0, LipschitzOnWith M (fun t => Real.log ‖f t‖) s := by
  obtain ⟨t, ht, hmin⟩ := hs.exists_isMinOn hne hf.continuousOn.norm
  let a : ℝ := ‖f t‖
  have ha : 0 < a := norm_pos_iff.mpr (hpos t ht)
  let L : ℝ≥0 := ⟨a⁻¹, by positivity⟩
  have hlog : LipschitzOnWith L Real.log (Ici a) := by
    apply (convex_Ici a).lipschitzOnWith_of_nnnorm_deriv_le
    · exact fun x hx => (Real.hasDerivAt_log (ha.trans_le hx).ne').differentiableAt
    · intro x hx
      have hpx : 0 < x := ha.trans_le hx
      change ‖deriv Real.log x‖ ≤ a⁻¹
      rw [(Real.hasDerivAt_log hpx.ne').deriv, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpx)]
      exact inv_anti₀ ha hx
  have hnorm := lipschitzWith_one_norm.lipschitzOnWith.comp hf (mapsTo_univ _ _)
  exact ⟨_, hlog.comp hnorm (fun x hx => hmin hx)⟩

theorem chainMarkedPotential_lipschitz :
    Specs.YeChenExp.CMarkedVariation.chainMarkedPotential_lipschitz_type := by
  intro n Ω U hΩ hU A B hA hAB hB x hx
  have sub := interval_subset_chain hA hB
  have hB' := sub ⟨hAB.le, le_rfl⟩
  have hs : (Icc A B).Nonempty := ⟨A, le_rfl, hAB.le⟩
  have hdom (t : ℝ) (ht : t ∈ Icc A B) : IsChainDomain (U t) :=
    (hU.2.1 t (sub ht)).1
  have hmem (t : ℝ) (ht : t ∈ Icc A B) : U B ⊆ U t := hU.1 (sub ht) hB' ht.2
  let z := fun t => chainChart U t x
  have hz (t : ℝ) (ht : t ∈ Icc A B) : z t ∈ unitDisk :=
    (chain_pair (hdom t ht)).2.2.2.1 (hmem t ht hx)
  obtain ⟨C, hC⟩ := chainMarkedChart_lipschitz hΩ hU hA hAB hB {x} isCompact_singleton
    (singleton_subset_iff.mpr hx)
  obtain ⟨hl, hld⟩ := hC x (mem_singleton _)
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hlF⟩ := lipschitz_chart_factor hl hl (fun t ht => hz t ht) (fun t ht => hz t ht)
    obtain ⟨_, hlogF⟩ := lipschitz_log_norm isCompact_Icc hs hlF
      (fun t ht => diskFactor_ne_zero (hz t ht) (hz t ht))
    obtain ⟨_, hlogD⟩ := lipschitz_log_norm isCompact_Icc hs hld
      (fun t ht => chart_deriv_ne_zero (hdom t ht) (hmem t ht hx))
    exact ⟨_, lipschitzOnWith_of_eqOn (hlogF.sub hlogD)
      (fun t ht => (marked_radius_log (hdom t ht) (hmem t ht hx)).symm)⟩
  · intro y hy hne
    obtain ⟨D, hD⟩ := chart_at_time_lipschitz hΩ hU hA hAB hB isCompact_singleton
      (singleton_subset_iff.mpr hy)
    have hlw := hD y (mem_singleton _)
    have hw (t : ℝ) (ht : t ∈ Icc A B) : chainChart U t y ∈ unitDisk :=
      (chain_pair (hdom t ht)).2.2.2.1 (hmem t ht hy)
    obtain ⟨_, hlF⟩ := lipschitz_chart_factor hl hlw (fun t ht => hz t ht) (fun t ht => hw t ht)
    obtain ⟨_, hlogF⟩ := lipschitz_log_norm isCompact_Icc hs hlF
      (fun t ht => diskFactor_ne_zero (hz t ht) (hw t ht))
    obtain ⟨_, hlogD⟩ := lipschitz_log_norm isCompact_Icc hs (hl.sub hlw)
      (fun t ht => sub_ne_zero.mpr ((pair_symm (chain_pair (hdom t ht))).2.2.2.2.1.injOn.ne
        (hmem t ht hx) (hmem t ht hy) hne))
    exact ⟨_, lipschitzOnWith_of_eqOn (hlogF.sub hlogD)
      (fun t ht => (marked_green_log (hdom t ht) (hmem t ht hx) (hmem t ht hy) hne).symm)⟩

private theorem hasDerivAt_log_norm {f : ℝ → ℂ} {K : ℝ} {d : ℂ}
    (hf : HasDerivAt f d K) (hn : f K ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) (d / f K).re K := by
  have hsq : HasDerivAt (fun t => ‖f t‖ ^ 2)
      (d * star (f K) + f K * star d).re K := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt K (hf.mul hf.star)
    convert hh using 1 <;> try rfl
    ext t
    have he := congrArg Complex.re (Complex.mul_conj (f t))
    change ‖f t‖ ^ 2 = (f t * star (f t)).re
    exact (Complex.normSq_eq_norm_sq _).symm.trans he.symm
  have hp : 0 < ‖f K‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  have h := ((Real.hasDerivAt_log hp.ne').comp K hsq).const_mul (1 / 2 : ℝ)
  convert h using 1
  · ext t
    simp [Real.log_pow, Function.comp_apply]
  · rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.mul_re, show ∀ c : ℂ, (star c).re = c.re from fun _ => rfl,
      show ∀ c : ℂ, (star c).im = -c.im from fun _ => rfl]
    field_simp
    ring

private theorem hasDerivAt_diskFactor {z w : ℝ → ℂ} {K : ℝ} {a b : ℂ}
    (hz : HasDerivAt z a K) (hw : HasDerivAt w b K) :
    HasDerivAt (fun t => diskFactor (z t) (w t))
      (-(star a * w K + star (z K) * b)) K := by
  simpa [diskFactor] using (hz.star.mul hw).const_sub (1 : ℂ)

theorem chainMarkedPotential_velocity :
    Specs.YeChenExp.CMarkedVariation.chainMarkedPotential_velocity_type := by
  intro n Ω U hΩ hU A B K hA hAB hB hK V p hp hV hlim x hx
  let v := fun a : ℂ => a * p a
  let Z := fun t => chainChart U t x
  let z := Z K
  have sub := interval_subset_chain hA hB
  have hB' := sub ⟨hAB.le, le_rfl⟩
  have hK' : K ∈ Icc A B := ⟨hK.1.le, hK.2.le⟩
  have hI : ∀ᶠ t in 𝓝 K, t ∈ Icc A B := Icc_mem_nhds hK.1 hK.2
  have hdom (t : ℝ) (ht : t ∈ Icc A B) : IsChainDomain (U t) :=
    (hU.2.1 t (sub ht)).1
  have hmem (t : ℝ) (ht : t ∈ Icc A B) : U B ⊆ U t := hU.1 (sub ht) hB' ht.2
  have hz : z ∈ unitDisk := (chain_pair (hdom K hK')).2.2.2.1 (hmem K hK' hx)
  obtain ⟨hpos, hspatial⟩ := chainMarkedChart_velocity hΩ hU hA hAB hB hK hp hV hlim
  have htime (y : ℂ) (hy : y ∈ U B) :
      HasDerivAt (fun t => chainChart U t y) (v (chainChart U K y)) K := by
    rw [hasDerivAt_iff_tendsto_slope]
    change Tendsto (fun t => slope (fun s => chainChart U s y) K t) _ _
    simpa only [realSlope_eq_quotient, Function.comp_apply] using hpos.tendsto_at hy
  have hZ : HasDerivAt Z (v z) K := htime x hx
  refine ⟨?_, ?_⟩
  · let f := fun t => deriv (chainChart U t) x
    have hf : HasDerivAt f (deriv (v ∘ chainChart U K) x) K := by
      rw [hasDerivAt_iff_tendsto_slope]
      change Tendsto (fun t => slope f K t) _ _
      simpa only [realSlope_eq_quotient, f] using hspatial.tendsto_at hx
    have hn := chart_deriv_ne_zero (hdom K hK') (hmem K hK' hx)
    have hvd : DifferentiableAt ℂ v z := differentiableAt_id.mul (hp.2 z hz)
    have hcd := (chain_pair (hdom K hK')).2.1.2 x (hmem K hK' hx)
    have hflog := hasDerivAt_log_norm hf hn
    have he : deriv (v ∘ chainChart U K) x = deriv v z * f K := deriv_comp x hvd hcd
    rw [he, mul_div_cancel_right₀ _ hn] at hflog
    have hFlog := hasDerivAt_log_norm (hasDerivAt_diskFactor hZ hZ) (diskFactor_ne_zero hz hz)
    have hd := (hFlog.sub hflog).congr_of_eventuallyEq
      (hI.mono fun t ht => marked_radius_log (hdom t ht) (hmem t ht hx))
    convert hd using 1
    change -(deriv v z + (star (v z) * z + star z * v z) / diskFactor z z).re =
      (-(star (v z) * z + star z * v z) / diskFactor z z).re - (deriv v z).re
    rw [neg_div, Complex.neg_re, Complex.add_re]
    ring
  · intro y hy hne
    let W := fun t => chainChart U t y
    let w := W K
    have hw : w ∈ unitDisk := (chain_pair (hdom K hK')).2.2.2.1 (hmem K hK' hy)
    have hW : HasDerivAt W (v w) K := htime y hy
    have hsep : z ≠ w := (pair_symm (chain_pair (hdom K hK'))).2.2.2.2.1.injOn.ne
      (hmem K hK' hx) (hmem K hK' hy) hne
    have hDlog := hasDerivAt_log_norm (hZ.sub hW) (sub_ne_zero.mpr hsep)
    have hFlog := hasDerivAt_log_norm (hasDerivAt_diskFactor hZ hW) (diskFactor_ne_zero hz hw)
    have hd := (hFlog.sub hDlog).congr_of_eventuallyEq
      (hI.mono fun t ht => marked_green_log (hdom t ht) (hmem t ht hx) (hmem t ht hy) hne)
    convert hd using 1
    change -((v z - v w) / (z - w) +
      (star (v z) * w + star z * v w) / diskFactor z w).re =
      (-(star (v z) * w + star z * v w) / diskFactor z w).re -
        ((v z - v w) / (z - w)).re
    rw [neg_div, Complex.neg_re, Complex.add_re]
    ring

theorem chainMarkedRate_diagonal :
    Specs.YeChenExp.CMarkedVariation.chainMarkedRate_diagonal_type := by
  intro v z hz hv
  have hds : Tendsto (dslope v z) (𝓝[≠] z) (𝓝 (deriv v z)) := by
    simpa only [dslope_same] using
      (continuousAt_dslope_same.mpr hv).tendsto.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun w => (v z - v w) / (z - w)) (𝓝[≠] z) (𝓝 (deriv v z)) := by
    refine hds.congr' (eventually_mem_nhdsWithin.mono ?_)
    intro w hw
    have hne : w ≠ z := hw
    rw [dslope_of_ne _ hne, slope_def_field, ← neg_div_neg_eq (v w - v z) (w - z),
      neg_sub, neg_sub]
  have hid : Tendsto id (𝓝[≠] z) (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hvlim := hv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
  have hpart := ((tendsto_const_nhds (x := star (v z))).mul hid).add
    ((tendsto_const_nhds (x := star z)).mul hvlim)
  have hden := (tendsto_const_nhds (x := (1 : ℂ))).sub
    ((tendsto_const_nhds (x := star z)).mul hid)
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (hd.add (hpart.div hden (diskFactor_ne_zero hz hz)))

private theorem disk_one_sub_ne_zero {z : ℂ} (hz : z ∈ unitDisk) : 1 - z ≠ 0 := by
  intro he
  have h : (1 : ℂ) = z := eq_of_sub_eq_zero he
  have hn := mem_disk.mp hz
  rw [← h, norm_one] at hn
  exact (lt_irrefl _ hn)

private theorem re_cayley_eq_poisson {z : ℂ} :
    ((1 + z) / (1 - z)).re = Specs.YeChenExp.CChainDef.chainPoissonKernel z 1 := by
  change ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← add_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

theorem chainMarkedRate_direction_one :
    Specs.YeChenExp.CMarkedVariation.chainMarkedRate_direction_one_type := by
  intro z w hz hw hzw
  let a := (1 + z) / (1 - z)
  let b := (1 + w) / (1 - w)
  have hnz := disk_one_sub_ne_zero hz
  have hnw := disk_one_sub_ne_zero hw
  have hns : 1 - star z ≠ 0 := by
    simpa only [star_sub, star_one, star_ne_zero] using star_ne_zero.mpr hnz
  have hd : 1 - star z * w ≠ 0 := diskFactor_ne_zero hz hw
  have hd' : 1 - w * star z ≠ 0 := by simpa only [mul_comm w] using hd
  have he : (z * a - w * b) / (z - w) +
      (star (z * a) * w + star z * (w * b)) / (1 - star z * w) =
        (a + star a) / 2 * b + (a - star a) / 2 := by
    dsimp only [a, b]
    simp only [star_mul, star_div₀, star_add, star_sub, star_one]
    field_simp [hnz, hnw, hns, hd, hd', sub_ne_zero.mpr hzw]
    ring
  change ((z * a - w * b) / (z - w) +
    (star (z * a) * w + star z * (w * b)) / (1 - star z * w)).re = _
  rw [he, ← re_cayley_eq_poisson (z := z), ← re_cayley_eq_poisson (z := w)]
  change (((a + star a) / 2) * b + (a - star a) / 2).re = a.re * b.re
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, ← Complex.ofReal_ofNat,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_im,
    show ∀ q : ℂ, (star q).re = q.re from fun _ => rfl,
    show ∀ q : ℂ, (star q).im = -q.im from fun _ => rfl]
  ring

end YeChenExp
