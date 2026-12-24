import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWinding
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFold
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClOnto
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Winding
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter MeasureTheory Function
open scoped Topology unitInterval
open ClWindingSpec
open WindingSpec (Avoids circleParam circleImageLoop mulLoop zpowLoop zpowLoop_avoids)
open GermSpec (Model Holomorphic ComponentwiseNonconstant degree)
open private coefficient_congr_open disk_inj_nonconstant holomorphic_restrict
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFold

private def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem phase_ne {z : ℂ} (hz : z ≠ 0) : phase z ≠ 0 :=
  div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private theorem phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  simp only [phase, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

private theorem phase_continuousAt {z : ℂ} (hz : z ≠ 0) : ContinuousAt phase z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private theorem circleParam_dist (c : ℂ) {s : ℝ} (hs : 0 ≤ s) (t : I) :
    dist (circleParam c s t) c = s := by
  rw [circleParam, dist_eq_norm, circleMap, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem phase_circleParam (c : ℂ) {s : ℝ} (hs : 0 < s) (t : I) :
    phase (circleParam c s t - c) = circleParam 0 1 t := by
  have hn : ‖circleParam c s t - c‖ = s := (dist_eq_norm ..).symm.trans
    (circleParam_dist c hs.le t)
  rw [phase, hn, circleParam, circleParam, circleMap, circleMap, add_sub_cancel_left]
  push_cast
  simp only [zero_add, one_mul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')

private theorem winding_eq_of_loop_eq {γ δ : Loop ℂ} (h : ∀ t, γ.val t = δ.val t)
    (hγ : Avoids γ 0) (hδ : Avoids δ 0) :
    windingNumber γ 0 hγ = windingNumber δ 0 hδ := by
  have hh : γ = δ := Subtype.ext (ContinuousMap.ext h)
  subst δ
  rfl

theorem angularModel_winding : angularModel_winding_type := by
  intro μ c R k hModel g hg hgn hμ s hs hsR hc hn
  obtain ⟨τ, hτ, hτn, hAE⟩ := hModel
  let V := disk c R \ {c}
  have hV : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hC : ContinuousOn (fun z => phase (z - c) ^ k * τ z) V := by
    apply ContinuousOn.mul _ (hτ.mono sdiff_subset)
    intro z hz
    exact ((phase_continuousAt (sub_ne_zero.mpr hz.2)).comp (f := fun w : ℂ => w - c) (x := z)
      (by fun_prop)).continuousWithinAt.zpow₀ k
      (Or.inl (phase_ne (sub_ne_zero.mpr hz.2)))
  let : Measure.IsOpenPosMeasure DiskSpec.planeArea := inferInstanceAs
    (Measure.IsOpenPosMeasure (volume : Measure ℂ))
  have heq := Measure.eqOn_open_of_ae_eq (hμ.symm.trans hAE) hV hg hC
  let γ := circleImageLoop univ id continuousOn_id 0 1 (fun _ => mem_univ _)
  have hγ : Avoids γ 0 := by
    intro t ht
    have hh := circleParam_dist 0 (s := 1) zero_le_one t
    change circleParam 0 1 t = 0 at ht
    rw [ht, dist_self] at hh
    exact zero_ne_one hh
  have hsub : Metric.closedBall c s ⊆ disk c R :=
    fun z hz => (Metric.mem_closedBall.mp hz).trans_lt hsR
  let δ := circleImageLoop _ τ (hτ.mono hsub) c s
    (WindingSpec.circleParam_mem_closedBall c hs.le)
  have hδ : Avoids δ 0 := fun t => hτn _ (hsub
    (WindingSpec.circleParam_mem_closedBall c hs.le t))
  have hprod : Avoids (mulLoop (zpowLoop γ hγ k) δ) 0 :=
    fun t => mul_ne_zero (zpowLoop_avoids γ hγ k t) (hδ t)
  change windingNumber _ 0 hn = k
  calc
    windingNumber _ 0 hn = windingNumber _ 0 hprod := by
      apply winding_eq_of_loop_eq
      intro t
      change g (circleParam c s t) = circleParam 0 1 t ^ k * τ (circleParam c s t)
      rw [heq (hc t)]
      change phase (circleParam c s t - c) ^ k * _ = _
      rw [phase_circleParam c hs t]
    _ = k := by
      change WindingSpec.windingNumber _ 0 hprod = _
      rw [windingNumber_mul (zpowLoop γ hγ k) δ (zpowLoop_avoids γ hγ k) hδ hprod,
        windingNumber_zpow γ hγ k, windingNumber_positiveCircle 0 1 one_pos hγ]
      have hz : WindingSpec.windingNumber δ 0 hδ = 0 :=
        windingNumber_disk c s hs.le τ (hτ.mono hsub) 0 (fun z hz => hτn z (hsub hz))
      rw [hz, mul_one, add_zero]


private theorem restrictAE {g h : ℂ → ℂ} {V W : Set ℂ} (hVW : V ⊆ W)
    (he : g =ᵐ[planeArea.restrict W] h) : g =ᵐ[planeArea.restrict V] h :=
  he.filter_mono (ae_mono (Measure.restrict_mono hVW le_rfl))

private theorem disk_subset_disk {c : ℂ} {r R : ℝ} (h : r ≤ R) :
    disk c r ⊆ disk c R := Metric.ball_subset_ball h

private theorem angularModel_mono {μ : ℂ → ℂ} {c : ℂ} {r R : ℝ} {k : ℤ}
    (h : AngularModel μ c R k) (hr : r ≤ R) : AngularModel μ c r k := by
  obtain ⟨τ, hτ, hn, hae⟩ := h
  exact ⟨τ, hτ.mono (disk_subset_disk hr), fun z hz => hn z (disk_subset_disk hr hz),
    restrictAE (sdiff_subset_sdiff_left (disk_subset_disk hr)) hae⟩

private theorem angularModel_congr {μ ν : ℂ → ℂ} {c : ℂ} {r : ℝ} {k : ℤ}
    (h : AngularModel μ c r k)
    (he : ν =ᵐ[planeArea.restrict (disk c r \ {c})] μ) : AngularModel ν c r k := by
  obtain ⟨τ, hτ, hn, hae⟩ := h
  exact ⟨τ, hτ, hn, he.trans hae⟩

private theorem angularModel_representative {μ : ℂ → ℂ} {c : ℂ} {r : ℝ} {k : ℤ}
    (h : AngularModel μ c r k) :
    ∃ g, ContinuousOn g (disk c r \ {c}) ∧ (∀ z ∈ disk c r \ {c}, g z ≠ 0) ∧
      μ =ᵐ[planeArea.restrict (disk c r \ {c})] g := by
  obtain ⟨τ, hτ, hn, hae⟩ := h
  refine ⟨fun z => phase (z - c) ^ k * τ z, ContinuousOn.mul ?_ (hτ.mono sdiff_subset),
    fun z hz => mul_ne_zero (zpow_ne_zero _ (phase_ne (sub_ne_zero.mpr hz.2))) (hn z hz.1),
    hae⟩
  intro z hz
  exact ((phase_continuousAt (sub_ne_zero.mpr hz.2)).comp (f := fun w : ℂ => w - c) (x := z)
    (by fun_prop)).continuousWithinAt.zpow₀ k
    (Or.inl (phase_ne (sub_ne_zero.mpr hz.2)))

private theorem angularModel_unique {μ : ℂ → ℂ} {c : ℂ} {R T : ℝ} {k l : ℤ}
    (hR : 0 < R) (hT : 0 < T) (hk : AngularModel μ c R k) (hl : AngularModel μ c T l) :
    k = l := by
  let r := min R T
  have hr : 0 < r := lt_min hR hT
  have hkr := angularModel_mono hk (min_le_left R T)
  have hlr := angularModel_mono hl (min_le_right R T)
  obtain ⟨g, hg, hn, hae⟩ := angularModel_representative hkr
  have hs : 0 < r / 2 := by positivity
  have hsR : r / 2 < r := by linarith
  have hc (t : I) : circleParam c (r / 2) t ∈ disk c r \ {c} := by
    refine ⟨?_, ?_⟩
    · change dist _ _ < _
      rw [circleParam_dist c hs.le]
      exact hsR
    · intro ht
      have ht' : circleParam c (r / 2) t = c := ht
      have ht'' := circleParam_dist c hs.le t
      rw [ht', dist_self] at ht''
      linarith
  have hgn : Avoids (circleImageLoop _ g hg c (r / 2) hc) 0 := fun t => hn _ (hc t)
  exact (angularModel_winding μ c r k hkr g hg hn hae _ hs hsR hc hgn).symm.trans
    (angularModel_winding μ c r l hlr g hg hn hae _ hs hsR hc hgn)

private theorem phase_pull_factor {z : ℂ} (hz : z ≠ 0) :
    star z / z = phase z ^ (-2 : ℤ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hc : z * star z = (‖z‖ : ℂ) ^ 2 := by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast, phase, div_pow, inv_div]
  apply (div_eq_div_iff hz (pow_ne_zero 2 hz)).mpr
  linear_combination z * hc

private theorem phase_pow (z : ℂ) (n : ℕ) : phase (z ^ n) = phase z ^ n := by
  simp only [phase, norm_pow, Complex.ofReal_pow, div_pow]

open private coordinate_order analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem angularModel_plane_pull {g μ : ℂ → ℂ} {O : Set ℂ} {c : ℂ} {R : ℝ} {k : ℤ}
    (hg : Holomorphic (M := .plane) (N := .plane) O g)
    (hnc : ComponentwiseNonconstant O g) (hc : c ∈ O) (hR : 0 < R)
    (hm : AngularModel μ (g c) R k) :
    ∃ s : ℝ, 0 < s ∧ disk c s ⊆ O ∧
      AngularModel (planeBeltramiPull g μ) c s
        ((degree (M := .plane) (N := .plane) g c : ℤ) * k -
          2 * ((degree (M := .plane) (N := .plane) g c : ℤ) - 1)) := by
  let e := degree (M := .plane) (N := .plane) g c
  obtain ⟨τ, hτ, hτn, hμ⟩ := hm
  have hs0 : c ∈ (GermSpec.chart (M := .plane) ()).source := mem_univ _
  have ht0 : g c ∈ (GermSpec.chart (M := .plane) ()).source := mem_univ _
  obtain ⟨hord, he⟩ := coordinate_order hg hnc hc hs0 ht0
  have hdo := (Germs.derivative_order () () hg hnc hc hs0 ht0).1
  have ha : AnalyticAt ℂ g c :=
    analytic_germ.mp (((Germs.holomorphic_iff (M := .plane) (N := .plane) O g).mp hg).2 c hc |>.2 () () hs0 ht0)
  obtain ⟨A, hA, hAn, hAg⟩ := (AnalyticAt.analyticOrderAt_eq_natCast
    (ha.sub analyticAt_const : AnalyticAt ℂ (fun z => g z - g c) c)).mp hord
  change ∀ᶠ z in 𝓝 c, g z - g c = (z - c) ^ e * A z at hAg
  obtain ⟨B, hB, hBn, hBg⟩ := (ha.deriv.analyticOrderAt_eq_natCast (n := e - 1)).mp hdo
  have hAe : ∀ᶠ z in 𝓝 c, A z ≠ 0 := hA.continuousAt (isOpen_ne.mem_nhds hAn)
  have hBe : ∀ᶠ z in 𝓝 c, B z ≠ 0 := hB.continuousAt (isOpen_ne.mem_nhds hBn)
  have hge : ∀ᶠ z in 𝓝 c, g z ∈ disk (g c) R :=
    ha.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hamp : ∀ᶠ z in 𝓝 c, AnalyticAt ℂ A z ∧ AnalyticAt ℂ B z :=
    hA.eventually_analyticAt.and hB.eventually_analyticAt
  have hOpen := ((Germs.holomorphic_iff (M := .plane) (N := .plane) O g).mp hg).1
  obtain ⟨s, hs, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ∀ᶠ z in 𝓝 c, z ∈ O from hOpen.mem_nhds hc).and
      (hAg.and (hBg.and (hAe.and (hBe.and (hge.and hamp))))))
  have hsub : disk c s ⊆ O := fun z hz => (hsmall _ hz).1
  let P := disk c s \ {c}
  let Q := disk (g c) R \ {g c}
  have hP : IsOpen P := Metric.isOpen_ball.sdiff isClosed_singleton
  have hQ : IsOpen Q := Metric.isOpen_ball.sdiff isClosed_singleton
  have hmap : MapsTo g (disk c s) (disk (g c) R) := fun z hz => (hsmall _ hz).2.2.2.2.2.1
  have hmapP : MapsTo g P Q := by
    intro z hz
    refine ⟨hmap hz.1, ?_⟩
    change g z ≠ g c
    apply sub_ne_zero.mp
    rw [(hsmall _ hz.1).2.1]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz.2)) (hsmall _ hz.1).2.2.2.1
  have hgP := holomorphic_restrict hg hP (sdiff_subset.trans hsub)
  have hncP : ComponentwiseNonconstant P g := by
    intro z hz hh
    have hh' : g =ᶠ[𝓝 z] fun _ => g z :=
      (show ∀ᶠ w in 𝓝 z, w ∈ connectedComponentIn P z from
        (hP.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hz)).mono hh
    have hd : deriv g z = 0 := by simpa using hh'.deriv_eq
    rw [(hsmall _ hz.1).2.2.1, smul_eq_mul] at hd
    exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz.2)) (hsmall _ hz.1).2.2.2.2.1) hd
  let T (z : ℂ) := (phase (A z) ^ k * τ (g z)) * (star (B z) / B z)
  have hT : ContinuousOn T (disk c s) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul _ (hτ.comp (fun z hz =>
        (hg.2 z (hsub hz)).continuousAt.continuousWithinAt) hmap)
      intro z hz
      have h := hsmall _ hz
      exact ((phase_continuousAt h.2.2.2.1).comp
        h.2.2.2.2.2.2.1.continuousAt).continuousWithinAt.zpow₀ k (Or.inl (phase_ne h.2.2.2.1))
    · have hBc : ContinuousOn B (disk c s) := fun z hz =>
        (hsmall _ hz).2.2.2.2.2.2.2.continuousAt.continuousWithinAt
      exact (Complex.continuous_conj.continuousOn.comp hBc (mapsTo_univ _ _)).div hBc
        (fun z hz => (hsmall _ hz).2.2.2.2.1)
  have hTn : ∀ z ∈ disk c s, T z ≠ 0 := by
    intro z hz
    have h := hsmall _ hz
    exact mul_ne_zero
      (mul_ne_zero (zpow_ne_zero _ (phase_ne h.2.2.2.1)) (hτn _ (hmap hz)))
      (div_ne_zero (star_ne_zero.mpr h.2.2.2.2.1) h.2.2.2.2.1)
  have hPull := coefficientPull_ae hgP hncP hQ hmapP hμ
  simp only [coefficientPull_coordinates.1] at hPull
  refine ⟨s, hs, hsub, T, hT, hTn, hPull.trans ?_⟩
  apply (ae_restrict_iff' hP.measurableSet).mpr
  filter_upwards with z hz
  have h := hsmall _ hz.1
  have hz0 := sub_ne_zero.mpr hz.2
  change beltramiPullValue (deriv g z) (phase (g z - g c) ^ k * τ (g z)) =
    phase (z - c) ^ ((e : ℤ) * k - 2 * ((e : ℤ) - 1)) * T z
  have hfg : g z - g c = (z - c) ^ e * A z := h.2.1
  have hdg : deriv g z = (z - c) ^ (e - 1) * B z := h.2.2.1
  change (phase (g z - g c) ^ k * τ (g z)) * (star (deriv g z) / deriv g z) = _
  rw [hfg, hdg]
  have hphase : phase ((z - c) ^ e * A z) ^ k =
      phase (z - c) ^ ((e : ℤ) * k) * phase (A z) ^ k := by
    rw [phase_mul, mul_zpow, phase_pow, zpow_mul, zpow_natCast]
  have hez : (↑(e - 1) : ℤ) = (e : ℤ) - 1 := by omega
  have hder : star ((z - c) ^ (e - 1) * B z) / ((z - c) ^ (e - 1) * B z) =
      phase (z - c) ^ (-(2 * ((e : ℤ) - 1))) * (star (B z) / B z) := by
    rw [star_mul, star_pow, mul_comm (star (B z)), mul_div_mul_comm, ← div_pow, phase_pull_factor hz0,
      ← zpow_natCast (phase (z - c) ^ (-2 : ℤ)), ← zpow_mul, hez]
    ring_nf
  rw [hphase, hder, zpow_sub₀ (phase_ne hz0), zpow_neg, div_eq_mul_inv]
  unfold T
  ring


private theorem nonconstant_of_open_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace X]
    {U : Set X} {f : X → Y} (hU : IsOpen U)
    (hop : ∀ V, IsOpen V → V ⊆ U → IsOpen (f '' V))
    (hn : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) : ComponentwiseNonconstant U f := by
  intro x hx he
  have himg : f '' connectedComponentIn U x = {f x} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact he hy
    · exact singleton_subset_iff.mpr ⟨x, mem_connectedComponentIn hx, rfl⟩
  exact hn _ (himg ▸ hop _ hU.connectedComponentIn (connectedComponentIn_subset _ _))

private theorem nonconstant_of_injOn {X Y : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U : Set X} {f : X → Y} (hU : IsOpen U)
    (hn : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hi : InjOn f U) :
    ComponentwiseNonconstant U f := by
  intro x hx he
  have hc : connectedComponentIn U x = {x} :=
    Subset.antisymm (fun y hy => hi (connectedComponentIn_subset _ _ hy) hx (he hy))
      (singleton_subset_iff.mpr (mem_connectedComponentIn hx))
  exact hn _ (hc ▸ hU.connectedComponentIn (x := x))

open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private local instance : LocallyConnectedSpace S := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  let e := homeChart (M := .sphere) (GermSpec.chosenChart .sphere x)
  have hx : x ∈ e.source := by
    rw [show e.toPartialEquiv = _ from homeChart_equiv _]
    exact Germs.chart_valid .sphere x
  have hmem : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.continuousAt_symm (e.map_source hx)) (by simpa only [e.left_inv hx] using hU))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨e.symm '' Metric.ball (e x) r, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  · exact e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (hsub.trans inter_subset_left)
  · exact ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  · exact (convex_ball (e x) r).isConnected (Metric.nonempty_ball.mpr hr) |>.image _
      (e.continuousOn_symm.mono (hsub.trans inter_subset_left))

private theorem sphere_no_open_singleton (x : S) : ¬ IsOpen ({x} : Set S) :=
  not_isOpen_singleton x

private theorem injective_degree_one {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} {x : M.Point} (hf : Holomorphic U f)
    (hn : ComponentwiseNonconstant U f) (hi : InjOn f U) (hx : x ∈ U) :
    degree f x = 1 := by
  let c := GermSpec.chosenChart M x
  let d := GermSpec.chosenChart N (f x)
  obtain ⟨r, W, φ, ψ, hr, he, hxW, hW, hpair, hφ, hnormal, himg, hcount, -⟩ :=
    Germs.power_normal_form c d hf hn hx (Germs.chart_valid M x) (Germs.chart_valid N (f x))
  let y := GermSpec.chart d (f x)
  have hrad : 0 < r ^ degree f x := pow_pos hr _
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ Metric.ball y (r ^ degree f x), w ≠ y := by
    by_contra! heq
    have hsing : Metric.ball y (r ^ degree f x) = {y} :=
      Subset.antisymm heq (singleton_subset_iff.mpr (Metric.mem_ball_self hrad))
    exact not_isOpen_singleton y (hsing ▸ Metric.isOpen_ball)
  obtain ⟨hfin, hcard⟩ := hcount w hw hwn
  have hle : degree f x ≤ 1 := by
    rw [← hcard, Set.ncard_le_one hfin]
    intro u hu v hv
    have hu' := hW hu.1
    have hv' := hW hv.1
    apply (GermSpec.chart c).symm.injOn hu'.1 hv'.1
    apply hi hu'.2.1 hv'.2.1
    apply (GermSpec.chart d).injOn hu'.2.2 hv'.2.2
    exact hu.2.trans hv.2.symm
  omega

private theorem ae_congr_sphere_pull {a b : ℂ → S} {O : Set ℂ}
    (ho : IsOpen O) (he : EqOn a b O) (v : S → ℂ) :
    coefficientPull (M := .plane) (N := .sphere) a v
      =ᵐ[planeArea.restrict O] coefficientPull (M := .plane) (N := .sphere) b v :=
  (ae_restrict_iff' ho.measurableSet).mpr (ae_of_all _ (coefficient_congr_open ho he v))

/-- Express the pullback through a local inverse of the target parameter. -/
private theorem angularModel_sphere_pull {a b : ℂ → S} {F : S → S} {v : S → ℂ}
    {A : Set ℂ} {R : ℝ}
    {p q : ℂ} {k : ℤ}
    (ha : Holomorphic (M := .plane) (N := .sphere) A a) (hai : InjOn a A)
    (hp : p ∈ A) (hF : Holomorphic (M := .sphere) (N := .sphere) univ F)
    (hFn : ComponentwiseNonconstant univ F)
    (hb : PlaneSphereUnivalentOn (disk q R) b) (hR : 0 < R) (hcenter : F (a p) = b q)
    (hm : AngularModel (coefficientPull (M := .plane) (N := .sphere) b v) q R k) :
    ∃ s : ℝ, 0 < s ∧ disk p s ⊆ A ∧
      AngularModel (coefficientPull (M := .plane) (N := .sphere) (F ∘ a) v) p s
        ((degree (M := .sphere) (N := .sphere) F (a p) : ℤ) * k -
          2 * ((degree (M := .sphere) (N := .sphere) F (a p) : ℤ) - 1)) := by
  let B := disk q R
  have hq : q ∈ B := Metric.mem_ball_self hR
  have hab := (Germs.holomorphic_iff (M := .plane) (N := .sphere) A a).mp ha
  have han := nonconstant_of_injOn hab.1 (fun z : ℂ => not_isOpen_singleton z) hai
  have hbn := nonconstant_of_injOn Metric.isOpen_ball (fun z : ℂ => not_isOpen_singleton z) hb.2
  have hadeg := injective_degree_one ha han hai hp
  have hbdeg := injective_degree_one (M := .plane) (N := .sphere) hb.1 hbn hb.2 hq
  obtain ⟨W, V, inv, hqW, hbqV, hWB, hbW, hiV, hbWV, hiVW, hl, hr⟩ :=
    Germs.local_inverse (M := .plane) (N := .sphere) hb.1 hq hbdeg
  have hVo := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) V inv).mp hiV).1
  have hiI := hr.injOn
  have hiN := nonconstant_of_injOn hVo sphere_no_open_singleton hiI
  have hideg := injective_degree_one hiV hiN hiI hbqV
  let L := F ∘ a
  have hL := Germs.holomorphic_comp ha hF (mapsTo_univ a A)
  have hLc := (Germs.holomorphic_iff (M := .plane) (N := .sphere) A L).mp hL
  let O := A ∩ L ⁻¹' V
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (hab.1.mem_nhds hz.1)
      ((hLc.2 z hz.1).1 (hVo.mem_nhds hz.2))
  have hpO : p ∈ O := ⟨hp, by change F (a p) ∈ V; rwa [hcenter]⟩
  have hLO := holomorphic_restrict hL hO inter_subset_left
  have hLmaps : MapsTo L O V := fun _ hz => hz.2
  have hop : ∀ D, IsOpen D → D ⊆ O → IsOpen (L '' D) := by
    intro D hD hDO
    rw [image_comp]
    exact Germs.open_image hF hFn (Germs.open_image ha han hD (hDO.trans inter_subset_left))
      (subset_univ _)
  have hLn := nonconstant_of_open_image hO hop sphere_no_open_singleton
  let g := inv ∘ L
  have hg := Germs.holomorphic_comp hLO hiV hLmaps
  have hgn : ComponentwiseNonconstant O g := by
    apply nonconstant_of_open_image hO _ (fun z : ℂ => not_isOpen_singleton z)
    intro D hD hDO
    rw [image_comp]
    exact Germs.open_image hiV hiN (hop D hD hDO) ((hLmaps.mono_left hDO).image_subset)
  have hgp : g p = q := by
    change inv (F (a p)) = q
    rw [hcenter, hl hqW]
  have hgdeg : degree (M := .plane) (N := .plane) g p =
      degree (M := .sphere) (N := .sphere) F (a p) := by
    rw [Germs.degree_comp hLO hiV hLmaps hLn hiN hpO]
    change degree (M := .plane) (N := .sphere) L p *
      degree (M := .sphere) (N := .plane) inv (F (a p)) = _
    rw [hcenter, hideg, mul_one,
      Germs.degree_comp ha hF (mapsTo_univ a A) han hFn hp, hadeg, one_mul]
  have hm' : AngularModel (coefficientPull (M := .plane) (N := .sphere) b v) (g p) R k :=
    hgp.symm ▸ hm
  obtain ⟨s, hs, hsO, hsM⟩ := angularModel_plane_pull hg hgn hpO hR hm'
  rw [hgdeg] at hsM
  refine ⟨s, hs, hsO.trans inter_subset_left, angularModel_congr hsM
    (restrictAE sdiff_subset ?_)⟩
  have hgs := holomorphic_restrict hg Metric.isOpen_ball hsO
  have hmaps : MapsTo g (disk p s) B := fun z hz => hWB (hiVW (hLmaps (hsO hz)))
  have hgns : ComponentwiseNonconstant (disk p s) g := by
    apply nonconstant_of_open_image Metric.isOpen_ball _ (fun z : ℂ => not_isOpen_singleton z)
    exact fun D hD hDs => Germs.open_image hg hgn hD (hDs.trans hsO)
  have he : EqOn L (b ∘ g) (disk p s) := by
    intro z hz
    exact (hr (hLmaps (hsO hz))).symm
  have hchain := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
    v hgs hgns hb.1 hmaps
  rw [coefficientPull_coordinates.1] at hchain
  exact (ae_congr_sphere_pull Metric.isOpen_ball he v).trans hchain


open private holomorphic_id coordinate_degree_id homeChart homeChart_equiv
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal inverse_chart_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private finiteCoordinate_infinityParametrization from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem angularModel_change {a b : ℂ → S} {v : S → ℂ}
    {A : Set ℂ} {p q : ℂ} {R : ℝ} {k : ℤ}
    (ha : Holomorphic (M := .plane) (N := .sphere) A a) (hai : InjOn a A) (hp : p ∈ A)
    (hb : PlaneSphereUnivalentOn (disk q R) b) (hR : 0 < R) (he : a p = b q)
    (hm : AngularModel (coefficientPull (M := .plane) (N := .sphere) b v) q R k) :
    ∃ s : ℝ, 0 < s ∧ disk p s ⊆ A ∧
      AngularModel (coefficientPull (M := .plane) (N := .sphere) a v) p s k := by
  have hn : ComponentwiseNonconstant (univ : Set S) (id : S → S) :=
    nonconstant_of_injOn isOpen_univ sphere_no_open_singleton injective_id.injOn
  have hd : degree (M := .sphere) (N := .sphere) id (a p) = 1 := by
    exact coordinate_degree_id (Germs.chart_valid .sphere (a p)) (Germs.chart_valid .sphere (a p))
  obtain ⟨s, hs, hsub, h⟩ := angularModel_sphere_pull ha hai hp holomorphic_id hn hb hR he hm
  exact ⟨s, hs, hsub, by simpa only [id_comp, hd, Nat.cast_one, one_mul, sub_self, mul_zero, sub_zero] using h⟩

private theorem standard_pull (c : D12Complex.SphereCoordinate) (v : S → ℂ) :
    coefficientPull (M := .plane) (N := .sphere) (homeChart (M := .sphere) c).symm v =
      sphereCoefficientIn c v := by
  classical
  change CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
    (homeChart (M := .sphere) c).symm v = _
  rw [coefficientPull_coordinates.2.1]
  funext z
  cases c with
  | finite =>
    have hF : DiskSpec.finiteChart ∘ D12Complex.sphereFinite = id :=
      funext D12Complex.finiteCoordinate_sphereFinite
    change CoefficientSpec.planeSphereBeltramiPull D12Complex.sphereFinite v z = _
    simp [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
      CoefficientSpec.beltramiPullValue, hF, D12Complex.sphereFinite, DiskSpec.sphereInfty,
      D12Complex.sphereInfty, CoefficientSpec.sphereCoefficientIn]
  | reciprocal =>
    have hF : DiskSpec.finiteChart ∘ D12Complex.infinityParametrization =
        fun w : ℂ => w⁻¹ := funext finiteCoordinate_infinityParametrization
    change CoefficientSpec.planeSphereBeltramiPull D12Complex.infinityParametrization v z = _
    by_cases hz : z = 0
    · subst z
      simp [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
        CoefficientSpec.sphereCoefficientIn, CoefficientSpec.beltramiPullValue,
        D12Complex.infinityParametrization, DiskSpec.sphereInfty]
    · have hD : deriv (fun w : ℂ => w⁻¹) z = -(z ^ 2)⁻¹ := by
        simp [(hasDerivAt_inv hz).deriv]
      simp [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
        CoefficientSpec.sphereCoefficientIn, CoefficientSpec.beltramiPullValue,
        hF, hD, D12Complex.infinityParametrization, hz, D12Complex.sphereFinite,
        DiskSpec.sphereInfty, D12Complex.sphereInfty, mul_comm]

private theorem model_of_fold {v : S → ℂ} {b : ℂ → S} {r : ℝ} {e : ℕ} {ν : ℂ → ℂ}
    (he : 0 < e)
    (hν : ContinuousOn ν (disk 0 r)) (hn : ∀ z ∈ disk 0 r, ν z ≠ 0)
    (hf : ClFoldSpec.FoldConclusion e r ν (coefficientPull (M := .plane) (N := .sphere) b v)) :
    ∃ k : ℤ, (k = 0 ∨ k = 1) ∧
      AngularModel (coefficientPull (M := .plane) (N := .sphere) b v) 0 (r ^ e) k := by
  rcases (show e = 1 ∨ e = 2 from by have := hf.2.1; omega) with rfl | rfl
  · refine ⟨0, Or.inl rfl, ν, ?_, ?_, ?_⟩
    · simpa using hν
    · simpa using hn
    · simpa using restrictAE (V := disk 0 r \ {0}) sdiff_subset (hf.2.2.1 rfl)
  · obtain ⟨τ, hτ, hτn, -, hτeq⟩ := hf.2.2.2 rfl
    exact ⟨1, Or.inr rfl, τ, hτ, hτn, by simpa using hτeq⟩

private theorem exists_angular_chart {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {v : SphereCoefficient univ} {U : Set S} (hv : JuliaField hd f v)
    (hU : IsOpen U) (hnU : U.Nonempty)
    (hrep : ClOntoSpec.HasContinuousNonvanishingRepresentative v U) (y : S) :
    ∃ (b : ℂ → S) (r : ℝ) (k : ℤ), 0 < r ∧ b 0 = y ∧
      PlaneSphereUnivalentOn (disk 0 r) b ∧ (k = 0 ∨ k = 1) ∧
      AngularModel (coefficientPull (M := .plane) (N := .sphere) b v) 0 r k := by
  have hy : y ∈ ⋃ n : ℕ, ratIterate f n '' U := (cl_onto hd f v U hv hU hnU hrep).2.2 U hU hnU ▸ mem_univ y
  obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hy
  let c := GermSpec.chosenChart .sphere x
  let C := homeChart (M := .sphere) c
  let D := C.restrOpen U hU
  have hxC : x ∈ C.source := by
    change x ∈ (homeChart c).toPartialEquiv.source
    rw [homeChart_equiv]
    exact Germs.chart_valid .sphere x
  have hxD : x ∈ D.source := ⟨hxC, hx⟩
  have hdC : ∀ p ∈ D.source, GermSpec.ConformalChartAt (M := .sphere) D p := by
    intro p hp
    have hh := standard_conformal c hp.1
    exact ⟨hp, hh.2⟩
  obtain ⟨η, hη, hηn, hηeq⟩ := hrep c
  have htarget : D.target = (D12Complex.sphereCoordinate c).target ∩
      (D12Complex.sphereCoordinate c).symm ⁻¹' U := by
    change (C.toPartialEquiv.restr U).target = _
    rw [PartialEquiv.restr_target, show C.toPartialEquiv = GermSpec.chart c from homeChart_equiv c]
    rfl
  rw [← htarget] at hη hηn hηeq
  have hηeq' : coefficientPull (M := .plane) (N := .sphere) D.symm v
      =ᵐ[planeArea.restrict D.target] η := by
    change coefficientPull (M := .plane) (N := .sphere) C.symm v =ᵐ[_] η
    rw [standard_pull c]
    exact hηeq
  obtain ⟨r, a, b, ν, hr, ha0, hb0, ha, hb, hnormal, hν, hνn, hae, hf⟩ :=
    juliaField_fold_at hd f v hv n x D η hxD hdC hη hηn hηeq'
  let e := degree (M := .sphere) (N := .sphere) (ratIterate f n) x
  obtain ⟨F, hF⟩ := rat_iterate f n
  have hhol : Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f n) := by
    change DiskSpec.SphereHolomorphicOn univ (RatdefsSpec.ratIterate f n)
    rw [← hF]
    exact rat_holomorphic F
  have hn : ComponentwiseNonconstant univ (ratIterate f n) := by
    change ComponentwiseNonconstant univ (RatdefsSpec.ratIterate f n)
    rw [← hF]
    intro z _ h
    exact rat_nonconstant F ⟨F.val z, funext fun w => h (by simp [connectedComponentIn_univ])⟩
  have he := (coordinate_order hhol hn (mem_univ x) (Germs.chart_valid .sphere x)
    (Germs.chart_valid .sphere (ratIterate f n x))).2
  obtain ⟨k, hk, hm⟩ := model_of_fold he hν hνn hf
  exact ⟨b, r ^ e, k, pow_pos hr _, hb0, hb, hk, hm⟩


private theorem glue_plane_representatives {μ : ℂ → ℂ} {W : Set ℂ}
    (hlocal : ∀ x ∈ W, ∃ (D : Set ℂ) (g : ℂ → ℂ),
      IsOpen D ∧ x ∈ D ∧ D ⊆ W ∧ ContinuousOn g D ∧ (∀ z ∈ D, g z ≠ 0) ∧
        μ =ᵐ[planeArea.restrict D] g) :
    ∃ g : ℂ → ℂ, ContinuousOn g W ∧ (∀ z ∈ W, g z ≠ 0) ∧
      μ =ᵐ[planeArea.restrict W] g := by
  classical
  let : Measure.IsOpenPosMeasure planeArea := inferInstanceAs
    (Measure.IsOpenPosMeasure (volume : Measure ℂ))
  have h' (x : W) := hlocal x x.property
  choose D g hDo hxD hDW hg hgn hae using h'
  let G (x : ℂ) := if hx : x ∈ W then g ⟨x, hx⟩ x else 0
  have hG (i : W) : EqOn G (g i) (D i) := by
    intro x hx
    have hxW := hDW i hx
    simp only [G, dite_eq_left hxW]
    let j : W := ⟨x, hxW⟩
    apply Measure.eqOn_open_of_ae_eq
      ((restrictAE (inter_subset_left : D j ∩ D i ⊆ D j) (hae j)).symm.trans
        (restrictAE inter_subset_right (hae i)))
      ((hDo j).inter (hDo i)) ((hg j).mono inter_subset_left) ((hg i).mono inter_subset_right)
    exact ⟨hxD j, hx⟩
  have hcover : W ⊆ ⋃ i, D i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩
  obtain ⟨J, hJ, hcov⟩ := (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover D hDo hcover
  let : Countable J := hJ.to_subtype
  have hcov' : W = ⋃ i : J, D i := by
    apply Subset.antisymm _ (iUnion_subset fun i : J => hDW i.val)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨hij, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hij⟩, hxi⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hx
    let i : W := ⟨x, hx⟩
    exact (((hg i).congr (hG i)).continuousAt ((hDo i).mem_nhds (hxD i))).continuousWithinAt
  · intro x hx
    exact (hG ⟨x, hx⟩ (hxD ⟨x, hx⟩)).trans_ne (hgn ⟨x, hx⟩ x (hxD ⟨x, hx⟩))
  · change ∀ᵐ z ∂planeArea.restrict W, μ z = G z
    rw [hcov', ae_restrict_iUnion_iff]
    intro i
    exact (hae i).trans ((ae_restrict_mem (hDo i).measurableSet).mono
      (fun z hz => (hG i hz).symm))

private theorem model_zero_of_representative {μ g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : ContinuousOn g (disk c r)) (hn : ∀ z ∈ disk c r, g z ≠ 0)
    (he : μ =ᵐ[planeArea.restrict (disk c r)] g) : AngularModel μ c r 0 :=
  ⟨g, h, hn, by simpa using restrictAE (V := disk c r \ {c}) sdiff_subset he⟩

private theorem representative_of_model_zero {μ : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : AngularModel μ c r 0) :
    ∃ g, ContinuousOn g (disk c r) ∧ (∀ z ∈ disk c r, g z ≠ 0) ∧
      μ =ᵐ[planeArea.restrict (disk c r)] g := by
  obtain ⟨g, hg, hn, he⟩ := h
  have hnull : (volume : Measure ℂ) {c} = 0 := measure_singleton c
  have hrestrict : planeArea.restrict (disk c r \ {c}) = planeArea.restrict (disk c r) :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self hnull)
  exact ⟨g, hg, hn, by simpa [hrestrict] using he⟩

private theorem model_regular_near_other_point {μ : ℂ → ℂ} {c z : ℂ} {r : ℝ} {k : ℤ}
    (hm : AngularModel μ c r k) (hz : z ∈ disk c r \ {c}) :
    ∃ s : ℝ, 0 < s ∧ AngularModel μ z s 0 := by
  obtain ⟨g, hg, hn, he⟩ := angularModel_representative hm
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp
    ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  exact ⟨s, hs, model_zero_of_representative (hg.mono hsub) (fun w hw => hn w (hsub hw))
    (restrictAE hsub he)⟩

set_option maxHeartbeats 800000 in
theorem cl_winding : cl_winding_type := by
  classical
  intro d hd f v U hv hU hnU hrep
  have hs (x : S) := exists_angular_chart hv hU hnU hrep x
  choose b r k hr hb0 hb hk hm using hs
  have hchange {A : Set ℂ} {p : ℂ} {a : ℂ → S}
      (ha : Holomorphic (M := .plane) (N := .sphere) A a) (hi : InjOn a A) (hp : p ∈ A) :
      ∃ s : ℝ, 0 < s ∧ disk p s ⊆ A ∧
        AngularModel (coefficientPull (M := .plane) (N := .sphere) a v) p s (k (a p)) :=
    angularModel_change ha hi hp (hb (a p)) (hr (a p)) (hb0 (a p)).symm (hm (a p))
  have hstd (c : D12Complex.SphereCoordinate) (z : ℂ)
      (hz : z ∈ (homeChart (M := .sphere) c).target) :
      ∃ s : ℝ, 0 < s ∧ disk z s ⊆ (homeChart (M := .sphere) c).target ∧
        AngularModel (sphereCoefficientIn c v) z s (k ((homeChart (M := .sphere) c).symm z)) := by
    let e := homeChart (M := .sphere) c
    obtain ⟨s, hs, hsub, hm⟩ := hchange (a := e.symm)
      (inverse_chart_holomorphic e (fun _ hx => standard_conformal (M := .sphere) c hx)) e.symm.injOn hz
    rw [standard_pull c] at hm
    exact ⟨s, hs, hsub, hm⟩
  have hiso (c : D12Complex.SphereCoordinate) (z : ℂ)
      (hz : z ∈ (homeChart (M := .sphere) c).target) :
      ∃ s : ℝ, 0 < s ∧ disk z s ⊆ (homeChart (M := .sphere) c).target ∧
        (∀ w ∈ disk z s \ {z}, k ((homeChart (M := .sphere) c).symm w) = 0) ∧
        AngularModel (sphereCoefficientIn c v) z s (k ((homeChart (M := .sphere) c).symm z)) := by
    obtain ⟨s, hs, hsub, hM⟩ := hstd c z hz
    refine ⟨s, hs, hsub, fun w hw => ?_, hM⟩
    obtain ⟨t, ht, h0⟩ := model_regular_near_other_point hM hw
    obtain ⟨u, hu, -, hMw⟩ := hstd c w (hsub hw.1)
    exact angularModel_unique hu ht hMw h0
  have hfinite : {x | k x = 1}.Finite := by
    have hneigh (x : S) : ∃ D : Set S, IsOpen D ∧ x ∈ D ∧ ∀ y ∈ D, k y = 1 → y = x := by
      let c := GermSpec.chosenChart .sphere x
      let e := homeChart (M := .sphere) c
      have hx : x ∈ e.source := by
        rw [show e.toPartialEquiv = _ from homeChart_equiv c]
        exact Germs.chart_valid .sphere x
      obtain ⟨s, hs, hsub, h0, -⟩ := hiso c (e x) (e.map_source hx)
      refine ⟨e.symm '' disk (e x) s,
        e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub,
        ⟨e x, Metric.mem_ball_self hs, e.left_inv hx⟩, ?_⟩
      rintro y ⟨w, hw, rfl⟩ hy
      by_cases he : w = e x
      · rw [he, e.left_inv hx]
      · exact (zero_ne_one ((h0 w ⟨hw, he⟩).symm.trans hy)).elim
    choose D hDo hxD hD using hneigh
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover D hDo
      (show (univ : Set S) ⊆ ⋃ x : S, D x from fun x _ => mem_iUnion.mpr ⟨x, hxD x⟩)
    refine J.finite_toSet.subset ?_
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hJ (mem_univ x))
    obtain ⟨hyJ, hxy⟩ := mem_iUnion.mp hy
    rwa [hD y x hxy hx]
  have hregular : ClOntoSpec.HasContinuousNonvanishingRepresentative v {x | k x ≠ 1} := by
    intro c
    let e := homeChart (M := .sphere) c
    have he : e.toPartialEquiv = D12Complex.sphereCoordinate c := homeChart_equiv (M := .sphere) c
    dsimp only [ClOntoSpec.HasContinuousNonvanishingRepresentative]
    rw [← he]
    change ∃ g, ContinuousOn g (e.target ∩ e.symm ⁻¹' {x | k x ≠ 1}) ∧
      (∀ z ∈ (e.target ∩ e.symm ⁻¹' {x | k x ≠ 1}), g z ≠ 0) ∧
      sphereCoefficientIn c v =ᵐ[planeArea.restrict (e.target ∩ e.symm ⁻¹' {x | k x ≠ 1})] g
    apply glue_plane_representatives
    intro z hz
    obtain ⟨s, hs, hsub, h0, hM⟩ := hiso c z hz.1
    have hn : k (e.symm z) = 0 := (hk _).resolve_right hz.2
    rw [show (homeChart (M := .sphere) c).symm z = e.symm z from rfl, hn] at hM
    obtain ⟨g, hg, hgn, he⟩ := representative_of_model_zero hM
    refine ⟨disk z s, g, Metric.isOpen_ball, Metric.mem_ball_self hs, ?_, hg, hgn, he⟩
    intro w hw
    refine ⟨hsub hw, ?_⟩
    change k (e.symm w) ≠ 1
    by_cases heq : w = z
    · exact heq.symm ▸ hz.2
    · rw [h0 w ⟨hw, heq⟩]
      decide
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hfn : ComponentwiseNonconstant univ f.val := by
    intro z _ h
    exact rat_nonconstant f ⟨f.val z, funext fun w => h (by simp [connectedComponentIn_univ])⟩
  have hindex (x : S) :
      k x = (degree (M := .sphere) (N := .sphere) f.val x : ℤ) * k (f.val x) -
        2 * ((degree (M := .sphere) (N := .sphere) f.val x : ℤ) - 1) := by
    let a := b x
    have hax : a 0 = x := hb0 x
    have hap : (0 : ℂ) ∈ disk 0 (r x) := Metric.mem_ball_self (hr x)
    have ha : Holomorphic (M := .plane) (N := .sphere) (disk 0 (r x)) a := (hb x).1
    have han := disk_inj_nonconstant (hb x).2
    obtain ⟨s, hs, hsub, hsM⟩ := angularModel_sphere_pull (v := v) ha (hb x).2 hap hf hfn
      (hb (f.val x)) (hr (f.val x)) (by rw [hax, hb0 (f.val x)]) (hm (f.val x))
    have hinv : coefficientPull (M := .sphere) (N := .sphere) f.val v
        =ᵐ[(ChangeSpec.area .sphere).restrict univ] v := by
      change CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) f.val v =ᵐ[_] v
      rw [coefficientPull_coordinates.2.2]
      exact hv.2.1
    have hae := (coefficientPull_comp v ha han hf (mapsTo_univ _ _)).trans
      (coefficientPull_ae ha han isOpen_univ (mapsTo_univ _ _) hinv)
    rw [hax] at hsM
    exact angularModel_unique (hr x) hs (hm x)
      (angularModel_congr hsM (restrictAE (sdiff_subset.trans hsub) hae.symm))
  refine ⟨k, hk, ?_, hfinite, hregular, hindex, ?_⟩
  · intro x a R hR hx ha
    obtain ⟨s, hs, hsub, hM⟩ := hchange ha.1 ha.2 (Metric.mem_ball_self hR)
    exact ⟨min s R, lt_min hs hR, min_le_right _ _,
      hx ▸ angularModel_mono hM (min_le_left _ _)⟩
  · intro x r'
    let e := degree (M := .sphere) (N := .sphere) f.val x
    have hi := hindex x
    have hq : (2 - (k x : ℚ)) = (e : ℚ) * (2 - (k (f.val x) : ℚ)) := by
      have hqi : (k x : ℚ) = (e : ℚ) * (k (f.val x) : ℚ) - 2 * ((e : ℚ) - 1) := by
        exact_mod_cast hi
      linarith
    have hn₁ : (2 - (k x : ℚ)) ≠ 0 := by
      rcases hk x with h | h <;> norm_num [h]
    have hn₂ : (2 - (k (f.val x) : ℚ)) ≠ 0 := by
      rcases hk (f.val x) with h | h <;> norm_num [h]
    change (2 : ℚ) / (2 - (k (f.val x) : ℚ)) = (e : ℚ) * (2 / (2 - (k x : ℚ)))
    field_simp
    linarith

end YeChenII
