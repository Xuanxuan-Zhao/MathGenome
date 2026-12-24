import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FlowExist
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Flowbox
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Metric
open scoped Topology NNReal ContDiff

namespace YeChenII

open FlowboxSpec RtFlowDataSpec RtFlowBoundsSpec RtCylDataSpec LimitSpec
local notation "FlowDomain" => RtFlowDataSpec.FlowDomain
local notation "flowTimeForm" => RtFlowDataSpec.flowTimeForm
local notation "flowField" => RtFlowDataSpec.flowField
local notation "flowPoint" => RtFlowDataSpec.flowPoint
local notation "flowInitialChart" => RtFlowDataSpec.flowInitialChart

open private timeFactor_bounds timeForm_analytic displacement_analytic disk_cap_sphere
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form

private theorem scaled_form_limit {ι : Type*} {l : Filter ι} {D : ι → FlowDomain}
    {η : ι → ℝ} {center scale σ : ι → ℂ} {v : ℂ}
    (hb : FlowBounds l D η) (hf : FormSpec.FlowFormAsymptotics l D η)
    (ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (D i).Δ (flowCollar (D i)))
    (hg : ∀ᶠ i in l, ball (0 : ℂ) (1 / 12) ⊆ (D i).omegaLift)
    (hm : FlowMicroscopic l D η center scale σ v) :
    PulledForm l D η σ v := by
  obtain ⟨hv, _, hσ, _, hd⟩ := hm
  obtain ⟨B, _, hB⟩ := hb.2.2
  obtain ⟨_, _, hF⟩ := timeFactor_bounds hb
  obtain ⟨K, hK, hrel⟩ := hf.2
  have hcentral (S : Set ℂ) (hS : IsCompact S) :
      ∀ᶠ i in l, ∀ u ∈ S, σ i * u ∈ (D i).omegaLift := by
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
    have ht := Metric.tendsto_nhds.mp hσ (1 / (12 * (max R 1))) (by positivity)
    filter_upwards [hg, ht] with i hi ht
    intro u hu
    apply hi
    rw [mem_ball, dist_zero_right, norm_mul]
    rw [dist_zero_right] at ht
    have huR : ‖u‖ ≤ max R 1 :=
      (by simpa [mem_closedBall, dist_zero_right] using hR hu : ‖u‖ ≤ R).trans (le_max_left _ _)
    calc
      _ ≤ ‖σ i‖ * max R 1 := mul_le_mul_of_nonneg_left huR (norm_nonneg _)
      _ < 1 / 12 := by
        calc
          _ < (1 / (12 * max R 1)) * max R 1 :=
            mul_lt_mul_of_pos_right ht (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
          _ = _ := by field_simp
  have hnonzero (S : Set ℂ) (hS : IsCompact S) :
      ∀ᶠ i in l, ∀ u ∈ S, (D i).Δ (σ i * u) ≠ 0 := by
    filter_upwards [hd.2 S hS (subset_univ _) (1 / 2) (by norm_num)] with i hi
    intro u hu hz
    have hh := hi u hu
    simp [hz, dist_eq_norm, hv] at hh
    norm_num at hh
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · filter_upwards [ha, hF, hB] with i hai hfi hbi
    intro u hu
    have huc := hbi.2.1 hu.1
    exact analyticAt_const.mul
      ((timeForm_analytic (hai _ huc) (hfi _ huc).1 hu.2).comp
        (analyticAt_const.mul analyticAt_id))
  · intro S hS _
    filter_upwards [hcentral S hS, hnonzero S hS] with i hi hj
    exact fun u hu => ⟨hi u hu, hj u hu⟩
  · intro S hS _ ε hε
    have hk := Metric.tendsto_nhds.mp hb.2.1 (ε / (8 * K)) (by positivity)
    filter_upwards [hcentral S hS, hnonzero S hS, hB, hrel, hk,
      hd.2 S hS (subset_univ _) (min (1 / 2) (ε / 8)) (by positivity)] with
      i hci hni hbi hri hki hdi
    intro u hu
    let b := (D i).Δ (σ i * u) / (σ i * (η i : ℂ))
    have hbv : ‖b - v‖ < min (1 / 2) (ε / 8) := by
      simpa [b, dist_eq_norm] using hdi u hu
    have hb' : (1 / 2 : ℝ) < ‖b‖ := by
      have ht := norm_add_le (v - b) b
      rw [sub_add_cancel, hv, norm_sub_rev] at ht
      linarith [hbv.trans_le (min_le_left _ _)]
    have hbn : b ≠ 0 := norm_pos_iff.mp (by linarith)
    have hvn : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
    have hn := hni u hu
    obtain ⟨e, he, heq⟩ := (hri _ (hbi.2.1 (hci u hu))).2 hn
    have hes : ‖e‖ < ε / 8 := by
      rw [Real.dist_eq, sub_zero] at hki
      have h := mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hki) hK
      have hh : K * (ε / (8 * K)) = ε / 8 := by field_simp
      exact he.trans_lt (hh ▸ h)
    have hval : σ i * flowTimeForm (η i) (D i).Δ (σ i * u) = (1 + e) / b := by
      rw [heq]
      simp only [b, div_div_eq_mul_div]
      ring
    rw [dist_eq_norm, hval,
      show (1 + e) / b - v⁻¹ = (e * v + (v - b)) / (b * v) by field_simp; ring,
      norm_div, norm_mul, hv, mul_one, div_lt_iff₀ (by linarith)]
    have ht := norm_add_le (e * v) (v - b)
    rw [norm_mul, hv, mul_one, norm_sub_rev] at ht
    have hh := mul_lt_mul_of_pos_left hb' hε
    linarith [hbv.trans_le (min_le_right _ _)]

private theorem primitive_secant {p a : ℂ → ℂ} {M ε : ℝ} {v : ℂ}
    (hp : ∀ u ∈ ball (0 : ℂ) (4 * M), HasDerivAt p (a u) u)
    (ha : ∀ u ∈ ball (0 : ℂ) (3 * M), ‖a u - v⁻¹‖ ≤ ε)
    (hM : 0 < M) :
    ∀ x ∈ ball (0 : ℂ) (3 * M), ∀ y ∈ ball (0 : ℂ) (3 * M),
      ‖p x - p y - v⁻¹ * (x - y)‖ ≤ ε * ‖x - y‖ := by
  have hs : ball (0 : ℂ) (3 * M) ⊆ ball 0 (4 * M) := ball_subset_ball (by linarith)
  intro x hx y hy
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) (3 * M)) :
      HasDerivAt (fun w => p w - v⁻¹ * w) (a z - v⁻¹) z := by
    change HasDerivAt (p - fun w => v⁻¹ * w) (a z - v⁻¹) z
    simpa only [id_eq, mul_one] using (hp z (hs hz)).sub ((hasDerivAt_id z).const_mul v⁻¹)
  have h := (convex_ball (0 : ℂ) (3 * M)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) ha hy hx
  convert h using 2
  ring

private theorem primitive_inverse {p a : ℂ → ℂ} {M : ℝ} {v : ℂ}
    (hM : 0 < M) (hv : ‖v‖ = 1) (hp0 : p 0 = 0)
    (hp : ∀ u ∈ ball (0 : ℂ) (4 * M), HasDerivAt p (a u) u)
    (ha : ∀ u ∈ ball (0 : ℂ) (3 * M), ‖a u - v⁻¹‖ ≤ 1 / 8) :
    InjOn p (ball 0 (3 * M)) ∧
      ∃ q : ℂ → ℂ, MapsTo q (ball 0 (2 * M)) (ball 0 (3 * M)) ∧
        ∀ w ∈ ball 0 (2 * M), p (q w) = w ∧ HasDerivAt q (a (q w))⁻¹ w := by
  have hvn : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  let L := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 v⁻¹ (inv_ne_zero hvn))
  have hL (z : ℂ) : L z = v⁻¹ * z := by simp [L, mul_comm]
  have hLs (z : ℂ) : L.symm z = z * v := by simp [L]
  let N := ‖(L.symm : ℂ →L[ℂ] ℂ)‖₊
  have hN : N ≤ 1 := by
    change ‖(L.symm : ℂ →L[ℂ] ℂ)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖L.symm z‖ ≤ 1 * ‖z‖
    rw [hLs, norm_mul, hv, mul_one, one_mul]
  have hNp : 0 < N := by
    apply pos_iff_ne_zero.mpr
    intro hn
    have hz : (L.symm : ℂ →L[ℂ] ℂ) = 0 := nnnorm_eq_zero.mp hn
    have hh := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) hz
    change L.symm 1 = 0 at hh
    exact hvn (by simpa [hLs] using hh)
  have hNi : (1 : ℝ≥0) ≤ N⁻¹ := (one_le_inv₀ hNp).2 hN
  let c : ℝ≥0 := 1 / 8
  have hc : Subsingleton ℂ ∨ c < N⁻¹ := Or.inr (lt_of_lt_of_le (by norm_num [c]) hNi)
  have hApprox : ApproximatesLinearOn p (L : ℂ →L[ℂ] ℂ) (ball 0 (3 * M)) c := by
    intro x hx y hy
    change ‖p x - p y - L (x - y)‖ ≤ (c : ℝ) * ‖x - y‖
    rw [hL]
    simpa [c] using primitive_secant hp ha hM x hx y hy
  let E := hApprox.toOpenPartialHomeomorph p (ball 0 (3 * M)) hc isOpen_ball
  -- A radius of 5M/2 in the source gives an image radius at least 35M/16.
  have htarget : ball (0 : ℂ) (2 * M) ⊆ E.target := by
    have hs : closedBall (0 : ℂ) (5 * M / 2) ⊆ ball 0 (3 * M) :=
      closedBall_subset_ball (by linarith)
    refine Subset.trans ?_ (hApprox.closedBall_subset_target hc isOpen_ball (by positivity) hs)
    rw [hp0]
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    have hNr : (1 : ℝ) ≤ (↑N : ℝ)⁻¹ := by exact_mod_cast hNi
    change 2 * M ≤ ((↑N : ℝ)⁻¹ - ↑c) * (5 * M / 2)
    have hcr : (c : ℝ) = 1 / 8 := by norm_num [c]
    rw [hcr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNr) hM.le]
  refine ⟨hApprox.injOn hc, E.symm, fun w hw => E.map_target (htarget hw), ?_⟩
  intro w hw
  have hx : E.symm w ∈ ball (0 : ℂ) (3 * M) := E.map_target (htarget hw)
  have h4 : E.symm w ∈ ball (0 : ℂ) (4 * M) := ball_subset_ball (by linarith) hx
  refine ⟨E.right_inv (htarget hw), E.hasDerivAt_symm (htarget hw) ?_ (hp _ h4)⟩
  intro hz
  have h := ha _ hx
  rw [hz, zero_sub, norm_neg, norm_inv, hv, inv_one] at h
  norm_num at h

private theorem closedSquare_subset_ball {M : ℝ} (hM : 0 < M) :
    flowClosedSquare M ⊆ ball 0 (2 * M) := by
  intro w hw
  obtain ⟨hr, hi⟩ := hw
  rw [mem_ball, dist_zero_right]
  have hr' : w.re ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs w.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hr _
  have hi' : w.im ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs w.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  have hs := Complex.sq_norm w
  rw [Complex.normSq_apply] at hs
  by_contra! h
  have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * M) h 2
  nlinarith

private theorem initial_trajectories {D : FlowDomain} {η M : ℝ} {Φ : ℂ → ℂ}
    (hM : 0 < M)
    (hmap : MapsTo Φ (ball 0 (2 * M)) (ball 0 (1 / 12)))
    (homega : ball (0 : ℂ) (1 / 12) ⊆ D.omegaLift)
    (hcaps : ∀ z ∈ ball (0 : ℂ) (1 / 12), D.project z ∉ D.caps)
    (hinj : InjOn (D.project ∘ Φ) (ball 0 (2 * M)))
    (hΦ : ∀ w ∈ ball (0 : ℂ) (2 * M), HasDerivAt Φ (flowField η D.Δ (Φ w)) w)
    (hproject : ∀ z ∈ ball (0 : ℂ) (1 / 12), ∃ d,
      HasDerivAt D.project d z ∧ d * flowField η D.Δ z =
        flowCoordinateField D η (D.project z)) :
    InitialTrajectories D η M Φ := by
  intro y hy
  have hpoint (t : ℝ) (ht : |t| ≤ M) (s : ℝ) (hs : s ∈ flowTransversalHeights M) :
      flowPoint t s ∈ ball (0 : ℂ) (2 * M) := by
    apply closedSquare_subset_ball hM
    exact ⟨by simpa [RtFlowDataSpec.flowPoint] using ht,
      by simpa [RtFlowDataSpec.flowPoint] using (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩ : |s| ≤ M)⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    have hw := hpoint t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) y hy
    have hz := hmap hw
    obtain ⟨d, hd, he⟩ := hproject _ hz
    have htime : HasDerivAt (fun r : ℝ => flowPoint r y) (1 : ℂ) t := by
      simpa [RtFlowDataSpec.flowPoint] using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const
        ((y : ℂ) * Complex.I)
    refine ⟨mem_image_of_mem _ (homega hz), hcaps _ hz, ?_⟩
    have hreal := (hd.comp _ (hΦ _ hw)).scomp t htime
    rw [one_smul, he] at hreal
    exact hreal
  · intro t ht
    rintro ⟨s, hs, he⟩
    have ht' : |t| ≤ M := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hw := hinj (hpoint 0 (by simpa using hM.le) s hs) (hpoint t ht' y hy) he
    have hr := congrArg Complex.re hw
    simp [RtFlowDataSpec.flowPoint] at hr
    linarith [ht.1]

private theorem boxes_of_pulled_form {ι : Type*} {l : Filter ι} {D : ι → FlowDomain}
    {η : ι → ℝ} {σ : ι → ℂ} {v : ℂ} {M : ℝ}
    (hM : 0 < M) (hv : ‖v‖ = 1) (hσ : Tendsto σ l (𝓝 0))
    (hσn : ∀ᶠ i in l, σ i ≠ 0) (hpull : PulledForm l D η σ v)
    (hg : ∀ᶠ i in l,
      let B := ball (0 : ℂ) (1 / 12)
      B ⊆ (D i).omegaLift ∧ InjOn (D i).project B ∧
      (∀ z ∈ B, (D i).project z ∉ (D i).caps ∧ flowGraphOffset (D i) z) ∧
      ∀ z ∈ B, ∃ d, HasDerivAt (D i).project d z ∧
        d * flowField (η i) (D i).Δ z = flowCoordinateField (D i) (η i) ((D i).project z)) :
    InitialFlowbox l D η σ v M := by
  classical
  let a := fun i u => σ i * flowTimeForm (η i) (D i).Δ (σ i * u)
  let U := ball (0 : ℂ) (2 * M)
  let R := ball (0 : ℂ) (3 * M)
  have hRU : R ⊆ ball 0 (4 * M) := ball_subset_ball (by linarith)
  have hzero : (0 : ℂ) ∈ R := by simp [R, hM]
  have hc := hpull.2.1 (closedBall (0 : ℂ) (4 * M)) (isCompact_closedBall _ _) (subset_univ _)
  have hpExists : ∀ᶠ i in l, ∃ p : ℂ → ℂ, p 0 = 0 ∧
      ∀ u ∈ ball 0 (4 * M), HasDerivAt p (a i u) u := by
    filter_upwards [hc, hpull.1] with i hi hai
    have hd : DifferentiableOn ℂ (a i) (ball 0 (4 * M)) :=
      fun u hu => (hai u (hi (ball_subset_closedBall hu))).differentiableAt.differentiableWithinAt
    exact hd.isExactOn_ball.with_val_at 0 0
  let p : ι → ℂ → ℂ := fun i =>
    if h : ∃ P : ℂ → ℂ, P 0 = 0 ∧ ∀ u ∈ ball 0 (4 * M), HasDerivAt P (a i u) u
    then h.choose else 0
  have hp : ∀ᶠ i in l, p i 0 = 0 ∧
      ∀ u ∈ ball 0 (4 * M), HasDerivAt (p i) (a i u) u := by
    filter_upwards [hpExists] with i hi
    simpa only [p, dite_eq_left hi] using hi.choose_spec
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ x ∈ R, ‖a i x - v⁻¹‖ ≤ ε := by
    filter_upwards [hpull.2.2 (closedBall (0 : ℂ) (4 * M)) (isCompact_closedBall _ _)
      (subset_univ _) ε hε] with i hi
    exact fun x hx => (by simpa [a, dist_eq_norm] using hi x (ball_subset_closedBall (hRU hx)) : _ < ε).le
  let Q := fun i (q : ℂ → ℂ) => MapsTo q U R ∧
    ∀ w ∈ U, p i (q w) = w ∧ HasDerivAt q (a i (q w))⁻¹ w
  have hqExists : ∀ᶠ i in l, InjOn (p i) R ∧ ∃ q, Q i q := by
    filter_upwards [hp, hclose (1 / 8) (by norm_num)] with i hi hai
    exact primitive_inverse hM hv hi.1 hi.2 hai
  let q : ι → ℂ → ℂ := fun i => if h : ∃ q, Q i q then h.choose else 0
  have hq : ∀ᶠ i in l, InjOn (p i) R ∧ Q i (q i) := by
    filter_upwards [hqExists] with i hi
    exact ⟨hi.1, by simpa only [q, dite_eq_left hi.2] using hi.2.choose_spec⟩
  have hqHol : ∀ᶠ i in l, DifferentiableOn ℂ (q i) U :=
    hq.mono fun i hi x hx => ((hi.2.2 x hx).2).differentiableAt.differentiableWithinAt
  have hqConv : _root_.TendstoLocallyUniformlyOn q (fun w => v * w) l U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro S hSU hS
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hq, hp, hclose (ε / (4 * M)) (by positivity)] with i hqi hpi hci
    intro w hw
    have hwU := hSU hw
    have hx := hqi.2.1 hwU
    have hs := primitive_secant hpi.2 hci hM _ hx 0 hzero
    rw [hpi.1, sub_zero, sub_zero, (hqi.2.2 w hwU).1] at hs
    rw [mem_ball, dist_zero_right] at hx
    have hvn : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
    rw [dist_comm, dist_eq_norm, show q i w - v * w = - (v * (w - v⁻¹ * q i w)) by field_simp; ring,
      norm_neg, norm_mul, hv, one_mul]
    apply hs.trans_lt
    calc
      _ < (ε / (4 * M)) * (3 * M) := mul_lt_mul_of_pos_left hx (by positivity)
      _ < ε := by field_simp; nlinarith
  have hIter (n : ℕ) : _root_.TendstoLocallyUniformlyOn
      (fun i => iteratedDeriv n (q i)) (iteratedDeriv n (fun w => v * w)) l U := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hqConv
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (hqHol.mono fun i hi x hx => by
        rw [iteratedDeriv_eq_iterate]
        exact ((hi.analyticOnNhd isOpen_ball x hx).iterated_deriv n).differentiableAt.differentiableWithinAt)
        isOpen_ball
  have hConv (n : ℕ) : LimitSpec.TendstoLocallyUniformlyOn l dist (fun _ => U)
      (fun i => iteratedDeriv n (q i)) U (iteratedDeriv n (fun w => v * w)) := by
    refine ⟨fun _ _ h => Eventually.of_forall fun _ => h, ?_⟩
    intro S hS hSU ε hε
    exact (Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp (hIter n) S hSU hS)
      ε hε).mono fun i hi x hx => by simpa only [dist_comm] using hi x hx
  have hsq := closedSquare_subset_ball hM
  refine ⟨hpull, p, q, fun _ => U, ?_, ?_, U, isOpen_ball, hsq, hConv⟩
  swap
  · intro n
    exact ⟨fun S hS hSS => (hConv n).1 S hS (hSS.trans hsq),
      fun S hS hSS => (hConv n).2 S hS (hSS.trans hsq)⟩
  have hsmall := Metric.tendsto_nhds.mp hσ (1 / (48 * M)) (by positivity)
  filter_upwards [hp, hq, hc, hσn, hg, hsmall] with i hpi hqi hci hsi hgi hsm
  let Φ := flowInitialChart (σ i) (q i)
  have hΦB : MapsTo Φ U (ball 0 (1 / 12)) := by
    intro w hw
    have h := hqi.2.1 hw
    rw [dist_zero_right] at hsm
    rw [mem_ball, dist_zero_right] at h ⊢
    change ‖σ i * q i w‖ < 1 / 12
    rw [norm_mul]
    calc
      _ ≤ ‖σ i‖ * (3 * M) := mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
      _ < _ := by
        have ht := mul_lt_mul_of_pos_right hsm (by positivity : 0 < 3 * M)
        have he : (1 / (48 * M)) * (3 * M) < 1 / 12 := by field_simp; nlinarith
        exact ht.trans he
  have hΦd (w : ℂ) (hw : w ∈ U) : HasDerivAt Φ (flowField (η i) (D i).Δ (Φ w)) w := by
    have h := ((hqi.2.2 w hw).2).const_mul (σ i)
    have hΔ := (hci (ball_subset_closedBall (hRU (hqi.2.1 hw)))).2
    change (D i).Δ (Φ w) ≠ 0 at hΔ
    have he : σ i * (a i (q i w))⁻¹ = flowField (η i) (D i).Δ (Φ w) := by
      simp only [RtFlowDataSpec.flowField, ite_eq_right hΔ, a, mul_inv_rev]
      rw [mul_comm (σ i), mul_assoc, inv_mul_cancel₀ hsi, mul_one]
      rfl
    exact he ▸ h
  have hΦi : InjOn ((D i).project ∘ Φ) U := by
    intro w hw z hz he
    have he' := hgi.2.1 (hΦB hw) (hΦB hz) he
    have heq : q i w = q i z := mul_left_cancel₀ hsi he'
    rw [← (hqi.2.2 w hw).1, ← (hqi.2.2 z hz).1, heq]
  refine ⟨⟨hM, hsi, hpi.1, ⟨isOpen_ball, fun x hx => (hpi.2 x hx).differentiableAt⟩,
    ?_, hqi.1, isOpen_ball, hsq, ⟨isOpen_ball, fun w hw => ((hqi.2.2 w hw).2).differentiableAt⟩,
    hqi.2.1, fun w hw => (hqi.2.2 w hw).1, (fun _ hw => hgi.1 (hΦB hw)), hΦi, ?_⟩, ?_⟩
  · intro x hx
    exact ⟨(hci (ball_subset_closedBall hx)).1, (hci (ball_subset_closedBall hx)).2, hpi.2 x hx⟩
  · exact fun w hw => ⟨hΦd w hw, (hgi.2.2.1 _ (hΦB hw)).2⟩
  · exact initial_trajectories hM hΦB hgi.1 (fun z hz => (hgi.2.2.1 z hz).1) hΦi hΦd hgi.2.2.2

private theorem disk_geometry_box (W Δ : ℂ → ℂ) (η : ℝ) :
    let D := FlowDomain.disk W Δ
    let B := ball (0 : ℂ) (1 / 12)
    B ⊆ D.omegaLift ∧ InjOn D.project B ∧
    (∀ z ∈ B, D.project z ∉ D.caps ∧ flowGraphOffset D z) ∧
    ∀ z ∈ B, ∃ d, HasDerivAt D.project d z ∧
      d * flowField η D.Δ z = flowCoordinateField D η (D.project z) := by
  have hsub : ball (0 : ℂ) (1 / 12) ⊆ (FlowDomain.disk W Δ).omegaLift :=
    ball_subset_ball (by norm_num)
  refine ⟨hsub, fun _ _ _ _ h => h, ?_, fun z _ => ⟨1, hasDerivAt_id z, one_mul _⟩⟩
  intro z hz
  refine ⟨?_, trivial⟩
  intro hc
  have hs := disk_cap_sphere W Δ hc
  have ht := hsub hz
  change z ∈ ball (0 : ℂ) 1 at ht
  rw [mem_ball, dist_zero_right] at ht
  have hh : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right, RtFlowDataSpec.FlowDomain.project] using hs
  linarith

theorem diskInitialFlowbox : FlowboxSpec.diskInitialFlowbox_type := by
  intro ι l f h W Δ η center scale σ v R₁ M H hm hR hM
  have hM' : 0 < M := by nlinarith
  have hb := diskFlowBounds l f h W Δ η H
  have hf := (diskTimeForm l f h W Δ η H).2
  have hA : ∀ᶠ i in l, AnalyticOnNhd ℂ (Δ i) (ball 0 (5 / 4)) :=
    H.2.1.mono fun i hi => (displacement_analytic hi.2.2.1).mono (ball_subset_ball (by norm_num))
  have hg := Eventually.of_forall (f := l) (fun i => disk_geometry_box (W i) (Δ i) (η i))
  exact boxes_of_pulled_form hM' hm.1 hm.2.2.1 (hm.2.1.mono fun _ hi => hi.2)
    (scaled_form_limit hb hf hA (hg.mono fun _ hi => hi.1) hm) hg

private theorem cylinder_project_int {C : CylinderData} {z w : ℂ}
    (h : (FlowDomain.cylinder C).project z = (FlowDomain.cylinder C).project w) :
    ∃ n : ℤ, z = w + (n : ℂ) := by
  let A : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hA : A ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let D := FlowDomain.cylinder C
  change Complex.exp (D.exponentialFactor * z) = Complex.exp (D.exponentialFactor * w) at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  change D.exponentialFactor * z = D.exponentialFactor * w + (n : ℂ) * A at hn
  change ((if C.heights.lower = ⊥ then RtFlowDataSpec.FlowDomain.endSign .lower
    else RtFlowDataSpec.FlowDomain.endSign .upper : ℝ) : ℂ) * A * z =
    ((if C.heights.lower = ⊥ then RtFlowDataSpec.FlowDomain.endSign .lower
    else RtFlowDataSpec.FlowDomain.endSign .upper : ℝ) : ℂ) * A * w + (n : ℂ) * A at hn
  by_cases hl : C.heights.lower = ⊥
  · refine ⟨-n, mul_left_cancel₀ hA ?_⟩
    simp only [ite_eq_left hl, RtFlowDataSpec.FlowDomain.endSign, Complex.ofReal_neg, Complex.ofReal_one,
      Int.cast_neg] at hn ⊢
    linear_combination -hn
  · refine ⟨n, mul_left_cancel₀ hA ?_⟩
    simp only [ite_eq_right hl, RtFlowDataSpec.FlowDomain.endSign, Complex.ofReal_one, one_mul] at hn
    linear_combination hn

private theorem cylinder_project_im {C : CylinderData} {z w : ℂ}
    (h : (FlowDomain.cylinder C).project z = (FlowDomain.cylinder C).project w) : z.im = w.im := by
  obtain ⟨n, hn⟩ := cylinder_project_int h
  simpa using congrArg Complex.im hn

private theorem cylinder_field_project (C : CylinderData) (η : ℝ)
    (hL : CylinderLiftOnStrip C) {z : ℂ} (hz : z ∈ C.heights.strip 4) :
    let D := FlowDomain.cylinder C
    ∃ d, HasDerivAt D.project d z ∧
      d * flowField η D.Δ z = flowCoordinateField D η (D.project z) := by
  classical
  let D := FlowDomain.cylinder C
  let k := D.exponentialFactor
  let w := D.representative (D.project z)
  have hk : k ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    by_cases hl : C.heights.lower = ⊥ <;>
      simp [k, D, RtFlowDataSpec.FlowDomain.exponentialFactor, RtFlowDataSpec.FlowDomain.coordinateSign,
        RtFlowDataSpec.FlowDomain.endSign, hl, hp, Complex.I_ne_zero]
  have hwq : D.project w = D.project z := by
    change Complex.exp (k * (Complex.log (Complex.exp (k * z)) / k)) = Complex.exp (k * z)
    rw [mul_div_left_comm, div_self hk, mul_one, Complex.exp_log (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := cylinder_project_int hwq
  have hw : w ∈ C.heights.strip 4 := by
    simpa [hn, CylinderInterval.strip] using hz
  -- The strip is invariant under horizontal shifts. Extend periodically to
  -- compare the derivatives at the lift and at the logarithmic representative.
  let Δ₀ := fun u => if u ∈ C.heights.strip 4 then C.Δ u else 0
  have hp : Function.Periodic Δ₀ (1 : ℂ) := by
    intro u
    have he : u + 1 ∈ C.heights.strip 4 ↔ u ∈ C.heights.strip 4 := by
      simp [CylinderInterval.strip]
    by_cases hu : u ∈ C.heights.strip 4
    · simp [Δ₀, hu, he.mpr hu, hL.2.1 u hu]
    · simp [Δ₀, hu, mt he.mp hu]
  have hp' : ∀ j : ℕ, Function.Periodic (iteratedDeriv j Δ₀) (n : ℂ) := by
    intro j u
    have H : (fun x => Δ₀ (x + (n : ℂ))) = Δ₀ := funext (by simpa using hp.int_mul n)
    have he := congrArg (fun f : ℂ → ℂ => iteratedDeriv j f u) H
    simpa only [iteratedDeriv_comp_add_const] using he
  have hen (u : ℂ) (hu : u ∈ C.heights.strip 4) : Δ₀ =ᶠ[𝓝 u] C.Δ := by
    filter_upwards [hL.1.1.mem_nhds hu] with x hx
    simp [Δ₀, hx]
  have hd (j : ℕ) : iteratedDeriv j C.Δ w = iteratedDeriv j C.Δ z := calc
    _ = iteratedDeriv j Δ₀ w := ((hen w hw).iteratedDeriv_eq j).symm
    _ = iteratedDeriv j Δ₀ z := by rw [hn]; exact hp' j z
    _ = _ := (hen z hz).iteratedDeriv_eq j
  have hd0 : C.Δ w = C.Δ z := by simpa using hd 0
  have hd1 : deriv C.Δ w = deriv C.Δ z := by simpa [iteratedDeriv_succ] using hd 1
  have hfield : flowField η C.Δ w = flowField η C.Δ z := by
    simp only [RtFlowDataSpec.flowField, RtFlowDataSpec.flowTimeForm, hd0, hd1, hd 2]
  refine ⟨k * D.project z, ?_, ?_⟩
  · change HasDerivAt (fun x => Complex.exp (k * x)) (k * Complex.exp (k * z)) z
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul k).cexp
  · change k * D.project z * flowField η C.Δ z = k * D.project z * flowField η C.Δ w
    rw [hfield]

private theorem cylinder_geometry_box {C : CylinderData} {r : CylinderReturn} {η : ℝ}
    (hlo : C.truncatedHeights.lower < ((-1 : ℝ) : EReal))
    (hhi : ((1 : ℝ) : EReal) < C.truncatedHeights.upper)
    (hlo' : C.heights.lower < ((-1 : ℝ) : EReal))
    (hhi' : ((1 : ℝ) : EReal) < C.heights.upper)
    (hgraph : CylinderGraph r C)
    (hslope : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| < 1)
    (hL : CylinderLiftOnStrip C) :
    let D := FlowDomain.cylinder C
    let B := ball (0 : ℂ) (1 / 12)
    B ⊆ D.omegaLift ∧ InjOn D.project B ∧
    (∀ z ∈ B, D.project z ∉ D.caps ∧ flowGraphOffset D z) ∧
    ∀ z ∈ B, ∃ d, HasDerivAt D.project d z ∧
      d * flowField η D.Δ z = flowCoordinateField D η (D.project z) := by
  let D := FlowDomain.cylinder C
  let B := ball (0 : ℂ) (1 / 12)
  have hr (z : ℂ) (hz : z ∈ B) : |z.re| < 1 / 12 :=
    (Complex.abs_re_le_norm z).trans_lt (by simpa [B, mem_ball, dist_zero_right] using hz)
  have hi (z : ℂ) (hz : z ∈ B) : |z.im| < 1 / 12 :=
    (Complex.abs_im_le_norm z).trans_lt (by simpa [B, mem_ball, dist_zero_right] using hz)
  have him (z : ℂ) (hz : z ∈ B) : -1 < z.im ∧ z.im < 1 := by
    have hh := abs_lt.mp (hi z hz)
    constructor <;> linarith [hh.1, hh.2]
  have hsub : B ⊆ D.omegaLift := by
    intro z hz
    change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
      ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper
    simpa using ⟨hlo.trans (EReal.coe_lt_coe_iff.mpr (him z hz).1),
      (EReal.coe_lt_coe_iff.mpr (him z hz).2).trans hhi⟩
  refine ⟨hsub, ?_, ?_, ?_⟩
  · intro z hz w hw h
    obtain ⟨n, hn⟩ := cylinder_project_int h
    have hnr : z.re = w.re + (n : ℝ) := by simpa using congrArg Complex.re hn
    have hz' := abs_lt.mp (hr z hz)
    have hw' := abs_lt.mp (hr w hw)
    have hn' : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by constructor <;> linarith [hz'.1, hz'.2, hw'.1, hw'.2]
    have hh : n = 0 := by
      have h1 : -1 < n := by exact_mod_cast hn'.1
      have h2 : n < 1 := by exact_mod_cast hn'.2
      omega
    simpa [hh] using hn
  · intro z hz
    have hIn : Icc (-1 : ℝ) 1 ⊆ C.heights.withEnds := by
      intro t ht
      exact ⟨hlo'.le.trans (EReal.coe_le_coe_iff.mpr ht.1),
        (EReal.coe_le_coe_iff.mpr ht.2).trans hhi'.le⟩
    refine ⟨?_, ?_⟩
    · intro hc
      simp only [RtFlowDataSpec.FlowDomain.caps, mem_iUnion, mem_image] at hc
      obtain ⟨c, hc, t, ht, he⟩ := hc
      obtain ⟨s, ⟨a, ha⟩, rfl⟩ := hc
      have him' : z.im = C.capHeight s := by
        simpa [D, RtFlowDataSpec.FlowDomain.capLift] using (cylinder_project_im he.symm)
      have h := hsub hz
      change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
        ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at h
      rcases s with _ | _
      · have hne : C.heights.lower ≠ ⊥ := by
          change C.heights.lower = (a : EReal) at ha
          simp [ha]
        have ht := h.1
        simp [CylinderData.truncatedHeights, hne, him'] at ht
      · have hne : C.heights.upper ≠ ⊤ := by
          change C.heights.upper = (a : EReal) at ha
          simp [ha]
        have ht := h.2
        simp [CylinderData.truncatedHeights, hne, him'] at ht
    · have hconv : Convex ℝ C.heights.withEnds := by
        change Convex ℝ ((fun t : ℝ => (t : EReal)) ⁻¹' Icc C.heights.lower C.heights.upper)
        exact (show OrdConnected ((fun t : ℝ => (t : EReal)) ⁻¹' Icc C.heights.lower C.heights.upper) from
          ordConnected_Icc.preimage_mono (fun _ _ h => EReal.coe_le_coe_iff.mpr h)).convex
      have h := hconv.norm_image_sub_le_of_norm_derivWithin_le
        (hgraph.2.2.2.1.differentiableOn (by norm_num))
        (fun y hy => by simpa [Real.norm_eq_abs] using (hslope y hy).le)
        (hIn (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))
        (hIn ⟨(him z hz).1.le, (him z hz).2.le⟩)
      rw [hgraph.2.2.1, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
      change |z.re - C.x₀ z.im| < 1 / 3
      have ht := abs_sub z.re (C.x₀ z.im)
      linarith [hr z hz, hi z hz]
  · intro z hz
    apply cylinder_field_project C η hL
    constructor
    · exact hlo'.trans (EReal.coe_lt_coe_iff.mpr (by linarith [(him z hz).1]))
    · exact (EReal.coe_lt_coe_iff.mpr (by linarith [(him z hz).2])).trans hhi'

private theorem cylinder_initial_flowbox {ι : Type*} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData} {η : ι → ℝ} {mStar : ℝ → ℝ}
    {center scale σ : ι → ℂ} {v : ℂ} {M : ℝ}
    (H : CylinderFlowInput l r C η mStar) (hM : 0 < M)
    (hm : FlowMicroscopic l (fun i => .cylinder (C i)) η center scale σ v) :
    InitialFlowbox l (fun i => .cylinder (C i)) η σ v M := by
  obtain ⟨hb, hlo, hhi⟩ := cylinderFlowBounds l r C η mStar H
  have hf := cylinderTimeFormAsymptotics H
  obtain ⟨_, _, hB⟩ := hb.2.2
  have ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (C i).Δ (flowCollar (.cylinder (C i))) := by
    filter_upwards [H.2.1.1, hB] with i hi hbi
    have hA := displacement_analytic hi.2.2.2.2.1.1
    intro z hz
    exact hA z ((hbi.2.2.2.1 z hz).1 (mem_closedBall_self (by norm_num)))
  have hlo' := H.2.1.2.2.1
  have hhi' := H.2.1.2.2.2.1
  rw [EReal.tendsto_nhds_bot_iff_real] at hlo hlo'
  rw [EReal.tendsto_nhds_top_iff_real] at hhi hhi'
  have hg := (((((hlo (-1)).and (hhi 1)).and (hlo' (-1))).and (hhi' 1)).and
    (H.2.1.1.and (H.2.1.2.2.2.2.1 1 zero_lt_one))).mono fun i hi =>
      cylinder_geometry_box (η := η i) hi.1.1.1.1 hi.1.1.1.2 hi.1.1.2 hi.1.2
        hi.2.1.2.1 hi.2.2 hi.2.1.2.2.2.2.1
  exact boxes_of_pulled_form hM hm.1 hm.2.2.1 (hm.2.1.mono fun _ hi => hi.2)
    (scaled_form_limit hb hf ha (hg.mono fun _ hi => hi.1) hm) hg

theorem fixedCylinderInitialFlowbox : FlowboxSpec.fixedCylinderInitialFlowbox_type := by
  intro f u r C η mStar center scale σ v R₁ M
  dsimp only
  intro H hm hR hM
  exact cylinder_initial_flowbox H.2.2.2 (by nlinarith) hm

theorem successiveCylinderInitialFlowbox : FlowboxSpec.successiveCylinderInitialFlowbox_type := by
  intro f outer inner r C η mStar center scale σ v R₁ M
  dsimp only
  intro H hm hR hM
  exact cylinder_initial_flowbox H.2.2.2 (by nlinarith) hm


theorem initialTrajectories_eq_flow : FlowboxSpec.initialTrajectories_eq_flow_type := by
  open Specs.YeChenII.FlowExist in
  intro D η M Φ hM H X hX y hy
  dsimp only
  intro hmap hvel
  let c := fun t : ℝ => D.project (Φ (flowPoint t y))
  let x := D.project (RtFlowDataSpec.flowTransversal Φ y)
  let J : D13Unified.OpenTimeInterval :=
    ⟨⟨Ioo (-M) M, ⟨0, by constructor <;> linarith⟩, ordConnected_Ioo⟩, isOpen_Ioo⟩
  have h0 : (0 : ℝ) ∈ J.carrier := ⟨by linarith, hM⟩
  obtain ⟨hc0, hc, hreturn⟩ := H y hy
  have hcd (t : ℝ) (ht : t ∈ J.carrier) : HasDerivAt c (velocity X (c t)) t :=
    (hvel t ht).symm ▸ (hc t ht).2.2
  have htraj : Trajectory X J c := by
    refine ⟨?_, hmap, hcd⟩
    apply (contDiffOn_one_iff_derivWithin J.isOpen.uniqueDiffOn).2
    have hdiff : DifferentiableOn ℝ c J.carrier :=
      fun t ht => (hcd t ht).differentiableAt.differentiableWithinAt
    refine ⟨hdiff, ?_⟩
    exact (hX.continuousOn.comp hdiff.continuousOn hmap).congr
      (fun t ht => (hcd t ht).hasDerivWithinAt.derivWithin (J.isOpen.uniqueDiffOn t ht))
  have hx : x ∈ X.domain := hmap h0
  have hmax := (YeChenII.FlowExist.maximalTrajectory X hX x hx).2.2.2 J c htraj h0 hc0
  refine ⟨hmax.1, hmax.2, ?_⟩
  intro t ht
  have ht' : t ∈ J.carrier := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : flow X t x = c t := hmax.2 ht'
  change flow X t x ∉ D.caps ∧ flow X t x ∉ RtFlowDataSpec.flowTransversalSet D M Φ
  rw [he]
  exact ⟨(hc t ht').2.1, hreturn t ht⟩

end YeChenII
