import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointInjective
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointCompact
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAwayWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import Mathlib.Topology.MetricSpace.Thickening

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEndpointCompact
open Set Function Filter Metric
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MEndpointInjective
open Specs.YeChenExp.MEndpointCompact

/-- Compactness and injectivity on the endpoint set give injectivity on a
bounded open neighborhood. -/
theorem endpointLimitSet_injective_neighborhood_of_injOn
    (hCompact : endpointLimitSet_compact_type) (hInj : endpointLimitSet_injOn_type) :
    endpointLimitSet_injective_neighborhood_type := by
  intro lam c hlam hJ hrep hc hc'
  let K : Set ℂ := Specs.YeChenExp.MEndpoint.endpointLimitSet lam c
  have hK : IsCompact K := hCompact lam c hlam hJ hrep hc hc'
  have hI : InjOn (f lam) K := hInj lam c hlam hJ hrep hc hc'
  have hLocal (x : ℂ) : ∃ V ∈ 𝓝 x, InjOn (f lam) V := by
    obtain ⟨U, V, g, hx, _, _, hpair, _, _⟩ :=
      D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse univ (f lam) x
        (iterate_conformal hlam 1).1 (mem_univ x) ((iterate_conformal hlam 1).2 x (mem_univ x))
    exact ⟨U, hpair.1.1.mem_nhds hx, hpair.2.2.2.2.1.injOn⟩
  obtain ⟨V, hVo, hKV, hV⟩ := hI.exists_isOpen_superset hK
    (fun x _ => (hasDerivAt_f lam x).continuousAt) (fun x _ => hLocal x)
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  exact ⟨V ∩ ball 0 R, hVo.inter isOpen_ball, isBounded_ball.subset inter_subset_right,
    subset_inter hKV hKR, hV.mono inter_subset_left⟩

/-- If two iterates have marked right inverses whose compositions stay in an
injectivity set for the composite forward map, the last inverse steps agree. -/
private theorem last_inverse_steps_eq {X : Type*} (F : X → X) {d D : ℕ}
    (hd : 0 < d) (hD : 0 < D) {G H : X → X} {s t : Set X} {x : X}
    (hx : x ∈ s) (hGx : G x ∈ s) (hHx : H x ∈ s)
    (hG : RightInvOn G (F^[d]) s) (hH : RightInvOn H (F^[D]) s)
    (hinj : InjOn (F^[d] ∘ F^[D]) t) (hGH : G (H x) ∈ t) (hHG : H (G x) ∈ t) :
    F^[d - 1] (G x) = F^[D - 1] (H x) := by
  have hcomm : G (H x) = H (G x) := by
    apply hinj hGH hHG
    rw [comp_apply, comp_apply, ← iterate_add_apply, add_comm, iterate_add_apply,
      hG hHx, hH hx, hH hGx, hG hx]
  rcases le_total d D with hle | hle
  · have hshort : F^[D - d] (H x) = G x := by
      have he := congrArg (F^[D - d] ∘ F^[d]) hcomm
      simpa only [comp_apply, hG hHx, ← iterate_add_apply, Nat.sub_add_cancel hle,
        hH hGx] using he
    calc
      F^[d - 1] (G x) = F^[d - 1] (F^[D - d] (H x)) := by rw [hshort]
      _ = F^[D - 1] (H x) := by rw [← iterate_add_apply]; congr 2; omega
  · have hshort : F^[d - D] (G x) = H x := by
      have he := congrArg (F^[d - D] ∘ F^[D]) hcomm.symm
      simpa only [comp_apply, hH hGx, ← iterate_add_apply, Nat.sub_add_cancel hle,
        hG hHx] using he
    symm
    calc
      F^[D - 1] (H x) = F^[D - 1] (F^[d - D] (G x)) := by rw [hshort]
      _ = F^[d - 1] (G x) := by rw [← iterate_add_apply]; congr 2; omega

private noncomputable def returnInChart (lam w e : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  ((f lam)^[n] (w + e * v) - w) / e

private theorem chart_return {lam w e : ℂ} (he : e ≠ 0) (n : ℕ) (v : ℂ) :
    w + e * returnInChart lam w e n v = (f lam)^[n] (w + e * v) := by
  unfold returnInChart
  field_simp
  ring

private theorem returnInChart_iterate {lam w e : ℂ} (he : e ≠ 0) (n : ℕ) :
    returnInChart lam w e n = (returnInChart lam w e 1)^[n] := by
  have hSemi : Semiconj (fun v => w + e * v) (returnInChart lam w e 1) (f lam) := by
    intro v
    simpa using chart_return (lam := lam) (w := w) he 1 v
  funext v
  apply mul_right_injective₀ he
  apply add_right_injective w
  change w + e * returnInChart lam w e n v = w + e * (returnInChart lam w e 1)^[n] v
  rw [chart_return he]
  exact (hSemi.iterate_right n v).symm

private theorem returnInChart_differentiable (lam w e : ℂ) (n : ℕ) :
    Differentiable ℂ (returnInChart lam w e n) := by
  intro v
  exact (((hasDerivAt_iterate lam n _).differentiableAt.comp v
    ((differentiableAt_id.const_mul e).const_add w)).sub_const w).div_const e

private theorem uniform_return_bound {F : ℕ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hF : TendstoLocallyUniformlyOn F id atTop (ball 0 r)) :
    ∀ᶠ i in atTop, ∀ v ∈ closedBall 0 (r / 2), ‖F i v - v‖ < r / 16 := by
  have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hF
    (closedBall 0 (r / 2)) (closedBall_subset_ball (by linarith)) (isCompact_closedBall _ _)
  exact (Metric.tendstoUniformlyOn_iff.mp h (r / 16) (by positivity)).mono
    fun i hi v hv => by simpa only [id_eq, dist_comm v, dist_eq_norm] using hi v hv

private theorem eventually_injOn_return {F : ℕ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hFd : ∀ i, Differentiable ℂ (F i))
    (hF : TendstoLocallyUniformlyOn F id atTop (ball 0 r)) :
    ∀ᶠ i in atTop, InjOn (F i) (closedBall 0 (r / 2)) := by
  have hc : Specs.YeChenExp.Limits.HolomorphicConvergesOn atTop
      (fun _ => univ) (ball 0 r) F id := by
    refine ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩,
      Eventually.of_forall (fun i => ⟨isOpen_univ, fun z _ => hFd i z⟩), ?_⟩
    intro K hK hKr
    exact ⟨Eventually.of_forall (fun _ => subset_univ K),
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hF K hKr hK⟩
  obtain ⟨V, _, hKV, _, hV⟩ := eventually_univalent_near_compact
    (ι := ℕ) atTop (fun _ => univ) (ball 0 r) F id hc injective_id.injOn
    (closedBall 0 (r / 2)) (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))
  exact hV.mono fun _ hi => hi.2.2.mono hKV

private theorem eventually_eq_last_steps {lam w : ℂ} {e : ℕ → ℂ}
    (he : ∀ i, e i ≠ 0) {d D : ℕ → ℕ} {G H : ℕ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hG : TendstoLocallyUniformlyOn G id atTop (ball 0 r))
    (hH : TendstoLocallyUniformlyOn H id atTop (ball 0 r))
    (hd : TendstoLocallyUniformlyOn (fun i => returnInChart lam w (e i) (d i))
      id atTop (ball 0 r))
    (hD : TendstoLocallyUniformlyOn (fun i => returnInChart lam w (e i) (D i))
      id atTop (ball 0 r))
    (hInv : ∀ᶠ i in atTop, 0 < d i ∧ 0 < D i ∧
      RightInvOn (G i) (returnInChart lam w (e i) (d i)) (ball 0 r) ∧
      RightInvOn (H i) (returnInChart lam w (e i) (D i)) (ball 0 r)) :
    ∀ᶠ i in atTop, (f lam)^[d i - 1] (w + e i * G i 0) =
      (f lam)^[D i - 1] (w + e i * H i 0) := by
  filter_upwards [hInv, uniform_return_bound hr hG, uniform_return_bound hr hH,
    uniform_return_bound hr hD,
    eventually_injOn_return hr (fun i => returnInChart_differentiable lam w (e i) (d i)) hd,
    eventually_injOn_return hr (fun i => returnInChart_differentiable lam w (e i) (D i)) hD]
    with i hi bG bH bD jF jE
  let F := returnInChart lam w (e i) 1
  have hFn (n : ℕ) : returnInChart lam w (e i) n = F^[n] :=
    returnInChart_iterate (he i) n
  have hBall {v : ℂ} {s : ℝ} : v ∈ ball 0 s ↔ ‖v‖ < s := by simp [mem_ball]
  have hClosed {v : ℂ} {s : ℝ} : v ∈ closedBall 0 s ↔ ‖v‖ ≤ s := by simp [mem_closedBall]
  have zeroMem : (0 : ℂ) ∈ closedBall 0 (r / 2) := mem_closedBall_self (by positivity)
  have g0 : ‖G i 0‖ < r / 16 := by simpa using bG 0 zeroMem
  have h0 : ‖H i 0‖ < r / 16 := by simpa using bH 0 zeroMem
  have hGH : G i (H i 0) ∈ ball 0 (r / 4) := by
    have hb := bG (H i 0) (hClosed.mpr (by linarith))
    rw [hBall]
    linarith [norm_le_insert' (G i (H i 0)) (H i 0)]
  have hHG : H i (G i 0) ∈ ball 0 (r / 4) := by
    have hb := bH (G i 0) (hClosed.mpr (by linarith))
    rw [hBall]
    linarith [norm_le_insert' (H i (G i 0)) (G i 0)]
  have hMaps : MapsTo (returnInChart lam w (e i) (D i))
      (ball 0 (r / 4)) (closedBall 0 (r / 2)) := by
    intro v hv
    rw [hBall] at hv
    have hb := bD v (hClosed.mpr (by linarith))
    rw [hClosed]
    linarith [norm_le_insert' (returnInChart lam w (e i) (D i) v) v]
  have hComp : InjOn (F^[d i] ∘ F^[D i]) (ball 0 (r / 4)) := by
    rw [← hFn, ← hFn]
    exact jF.comp (jE.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))) hMaps
  have hEq := last_inverse_steps_eq F hi.1 hi.2.1 (mem_ball_self hr)
    (hBall.mpr (by linarith : ‖G i 0‖ < r))
    (hBall.mpr (by linarith : ‖H i 0‖ < r))
    ((hFn _).symm ▸ hi.2.2.1) ((hFn _).symm ▸ hi.2.2.2) hComp hGH hHG
  rw [← hFn, ← hFn] at hEq
  simpa only [chart_return (he i)] using congrArg (fun v => w + e i * v) hEq

private theorem tendsto_last_step_at_center {lam w : ℂ} (hw : w ≠ 0)
    {e : ℕ → ℂ} (he : ∀ i, e i ≠ 0) (heLim : Tendsto e atTop (𝓝 0))
    {d : ℕ → ℕ} {G : ℕ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hInv : ∀ᶠ i in atTop, 0 < d i ∧
      RightInvOn (G i) (returnInChart lam w (e i) (d i)) (ball 0 r) ∧
      ∀ v ∈ ball 0 r, DifferentiableAt ℂ (G i) v)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) {u : ℂ}
    (hmark : Tendsto (fun i => (f lam)^[d i - 1] (w + e i * G i (a i))) atTop (𝓝 u)) :
    Tendsto (fun i => (f lam)^[d i - 1] (w + e i * G i 0)) atTop (𝓝 u) := by
  let K (i : ℕ) (v : ℂ) := (f lam)^[d i - 1] (w + e i * G i v)
  have hSmall : ∀ᶠ i in atTop, ‖e i‖ * (r + 1) < ‖w‖ := by
    have hh : Tendsto (fun i => ‖e i‖ * (r + 1)) atTop (𝓝 0) := by
      simpa using heLim.norm.mul_const (r + 1)
    exact hh.eventually_lt_const (norm_pos_iff.mpr hw)
  have hdist : ∀ᶠ i in atTop, ‖K i 0 - K i (a i)‖ ≤ ‖a i‖ := by
    filter_upwards [hInv, hSmall, ha.eventually_mem (isOpen_ball.mem_nhds (mem_ball_self hr))]
      with i hi hSmall hiA
    have hdiff (v : ℂ) (hv : v ∈ ball 0 r) : DifferentiableAt ℂ (K i) v :=
      (hasDerivAt_iterate lam _ _).differentiableAt.comp v
        (((hi.2.2 v hv).const_mul (e i)).const_add w)
    have hIdentity : EqOn (f lam ∘ K i) (fun v => w + e i * v) (ball 0 r) := by
      intro v hv
      simp only [comp_apply, K]
      have hsucc : Nat.succ (d i - 1) = d i := by omega
      rw [← iterate_succ_apply' (f lam), hsucc]
      exact (chart_return (he i) (d i) (G i v)).symm.trans (by rw [hi.2.1 hv])
    have hb (v : ℂ) (hv : v ∈ ball 0 r) : ‖deriv (K i) v‖ ≤ 1 := by
      have hL := (hasDerivAt_f lam (K i v)).comp v (hdiff v hv).hasDerivAt
      have hR := ((hasDerivAt_id v).const_mul (e i)).const_add w
      have hR' : HasDerivAt (f lam ∘ K i) (e i) v := by
        simpa using hR.congr_of_eventuallyEq (hIdentity.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv))
      have hEq : (w + e i * v) * deriv (K i) v = e i := by
        have hval : f lam (K i v) = w + e i * v := hIdentity hv
        rw [← hval]
        exact hL.deriv.symm.trans hR'.deriv
      have hN := congrArg norm hEq
      rw [norm_mul] at hN
      have hn : ‖e i‖ < ‖w + e i * v‖ := by
        have hV : ‖v‖ < r := by simpa [mem_ball] using hv
        have htriangle : ‖w‖ ≤ ‖w + e i * v‖ + ‖e i * v‖ := by
          simpa using norm_le_insert' w (w + e i * v)
        rw [norm_mul] at htriangle
        have hprod := mul_le_mul_of_nonneg_left hV.le (norm_nonneg (e i))
        linarith [mul_add ‖e i‖ r 1]
      by_contra! hh
      have hh' := mul_lt_mul_of_pos_left hh ((norm_nonneg (e i)).trans_lt hn)
      rw [mul_one, hN] at hh'
      exact (lt_asymm hn hh').elim
    simpa using (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      hdiff hb hiA (mem_ball_self hr)
  have hnorm : Tendsto (fun i => ‖K i 0 - K i (a i)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hdist (by simpa using ha.norm)
  have hdiffLim : Tendsto (fun i => K i 0 - K i (a i)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa [K] using hdiffLim.add hmark

/-- Two marked near-identity returns in a common chart determine the same limit
of the penultimate marks. -/
theorem eq_of_marked_small_scale_returns {lam w : ℂ} (hw : w ≠ 0)
    {e : ℕ → ℂ} (he : ∀ i, e i ≠ 0) (heLim : Tendsto e atTop (𝓝 0))
    {d D : ℕ → ℕ} {G H : ℕ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : TendstoLocallyUniformlyOn G id atTop (ball 0 r))
    (hH : TendstoLocallyUniformlyOn H id atTop (ball 0 r))
    (hd : TendstoLocallyUniformlyOn
      (fun i v => ((f lam)^[d i] (w + e i * v) - w) / e i) id atTop (ball 0 r))
    (hD : TendstoLocallyUniformlyOn
      (fun i v => ((f lam)^[D i] (w + e i * v) - w) / e i) id atTop (ball 0 r))
    (hInvG : ∀ᶠ i in atTop, 0 < d i ∧
      RightInvOn (G i) (fun v => ((f lam)^[d i] (w + e i * v) - w) / e i) (ball 0 r) ∧
      ∀ v ∈ ball 0 r, DifferentiableAt ℂ (G i) v)
    (hInvH : ∀ᶠ i in atTop, 0 < D i ∧
      RightInvOn (H i) (fun v => ((f lam)^[D i] (w + e i * v) - w) / e i) (ball 0 r) ∧
      ∀ v ∈ ball 0 r, DifferentiableAt ℂ (H i) v)
    {a b : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    {u u' : ℂ}
    (hmarkG : Tendsto (fun i => (f lam)^[d i - 1] (w + e i * G i (a i))) atTop (𝓝 u))
    (hmarkH : Tendsto (fun i => (f lam)^[D i - 1] (w + e i * H i (b i))) atTop (𝓝 u')) :
    u = u' := by
  have hEq := eventually_eq_last_steps he hr hG hH hd hD
    (hInvG.mp (hInvH.mono fun i hH hG => ⟨hG.1, hH.1, hG.2.1, hH.2.1⟩))
  have hGlim := tendsto_last_step_at_center hw he heLim hr hInvG ha hmarkG
  have hHlim := tendsto_last_step_at_center hw he heLim hr hInvH hb hmarkH
  exact tendsto_nhds_unique hGlim (hHlim.congr' (hEq.mono fun _ h => h.symm))

open Specs.YeChenExp.MAwayWidth

set_option maxHeartbeats 400000 in
/-- Choose approximants to the prescribed predecessor first, then append one
step and make both endpoint errors smaller than the square of the chosen scale. -/
private theorem select_appended_segments {lam u : ℂ} (hlam : lam ≠ 0) {c δ : ℝ}
    (hδc : δ < c) (hδw : δ < ‖f lam u‖)
    (hu : u ∈ Specs.YeChenExp.MEndpoint.endpointLimitSet lam c)
    {e : ℕ → ℝ} (he : ∀ k, 0 < e k) :
    ∃ (z : ℕ → ℂ) (n : ℕ → ℕ),
      (∀ k, ∀ j ≤ n k, δ ≤ ‖(f lam)^[j] (z k)‖) ∧
      (∀ k, 0 < n k ∧ dist ((f lam)^[n k] (z k)) (f lam u) < e k ^ 2 ∧
        (truncatedInverseRadius lam (n k) (z k)).toReal < e k ^ 2 ∧
        dist ((f lam)^[n k - 1] (z k)) u < e k ^ 2) := by
  obtain ⟨z₀, n₀, _, hmod, hs, huLim⟩ := hu
  let p k := (f lam)^[n₀ k] (z₀ k)
  let ξ k := (f lam)^[n₀ k + 1] (z₀ k)
  have hξeq (k : ℕ) : ξ k = f lam (p k) := iterate_succ_apply' _ _ _
  have hξ : Tendsto ξ atTop (𝓝 (f lam u)) :=
    ((hasDerivAt_f lam u).continuousAt.tendsto.comp huLim).congr (fun k => (hξeq k).symm)
  have hmod' : ∀ᶠ k in atTop, ∀ j ≤ n₀ k + 1, δ ≤ ‖(f lam)^[j] (z₀ k)‖ := by
    let m k := (Finset.Iic (n₀ k)).inf' Finset.nonempty_Iic (fun j => ‖(f lam)^[j] (z₀ k)‖)
    have hnonneg (k : ℕ) : 0 ≤ m k := by
      exact Finset.le_inf' _ _ (fun _ _ => norm_nonneg _)
    have hEv := eventually_lt_of_lt_liminf (hδc.trans_le hmod)
      (isBoundedUnder_of ⟨0, hnonneg⟩)
    filter_upwards [hEv, hξ.norm.eventually_const_lt hδw] with k hk hξk j hj
    by_cases hj' : j ≤ n₀ k
    · exact hk.le.trans (Finset.inf'_le _ (Finset.mem_Iic.mpr hj'))
    · obtain rfl : j = n₀ k + 1 := by omega
      exact hξk.le
  have hM : ∀ᶠ k in atTop, ‖p k‖ ≤ ‖u‖ + 1 :=
    (huLim.norm.eventually_lt_const (lt_add_one ‖u‖)).mono fun _ hk => hk.le
  obtain ⟨C, _, hstep⟩ := truncatedInverseRadius_step hlam (‖u‖ + 1)
  have hS' : Tendsto (fun k => truncatedInverseRadius lam (n₀ k + 1) (z₀ k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall (fun _ => zero_le)) (hM.mono fun k hk => hstep (n₀ k) (z₀ k) hk)
    change Tendsto (fun k => ENNReal.ofReal C *
      Specs.YeChenExp.MInverseRadius.truncatedInverseRadius lam (n₀ k) (z₀ k)) atTop (𝓝 0)
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hs (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
  have hS := (ENNReal.tendsto_toReal_zero_iff (fun k =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))).mpr hS'
  have hpick (k : ℕ) : ∃ l, (∀ j ≤ n₀ l + 1, δ ≤ ‖(f lam)^[j] (z₀ l)‖) ∧
      dist (ξ l) (f lam u) < e k ^ 2 ∧
        (truncatedInverseRadius lam (n₀ l + 1) (z₀ l)).toReal < e k ^ 2 ∧
        dist (p l) u < e k ^ 2 := by
    have hε : 0 < e k ^ 2 := pow_pos (he k) _
    exact (hmod'.and (((Metric.tendsto_nhds.mp hξ _ hε)).and
      ((hS.eventually_lt_const hε).and (Metric.tendsto_nhds.mp huLim _ hε)))).exists
  choose l hl using hpick
  refine ⟨z₀ ∘ l, fun k => n₀ (l k) + 1, fun k => (hl k).1, fun k => ?_⟩
  exact ⟨Nat.succ_pos _, (hl k).2.1, (hl k).2.2.1, by simpa [p] using (hl k).2.2.2⟩


private theorem additiveWidth_zero_ge {lam x : ℂ} {Γ : Set ℂ} {n : ℕ}
    (hΓ : PuzzleBoundary lam Γ) {t : ℝ} (ht : 0 < t)
    (hball : ball ((f lam)^[n] x) t ⊆ Γᶜ) :
    t ≤ Specs.YeChenExp.CWidthDef.additiveWidth lam Γ x n 0 0 := by
  let ξ := (f lam)^[n] x
  let P := puzzlePiece lam Γ 0 ξ
  have hξ : ξ ∉ Γ := hball (mem_ball_self ht)
  have hp : P = connectedComponentIn Γᶜ ξ := rfl
  obtain ⟨hd, hs, hproper⟩ := puzzlePiece_domain hΓ (n := 0) (z := ξ) hξ
  have hm : ξ ∈ P := hp ▸ mem_connectedComponentIn hξ
  have hR := isRiemannComponent_of_domain hd.2.1 hs hproper hm
  have hsub : ball ξ t ⊆ P := by
    rw [hp]
    exact (convex_ball ξ t).isPreconnected.subset_connectedComponentIn (mem_ball_self ht) hball
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hu : IsSimplyConnected unitDisk := by
    let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
    exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk))
  have hproperU : unitDisk ≠ univ := by
    intro h
    have hone : (1 : ℂ) ∈ unitDisk := h ▸ mem_univ _
    simp [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] at hone
  have hRU := isRiemannComponent_of_domain isOpen_ball hu hproperU hzero
  let A (v : ℂ) := ξ + (t : ℂ) * v
  have hA0 : A 0 = ξ := by simp [A]
  have hDA (v : ℂ) : HasDerivAt A (t : ℂ) v := by
    simpa [A] using ((hasDerivAt_id v).const_mul (t : ℂ)).const_add ξ
  have hcompU := hu.isPathConnected.isConnected.isPreconnected.connectedComponentIn hzero
  have hcompP := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hm
  have hHA : D12Complex.HolomorphicOn (connectedComponentIn unitDisk 0) A := by
    rw [hcompU]
    exact ⟨isOpen_ball, fun v _ => (hDA v).differentiableAt⟩
  have hMA : MapsTo A (connectedComponentIn unitDisk 0) (connectedComponentIn P (A 0)) := by
    rw [hA0, hcompP, hcompU]
    intro v hv
    apply hsub
    have hvNorm : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    change dist (ξ + (t : ℂ) * v) ξ < t
    simpa [dist_eq_norm, A, norm_mul, abs_of_pos ht] using
      (mul_lt_mul_of_pos_left hvNorm ht)
  have hle := conformalRadius_comp_le hRU (hA0.symm ▸ hR) hHA hMA
  change ‖deriv A 0‖ * Specs.YeChenExp.Geometry.conformalRadius
    Specs.YeChenExp.Base.unitDisk 0 ≤ conformalRadius P (A 0) at hle
  rw [hA0, (hDA 0).deriv, conformalRadius_unitDisk hzero] at hle
  have heq : Specs.YeChenExp.CWidthDef.additiveWidth lam Γ x n 0 0 =
      conformalRadius P ξ := by
    simp [Specs.YeChenExp.CWidthDef.additiveWidth, Specs.YeChenExp.CHeightDef.lagRadius,
      Specs.YeChenExp.CPuzzleDef.lagPiece, Specs.YeChenExp.CPuzzleDef.lagPoint, P, ξ,
      puzzlePiece]
    rfl
  rw [heq]
  simpa [abs_of_pos ht] using hle

private theorem recenter_locally_uniform {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 0)) {F : ℕ → ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F id atTop (ball 0 r)) :
    TendstoLocallyUniformlyOn (fun i v => F i (v - a i) + a i) id atTop (ball 0 (r / 2)) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
  intro K hKr _
  have hF' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hF
    (closedBall 0 (3 * r / 4)) (closedBall_subset_ball (by linarith)) (isCompact_closedBall _ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : ∀ᶠ i in atTop, ‖a i‖ < r / 4 :=
    ha.norm.eventually_lt_const (by simpa using (show (0 : ℝ) < r / 4 by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF' ε hε, he] with i hi ha' v hv
  have hv' : ‖v‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using hKr hv
  have hv'' : v - a i ∈ closedBall 0 (3 * r / 4) := by
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_sub_le v (a i)]
  have hdist := hi _ hv''
  rw [id_eq, dist_eq_norm] at hdist
  rw [id_eq, dist_eq_norm, sub_add_eq_sub_sub]
  simpa only [sub_right_comm] using hdist

private theorem marked_return_of_appended_segments (hreturn : awayWidthReturn_type)
    {lam w u : ℂ} (hw : w = f lam u) (hJulia : 0 ∈ Specs.YeChenExp.Julia.J lam)
    {Γ : Set ℂ} (hΓ : PuzzleBoundary lam Γ) (hΓa : CentralOrbitAvoids lam Γ)
    (hwΓ : w ∉ Γ) {c δ : ℝ} (hδ : 0 < δ) (hδc : δ < c) (hδw : δ < ‖w‖)
    (hu : u ∈ Specs.YeChenExp.MEndpoint.endpointLimitSet lam c)
    {e : ℕ → ℝ} (he : ∀ i, 0 < e i) (he1 : ∀ i, e i ≤ 1) (heLim : Tendsto e atTop (𝓝 0)) :
    ∃ (r : ℝ) (d : ℕ → ℕ) (G : ℕ → ℂ → ℂ) (a : ℕ → ℂ),
      0 < r ∧ Tendsto a atTop (𝓝 0) ∧
      TendstoLocallyUniformlyOn G id atTop (ball 0 r) ∧
      TendstoLocallyUniformlyOn (fun i => returnInChart lam w (e i) (d i)) id atTop (ball 0 r) ∧
      (∀ᶠ i in atTop, 0 < d i ∧
        RightInvOn (G i) (returnInChart lam w (e i) (d i)) (ball 0 r) ∧
        ∀ v ∈ ball 0 r, DifferentiableAt ℂ (G i) v) ∧
      Tendsto (fun i => (f lam)^[d i - 1] (w + (e i : ℂ) * G i (a i))) atTop (𝓝 u) := by
  obtain ⟨z, n, hAway, hMark⟩ := select_appended_segments hΓ.1 hδc (hw ▸ hδw) hu he
  let ξ i := (f lam)^[n i] (z i)
  let p i := (f lam)^[n i - 1] (z i)
  let a i := (ξ i - w) / (e i : ℂ)
  let s i := (truncatedInverseRadius lam (n i) (z i)).toReal
  have hdist (i : ℕ) : dist (ξ i) w < e i ^ 2 := by simpa [hw] using (hMark i).2.1
  have heC (i : ℕ) : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he i).ne'
  have haEq (i : ℕ) : w + (e i : ℂ) * a i = ξ i := by
    dsimp [a]
    rw [mul_div_cancel₀ _ (heC i), add_sub_cancel]
  have he2 : Tendsto (fun i => e i ^ 2) atTop (𝓝 0) := by simpa using heLim.pow 2
  have hξLim : Tendsto ξ atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hdist i).le) he2
  have hpLim : Tendsto p atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hMark i).2.2.2.le) he2
  have hSLim : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun i => (hMark i).2.2.1.le) he2
  have ha : Tendsto a atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) heLim
    dsimp [a]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (he i).le, div_le_iff₀ (he i)]
    simpa [dist_eq_norm, pow_two] using (hdist i).le
  obtain ⟨T, hT, hTΓ⟩ := Metric.mem_nhds_iff.mp (hΓ.2.2.1.isOpen_compl.mem_nhds hwΓ)
  have hball : ∀ᶠ i in atTop, ball (ξ i) (T / 2) ⊆ Γᶜ := by
    filter_upwards [Metric.tendsto_nhds.mp hξLim (T / 2) (by positivity)] with i hi x hx
    apply hTΓ
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x (ξ i) w]
  have hWidth : Tendsto (fun i =>
      Specs.YeChenExp.CWidthDef.additiveWidth lam Γ (z i) (n i) 0 0 / e i) atTop atTop := by
    have hInv : Tendsto (fun i => (e i)⁻¹) atTop atTop :=
      (tendsto_nhdsWithin_iff.mpr ⟨heLim, Eventually.of_forall he⟩).inv_tendsto_nhdsGT_zero
    apply tendsto_atTop_mono' atTop _ (hInv.const_mul_atTop (show 0 < T / 2 by positivity))
    exact hball.mono fun i hi => by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (additiveWidth_zero_ge hΓ (by positivity) hi)
        (inv_nonneg.mpr (he i).le)
  have hSeg : ∀ᶠ i in atTop, AwaySegment lam Γ δ (z i) (n i) ∧ 0 < e i ∧ e i ≤ 1 :=
    hball.mono fun i hi => ⟨⟨hi (mem_ball_self (by positivity : 0 < T / 2)), hAway i⟩, he i, he1 i⟩
  have hSb : ∀ᶠ i in atTop, s i ≤ 1 * e i := Eventually.of_forall fun i => by
    have hle := mul_le_mul_of_nonneg_right (he1 i) (he i).le
    exact (hMark i).2.2.1.le.trans (by simpa [pow_two, one_mul] using hle)
  obtain ⟨R, hR, hret⟩ := hreturn lam Γ δ 1 hΓ hΓa hJulia hδ zero_lt_one
  obtain ⟨d, h, hb, _, hF, hG⟩ := hret z n e hSeg hWidth (Or.inr ⟨hSLim, hSb⟩)
  let G i v := (h i ((e i : ℂ) * (v - a i)) - w) / (e i : ℂ)
  have hGShift (i : ℕ) (v : ℂ) :
      (h i ((e i : ℂ) * (v - a i)) - ξ i) / (e i : ℂ) + a i = G i v := by
    dsimp [G, a]
    ring
  have hFShift (i : ℕ) (v : ℂ) :
      (((f lam)^[d i] (ξ i + (e i : ℂ) * (v - a i)) - ξ i) / (e i : ℂ)) + a i =
        returnInChart lam w (e i) (d i) v := by
    have heq : ξ i + (e i : ℂ) * (v - a i) = w + (e i : ℂ) * v := by rw [← haEq i]; ring
    rw [heq]
    dsimp [returnInChart, a]
    ring
  refine ⟨R / 2, d, G, a, by positivity, ha, ?_, ?_, ?_, ?_⟩
  · apply (recenter_locally_uniform hR ha hG).congr
    exact fun i v _ => hGShift i v
  · apply (recenter_locally_uniform hR ha hF).congr
    exact fun i v _ => hFShift i v
  · have hA : ∀ᶠ i in atTop, ‖a i‖ < R / 4 :=
      ha.norm.eventually_lt_const (by simpa using (show (0 : ℝ) < R / 4 by positivity))
    filter_upwards [hb, hA] with i hi hai
    have hDom (v : ℂ) (hv : v ∈ ball 0 (R / 2)) :
        (e i : ℂ) * (v - a i) ∈ ball 0 (R * e i) := by
      have hV : ‖v‖ < R / 2 := by simpa using hv
      have hSub : ‖v - a i‖ < R := by linarith [norm_sub_le v (a i)]
      simpa [norm_mul, Real.norm_of_nonneg (he i).le, mul_comm] using
        mul_lt_mul_of_pos_left hSub (he i)
    have hChart (v : ℂ) : w + (e i : ℂ) * G i v =
        h i ((e i : ℂ) * (v - a i)) := by
      dsimp [G]
      rw [mul_div_cancel₀ _ (heC i), add_sub_cancel]
    refine ⟨by omega, ?_, ?_⟩
    · intro v hv
      have hRight := hi.2.2.2.2.2.2 (hDom v hv)
      change (f lam)^[d i] (h i ((e i : ℂ) * (v - a i))) =
        ξ i + (e i : ℂ) * (v - a i) at hRight
      change returnInChart lam w (e i) (d i) (G i v) = v
      rw [returnInChart, hChart, hRight, ← haEq i]
      field_simp [heC i]
      ring
    · intro v hv
      exact (((hi.2.2.2.2.1.1.2 _ (hDom v hv)).comp v
        ((differentiableAt_id.sub_const (a i)).const_mul (e i))).sub_const w).div_const (e i)
  · apply hpLim.congr'
    filter_upwards [hb] with i hi
    have hChart : w + (e i : ℂ) * G i (a i) = h i 0 := by
      simp only [G, sub_self, mul_zero]
      rw [mul_div_cancel₀ _ (heC i), add_sub_cancel]
    rw [hChart, hi.2.2.2.1]
    change p i = (f lam)^[d i - 1] ((f lam)^[n i - d i] (z i))
    rw [← iterate_add_apply]
    have hIdx : d i - 1 + (n i - d i) = n i - 1 := by omega
    rw [hIdx]

/-- The return estimate on segments bounded away from zero yields injectivity
on the endpoint set by applying it to histories of both predecessors. -/
theorem endpointLimitSet_injOn_of_awayWidthReturn (hreturn : awayWidthReturn_type) :
    endpointLimitSet_injOn_type := by
  intro lam c hlam hJ _ hc _ u hu v hv heq
  let w := f lam u
  have hw : w ≠ 0 := f_ne_zero hlam u
  have hJulia : 0 ∈ Specs.YeChenExp.Julia.J lam := hJ.symm ▸ mem_univ _
  let δ := min c ‖w‖ / 2
  have hδ : 0 < δ := half_pos (lt_min hc (norm_pos_iff.mpr hw))
  have hδc : δ < c := (half_lt_self (lt_min hc (norm_pos_iff.mpr hw))).trans_le (min_le_left _ _)
  have hδw : δ < ‖w‖ := (half_lt_self (lt_min hc (norm_pos_iff.mpr hw))).trans_le (min_le_right _ _)
  obtain ⟨k₁, k₂, _, _, habove, _, k, hk, hΓ, hΓa, _⟩ :=
    two_bands hlam {w} (isCompact_singleton (x := w))
  let Γ := highBandBoundary lam k
  have hwΓ : w ∉ Γ := by
    intro hwin
    have hband : w ∈ Specs.YeChenExp.HighFixed.highFixedBand k := by
      change w ∈ (⋂ j : ℕ, (Specs.YeChenExp.HighFixed.highFixedBranch lam k)^[j] ''
        Specs.YeChenExp.HighFixed.highFixedBand k) at hwin
      simpa using (mem_iInter.mp hwin 0)
    have hwBands : w ∈ Specs.YeChenExp.HighFixed.highFixedBand k₁ ∪
        Specs.YeChenExp.HighFixed.highFixedBand k₂ := by
      rcases mem_insert_iff.mp hk with rfl | hk
      · exact Or.inl hband
      · rcases mem_singleton_iff.mp hk with rfl
        exact Or.inr hband
    exact (lt_irrefl w.im) (habove w (mem_singleton w) w hwBands)
  let e (i : ℕ) := (1 : ℝ) / ((i : ℝ) + 1)
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have he1 (i : ℕ) : e i ≤ 1 := by
    dsimp [e]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by positivity)
  have heLim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have heCLim : Tendsto (fun i => (e i : ℂ)) atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ e) atTop (𝓝 (Complex.ofReal 0))
    exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp heLim
  have heC (i : ℕ) : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he i).ne'
  obtain ⟨r, d, G, a, hr, ha, hG, hd, hInvG, hmarkG⟩ :=
    marked_return_of_appended_segments hreturn (rfl : w = f lam u) hJulia hΓ hΓa hwΓ
      hδ hδc hδw hu he he1 heLim
  obtain ⟨R, D, H, b, hR, hb, hH, hD, hInvH, hmarkH⟩ :=
    marked_return_of_appended_segments hreturn heq hJulia hΓ hΓa hwΓ
      hδ hδc hδw hv he he1 heLim
  have hleft : ball (0 : ℂ) (min r R) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hright : ball (0 : ℂ) (min r R) ⊆ ball 0 R := ball_subset_ball (min_le_right _ _)
  exact eq_of_marked_small_scale_returns hw heC heCLim (lt_min hr hR)
    (hG.mono hleft) (hH.mono hright) (hd.mono hleft) (hD.mono hright)
    (hInvG.mono fun i hi => ⟨hi.1, fun _ hz => hi.2.1 (hleft hz), fun z hz => hi.2.2 z (hleft hz)⟩)
    (hInvH.mono fun i hi => ⟨hi.1, fun _ hz => hi.2.1 (hright hz), fun z hz => hi.2.2 z (hright hz)⟩)
    ha hb hmarkG hmarkH

/-- The segment return estimate and compactness give the bounded injectivity
neighborhood from the injectivity stage of Section 7. -/
theorem endpointLimitSet_injective_neighborhood_of_awayWidthReturn
    (hCompact : endpointLimitSet_compact_type) (hreturn : awayWidthReturn_type) :
    endpointLimitSet_injective_neighborhood_type :=
  endpointLimitSet_injective_neighborhood_of_injOn hCompact
    (endpointLimitSet_injOn_of_awayWidthReturn hreturn)

/-- The two marked returns determine the same predecessor in the endpoint set. -/
theorem endpointLimitSet_injOn_conditional : endpointLimitSet_injOn_type :=
  endpointLimitSet_injOn_of_awayWidthReturn awayWidthReturn

/-- Compactness extends endpoint-set injectivity to a bounded open neighborhood. -/
theorem endpointLimitSet_injective_neighborhood_conditional
    (hCompact : endpointLimitSet_compact_type) :
    endpointLimitSet_injective_neighborhood_type :=
  endpointLimitSet_injective_neighborhood_of_injOn hCompact endpointLimitSet_injOn_conditional

end YeChenExp

theorem _root_.«YeChenExp».«endpointLimitSet_injOn» : _root_.«Specs».«YeChenExp».«MEndpointInjective».«endpointLimitSet_injOn_type» :=
  @_root_.«YeChenExp».«endpointLimitSet_injOn_conditional»
theorem _root_.«YeChenExp».«endpointLimitSet_injective_neighborhood» : _root_.«Specs».«YeChenExp».«MEndpointInjective».«endpointLimitSet_injective_neighborhood_type» :=
  @_root_.«YeChenExp».«endpointLimitSet_injective_neighborhood_conditional» (@_root_.«YeChenExp».«endpointLimitSet_compact»)
