import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointReturns
import Mathlib.Dynamics.PeriodicPts.Defs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusStep
import Mathlib.Analysis.Complex.LocallyUniformLimit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAwayWidth
noncomputable section

open Filter Function Set
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.MEndpointReturns

private theorem modulus_le_mark (lam : ℂ) (z : ℕ → ℂ) (n : ℕ → ℕ)
    {k j : ℕ} (hj : j ≤ n k) :
    segmentModulus lam z n k ≤ ‖(Exp.f lam)^[j] (z k)‖ :=
  Finset.inf'_le _ (Finset.mem_Iic.mpr hj)

private theorem le_modulus {lam : ℂ} {z : ℕ → ℂ} {n : ℕ → ℕ}
    {k : ℕ} {a : ℝ} (h : ∀ j ≤ n k, a ≤ ‖(Exp.f lam)^[j] (z k)‖) :
    a ≤ segmentModulus lam z n k :=
  Finset.le_inf' Finset.nonempty_Iic _ (fun j hj => h j (Finset.mem_Iic.mp hj))

private theorem radius_ne_top (lam : ℂ) (n : ℕ) (z : ℂ) :
    MInverseRadius.truncatedInverseRadius lam n z ≠ ∞ :=
  ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)

private theorem eventually_modulus_gt {l : Filter ℕ} {lam : ℂ} {z : ℕ → ℂ} {n : ℕ → ℕ}
    {a c : ℝ} (ha : a < c) (hc : c ≤ liminf (segmentModulus lam z n) l)
    : ∀ᶠ k in l, a < segmentModulus lam z n k := by
  apply eventually_lt_of_lt_liminf (ha.trans_le hc) (hu := ?_)
  refine ⟨0, ?_⟩
  change ∀ᶠ k : ℕ in l, 0 ≤ segmentModulus lam z n k
  apply Eventually.of_forall
  intro k
  exact le_modulus (lam := lam) (z := z) (n := n) (k := k) (fun _ _ => norm_nonneg _)

private theorem modulus_liminf_ge {l : Filter ℕ} [NeBot l] {lam : ℂ} {z : ℕ → ℂ} {n : ℕ → ℕ} {c : ℝ}
    (h : ∀ a < c, ∀ᶠ k in l, ∀ j ≤ n k, a ≤ ‖(Exp.f lam)^[j] (z k)‖)
    {w : ℂ} (hw : Tendsto (fun k => (Exp.f lam)^[n k] (z k)) l (𝓝 w)) :
    c ≤ liminf (segmentModulus lam z n) l := by
  apply (le_liminf_iff' ?_ ?_).2
  · intro a ha
    exact (h a ha).mono fun _ hk => le_modulus hk
  · apply isCoboundedUnder_ge_of_eventually_le l (x := ‖w‖ + 1)
    change ∀ᶠ k : ℕ in l, segmentModulus lam z n k ≤ ‖w‖ + 1
    filter_upwards [(tendsto_order.1 hw.norm).2 _ (lt_add_one ‖w‖)] with k hk
    exact (modulus_le_mark lam z n le_rfl).trans hk.le
  · refine ⟨0, ?_⟩
    change ∀ᶠ k : ℕ in l, 0 ≤ segmentModulus lam z n k
    exact Eventually.of_forall fun k => le_modulus (fun _ _ => norm_nonneg _)

private theorem endpoint_norm_ge {lam : ℂ} {c : ℝ} {w : ℂ}
    (hw : w ∈ MEndpoint.endpointLimitSet lam c) : c ≤ ‖w‖ := by
  obtain ⟨z, n, _, hmin, _, hlim⟩ := hw
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ge_of_tendsto hlim.norm ?_
  filter_upwards [eventually_modulus_gt ha hmin] with k hk
  exact hk.le.trans (modulus_le_mark lam z n le_rfl)

private theorem exists_approximation {lam : ℂ} {c : ℝ} {w : ℂ}
    (hw : w ∈ MEndpoint.endpointLimitSet lam c) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (z : ℂ) (n : ℕ), N ≤ n ∧ (∀ j ≤ n, c - ε ≤ ‖(Exp.f lam)^[j] z‖) ∧
      (MInverseRadius.truncatedInverseRadius lam n z).toReal < ε ∧ dist ((Exp.f lam)^[n] z) w < ε := by
  obtain ⟨z, n, hn, hmin, hs, hlim⟩ := hw
  have hs' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  simp only [ENNReal.toReal_zero, Function.comp_def] at hs'
  have hev : ∀ᶠ k in atTop, N ≤ n k ∧ c - ε < segmentModulus lam z n k ∧
      (MInverseRadius.truncatedInverseRadius lam (n k) (z k)).toReal < ε ∧
      dist ((Exp.f lam)^[n k] (z k)) w < ε := by
    filter_upwards [tendsto_atTop.1 hn N, eventually_modulus_gt (sub_lt_self c he) hmin,
      (tendsto_order.1 hs').2 ε he, Metric.tendsto_atTop.1 hlim ε he |> eventually_atTop.2] with
      k hn' hmin' hs'' hd
    exact ⟨hn', hmin', hs'', hd⟩
  obtain ⟨k, hnk, hmk, hsk, hdk⟩ := hev.exists
  exact ⟨z k, n k, hnk, (fun _ hj => hmk.le.trans (modulus_le_mark lam z n hj)), hsk, hdk⟩

private def tolerance (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

private theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem endpointLimitSet_closed_conditional : endpointLimitSet_closed_type := by
  intro lam c _ _ _
  refine ⟨?_, ?_⟩
  · apply IsSeqClosed.isClosed
    intro x w hw hwlim
    choose z n hn hm hs hd using fun k =>
      exists_approximation (hw k) k (tolerance_pos k)
    have hξ : Tendsto (fun k => (Exp.f lam)^[n k] (z k)) atTop (𝓝 w) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      have htol := (tendsto_order.1 tolerance_tendsto).2 (ε / 2) (by linarith)
      have hw' := eventually_atTop.2 (Metric.tendsto_atTop.1 hwlim (ε / 2) (by linarith))
      exact eventually_atTop.1 (by
        filter_upwards [htol, hw'] with k hk hk'
        exact (dist_triangle _ _ _).trans_lt (by linarith [hd k]))
    refine ⟨z, n, tendsto_atTop.2 (fun N => eventually_atTop.2 ⟨N, fun k hk => hk.trans (hn k)⟩),
      modulus_liminf_ge ?_ hξ, ?_, hξ⟩
    · intro a ha
      filter_upwards [(tendsto_order.1 tolerance_tendsto).2 (c - a) (sub_pos.mpr ha)] with k hk j hj
      exact (by linarith : a ≤ c - tolerance k).trans (hm k j hj)
    · apply (ENNReal.tendsto_toReal_zero_iff (fun k => radius_ne_top lam (n k) (z k))).mp
      apply tendsto_order.2
      refine ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le ENNReal.toReal_nonneg, ?_⟩
      intro a ha
      exact ((tendsto_order.1 tolerance_tendsto).2 a ha).mono fun k hk => (hs k).trans hk
  · intro w hw
    change ¬ dist w 0 < c
    simpa only [dist_zero_right, not_lt] using endpoint_norm_ge hw

private theorem exists_scaled_segments {l : Filter ℕ} [NeBot l] (hl : l ≤ atTop)
    {lam : ℂ} {c : ℝ} {w : ℂ}
    (hw : w ∈ MEndpoint.endpointLimitSet lam c) {e : ℕ → ℝ} (he : ∀ k, 0 < e k)
    (helim : Tendsto e l (𝓝 0)) :
    ∃ (z : ℕ → ℂ) (n : ℕ → ℕ),
      let ξ := fun k => (Exp.f lam)^[n k] (z k)
      let s := fun k => (MInverseRadius.truncatedInverseRadius lam (n k) (z k)).toReal
      Tendsto n l atTop ∧ c ≤ liminf (segmentModulus lam z n) l ∧
      Tendsto ξ l (𝓝 w) ∧ Tendsto s l (𝓝 0) ∧
      Tendsto (fun k => (ξ k - w) / (e k : ℂ)) l (𝓝 0) ∧
      Tendsto (fun k => s k / e k) l (𝓝 0) := by
  have htol := tolerance_tendsto.mono_left hl
  let ε := fun k => e k * tolerance k
  have hε : Tendsto ε l (𝓝 0) := by simpa [ε] using helim.mul htol
  -- Membership supplies a segment at each individual tolerance and length cutoff.
  choose z n hn hm hs hd using fun k =>
    exists_approximation hw k (mul_pos (he k) (tolerance_pos k))
  have hξ : Tendsto (fun k => (Exp.f lam)^[n k] (z k)) l (𝓝 w) := by
    apply Metric.tendsto_nhds.2
    intro a ha
    exact ((tendsto_order.1 hε).2 a ha).mono fun k hk => (hd k).trans hk
  refine ⟨z, n, ?_, modulus_liminf_ge ?_ hξ, hξ, ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro N
    exact ((eventually_ge_atTop N).filter_mono hl).mono fun k hk => hk.trans (hn k)
  · intro a ha
    filter_upwards [(tendsto_order.1 hε).2 (c - a) (sub_pos.mpr ha)] with k hk j hj
    exact (by linarith : a ≤ c - ε k).trans (hm k j hj)
  · apply tendsto_order.2
    refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg, ?_⟩
    intro a ha
    exact ((tendsto_order.1 hε).2 a ha).mono fun k hk => (hs k).trans hk
  · apply Metric.tendsto_nhds.2
    intro a ha
    filter_upwards [(tendsto_order.1 htol).2 a ha] with k hk
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg (he k).le]
    apply lt_trans _ hk
    rw [div_lt_iff₀ (he k), ← dist_eq_norm]
    simpa [mul_comm] using hd k
  · apply tendsto_order.2
    refine ⟨fun a ha => Eventually.of_forall fun k =>
      ha.trans_le (div_nonneg ENNReal.toReal_nonneg (he k).le), ?_⟩
    intro a ha
    filter_upwards [(tendsto_order.1 htol).2 a ha] with k hk
    apply lt_trans _ hk
    rw [div_lt_iff₀ (he k)]
    simpa [mul_comm] using hs k

private theorem cut_above_point {lam : ℂ} (hlam : lam ≠ 0) (w : ℂ) :
    ∃ Γ, CPuzzleDef.PuzzleBoundary lam Γ ∧ CPuzzleDef.CentralOrbitAvoids lam Γ ∧ w ∉ Γ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, habove, _, k, hk, hΓ, ha, _⟩ :=
    two_bands hlam ({w} : Set ℂ) isCompact_singleton
  -- The cut supplied by the two-band theorem lies in its defining band.
  refine ⟨Specs.YeChenExp.TwoBands.highBandBoundary lam k, hΓ, ha, ?_⟩
  intro hw
  have hband : w ∈ Specs.YeChenExp.HighFixed.highFixedBand k := by
    have := Set.mem_iInter.mp hw 0
    simpa using this
  have hu : w ∈ Specs.YeChenExp.HighFixed.highFixedBand k₁ ∪ Specs.YeChenExp.HighFixed.highFixedBand k₂ := by
    rcases Set.mem_insert_iff.mp hk with h | h
    · exact Or.inl (h ▸ hband)
    · exact Or.inr (Set.mem_singleton_iff.mp h ▸ hband)
  exact (lt_irrefl _ (habove w (by simp) w hu))

private theorem initial_width_lower {lam : ℂ} {Γ : Set ℂ} {w : ℂ}
    (hΓ : CPuzzleDef.PuzzleBoundary lam Γ) (hw : w ∉ Γ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ ξ in 𝓝 w, ∀ (z : ℂ) (n : ℕ), (Exp.f lam)^[n] z = ξ →
      a ≤ CWidthDef.additiveWidth lam Γ z n 0 0 := by
  have hU : IsOpen Γᶜ := hΓ.2.2.1.isOpen_compl
  have hwU : w ∈ Γᶜ := hw
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.1 hU w hwU
  refine ⟨b / 2, by linarith, ?_⟩
  filter_upwards [Metric.ball_mem_nhds w (show 0 < b / 2 by linarith)] with ξ hξ z n hzn
  have hsub : Metric.ball ξ (b / 2) ⊆ Γᶜ := by
    intro u hu
    apply hball
    exact (dist_triangle u ξ w).trans_lt (by
      have h₁ := Metric.mem_ball.mp hu
      have h₂ := Metric.mem_ball.mp hξ
      linarith)
  have hmem : ξ ∈ Metric.ball ξ (b / 2) := Metric.mem_ball_self (by linarith)
  have hdef : CPuzzleDef.PuzzlePieceDefined lam Γ 0 ξ := by
    have := hsub hmem
    simpa [CPuzzleDef.PuzzlePieceDefined, CPuzzleDef.puzzleBoundaryAt] using this
  let U := CPuzzleDef.puzzlePiece lam Γ 0 ξ
  have hballU : Metric.ball ξ (b / 2) ⊆ U := by
    apply IsPreconnected.subset_connectedComponentIn ?_ hmem hsub
    exact (convex_ball ξ _).isPreconnected
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain (c := lam) (Γ := Γ) (n := 0) (z := ξ) hΓ hdef
  have hlower := (conformalRadius_boundary_bounds (U := U) (x := ξ)
    hdom.2.1 hsc hproper (hballU hmem)).1
  have hinf : b / 2 ≤ Metric.infDist ξ (frontier U) := by
    apply (Metric.le_infDist (nonempty_frontier_iff.mpr ⟨hdom.1, hproper⟩)).2
    intro u hu
    by_contra! hdist
    have hu' := hballU (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    exact hu.2 (hdom.2.1.interior_eq.symm ▸ hu')
  simpa [U, CWidthDef.additiveWidth, CHeightDef.lagRadius, CPuzzleDef.lagPiece,
    CPuzzleDef.lagPoint, hzn] using hinf.trans hlower

private theorem recenter_limit {l : Filter ℕ} {F : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : TendstoLocallyUniformlyOn F id l (Base.disk 0 R))
    (ha : Tendsto a l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun k v => F k (v + a k) - a k)
      id l (Base.disk 0 (R / 2)) := by
  have hK : Metric.closedBall (0 : ℂ) (3 * R / 4) ⊆ Base.disk 0 R :=
    Metric.closedBall_subset_ball (by linarith)
  have hUnif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) (3 * R / 4))).mp (hF.mono hK)
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUnif) ε hε,
    (tendsto_order.1 ha.norm).2 (R / 4) (by simpa using (show 0 < R / 4 by linarith))]
    with k hk hka v hv
  have hnorm : ‖v‖ < R / 2 := by
    change dist v 0 < R / 2 at hv
    rwa [dist_zero_right] at hv
  have hmem : v + a k ∈ Metric.closedBall (0 : ℂ) (3 * R / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith)
  simpa only [id, dist_eq_norm, sub_sub_eq_add_sub] using hk _ hmem

private theorem scaled_displacement_tendsto {l : Filter ℕ} {y : ℕ → ℂ} {w : ℂ} {e : ℕ → ℝ}
    (he : ∀ k, 0 < e k) (helim : Tendsto e l (𝓝 0))
    (hy : Tendsto (fun k => (y k - w) / (e k : ℂ)) l (𝓝 0)) :
    Tendsto y l (𝓝 w) := by
  have hcast : Tendsto (fun k => (e k : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp helim
  have h := (hy.mul hcast).add (tendsto_const_nhds (x := w))
  simpa [div_mul_cancel₀, fun k => Complex.ofReal_ne_zero.mpr (he k).ne'] using h

private theorem return_times_aperiodic {l : Filter ℕ} [NeBot l] {lam w : ℂ} {d : ℕ → ℕ}
    (hrep : ∀ p w, Exp.PeriodicPoint lam p w → Exp.Repelling lam p w)
    (hd : ∀ᶠ k in l, 1 ≤ d k)
    (hf : Tendsto (fun k => (Exp.f lam)^[d k] w) l (𝓝 w))
    (hm : Tendsto (fun k => deriv ((Exp.f lam)^[d k]) w) l (𝓝 1)) :
    (∀ p, ¬ Exp.PeriodicPoint lam p w) ∧ Tendsto d l atTop := by
  have avoid : ∀ (S : Finset ℕ), ∀ᶠ k in l, ∀ j ∈ S,
      (Exp.f lam)^[j] w ≠ w → (Exp.f lam)^[d k] w ≠ (Exp.f lam)^[j] w := by
    intro S
    apply S.eventually_all.mpr
    intro j _
    by_cases hj : (Exp.f lam)^[j] w = w
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · exact (hf.eventually_ne (Ne.symm hj)).mono fun _ hk _ => hk
  have haper : ∀ p, ¬ Exp.PeriodicPoint lam p w := by
    intro p hp
    let q := minimalPeriod (Exp.f lam) w
    have hp' : IsPeriodicPt (Exp.f lam) p w := hp.2
    have hq : 0 < q := hp'.minimalPeriod_pos hp.1
    have hqw : IsPeriodicPt (Exp.f lam) q w := isPeriodicPt_minimalPeriod _ _
    have hA : 1 < ‖deriv ((Exp.f lam)^[q]) w‖ := (hrep q w ⟨hq, hqw⟩).2
    have hgood : ∀ᶠ k in l, ‖deriv ((Exp.f lam)^[d k]) w‖ < ‖deriv ((Exp.f lam)^[q]) w‖ :=
      (tendsto_order.1 (by simpa using hm.norm : Tendsto _ l (𝓝 (1 : ℝ)))).2 _ hA
    obtain ⟨k, hk, hav, hm'⟩ := (hd.and ((avoid (Finset.range q)).and hgood)).exists
    have hfix : IsPeriodicPt (Exp.f lam) (d k) w := by
      have heq : (Exp.f lam)^[d k % q] w = (Exp.f lam)^[d k] w := iterate_mod_minimalPeriod_eq
      have h := hav (d k % q) (Finset.mem_range.mpr (Nat.mod_lt _ hq))
      change (Exp.f lam)^[d k] w = w
      by_contra hne
      exact h (heq.trans_ne hne) heq.symm
    obtain ⟨j, hj⟩ := hfix.minimalPeriod_dvd
    change d k = q * j at hj
    have hjpos : j ≠ 0 := by
      intro heq
      rw [heq, mul_zero] at hj
      omega
    have hbase : HasDerivAt ((Exp.f lam)^[q]) (deriv ((Exp.f lam)^[q]) w) w :=
      (hasDerivAt_iterate lam q w).differentiableAt.hasDerivAt
    have hderiv := (HasDerivAt.iterate (𝕜 := ℂ) (x := w) hbase
      (show (Exp.f lam)^[q] w = w from hqw) j).deriv
    rw [hj, iterate_mul, hderiv, norm_pow] at hm'
    exact (not_lt_of_ge (le_self_pow₀ hA.le hjpos)) hm'
  refine ⟨haper, tendsto_atTop.2 fun N => ?_⟩
  filter_upwards [hd, avoid (Finset.range N)] with k hk hav
  by_contra! hlt
  exact hav (d k) (Finset.mem_range.mpr hlt) (fun h => haper (d k) ⟨hk, h⟩) rfl

theorem endpointLimitSet_returns_conditional
    (awayReturn : MAwayWidth.awayWidthReturnAlong_type) : endpointLimitSet_returns_type := by
  intro lam c hlam hJ hrep hc _ w hw
  obtain ⟨Γ, hΓ, ha, hwΓ⟩ := cut_above_point hlam w
  have hc2 : 0 < c / 2 := by positivity
  have hzero : 0 ∈ Julia.J lam := by rw [hJ]; exact mem_univ _
  obtain ⟨R, hR, hreturn⟩ := awayReturn lam Γ (c / 2) 1 hΓ ha hzero hc2 zero_lt_one
  refine ⟨Γ, R, R / 2, hΓ, ha, hwΓ, by linarith, by linarith, ?_⟩
  intro l _ hl e he helim
  obtain ⟨z, n, hn, hmin, hξ, hs, hshift, hsmall⟩ := exists_scaled_segments hl hw he helim
  let ξ := fun k => (Exp.f lam)^[n k] (z k)
  have hout : ∀ᶠ k in l, ξ k ∉ Γ :=
    hξ.eventually (hΓ.2.2.1.isOpen_compl.mem_nhds hwΓ)
  have hseg : ∀ᶠ k in l, MAwayWidth.AwaySegment lam Γ (c / 2) (z k) (n k) ∧
      0 < e k ∧ e k ≤ 1 := by
    filter_upwards [hout, eventually_modulus_gt (show c / 2 < c by linarith) hmin,
      (tendsto_order.1 helim).2 1 zero_lt_one] with k hk hm he1
    exact ⟨⟨hk, fun j hj => hm.le.trans (modulus_le_mark lam z n hj)⟩, he k, he1.le⟩
  obtain ⟨b, hb, hlower⟩ := initial_width_lower hΓ hwΓ
  have hW : Tendsto (fun k => CWidthDef.additiveWidth lam Γ (z k) (n k) 0 0 / e k)
      l atTop := by
    apply tendsto_atTop.2
    intro B
    have hBe : Tendsto (fun k => B * e k) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul helim
    filter_upwards [hξ.eventually hlower, (tendsto_order.1 hBe).2 b hb] with k hk hbk
    exact (le_div_iff₀ (he k)).2 (hbk.le.trans (hk (z k) (n k) rfl))
  have hsle : ∀ᶠ k in l, (MInverseRadius.truncatedInverseRadius lam (n k) (z k)).toReal ≤ 1 * e k := by
    filter_upwards [(tendsto_order.1 hsmall).2 1 zero_lt_one] with k hk
    simpa only [one_mul] using ((div_lt_iff₀ (he k)).mp hk).le
  obtain ⟨d, h, hd, hdn, hf, hh⟩ := hreturn l hl z n e hseg hW (Or.inr ⟨hs, hsle⟩)
  let a := fun k => (w - ξ k) / (e k : ℂ)
  have ha0 : Tendsto a l (𝓝 0) := by
    simpa only [a, ξ, neg_zero, ← neg_div, neg_sub] using hshift.neg
  have ec (k : ℕ) : (e k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he k).ne'
  have hmul (k : ℕ) : (e k : ℂ) * a k = w - ξ k := by
    dsimp only [a]
    rw [← mul_div_assoc, mul_comm (e k : ℂ), mul_div_cancel_right₀ _ (ec k)]
  have hdiv (k : ℕ) (u : ℂ) : (u - ξ k) / (e k : ℂ) - a k = (u - w) / (e k : ℂ) := by
    dsimp only [a]
    rw [← sub_div]
    congr 1
    ring
  have hf' : TendstoLocallyUniformlyOn
      (fun k v => ((Exp.f lam)^[d k] (w + (e k : ℂ) * v) - w) / (e k : ℂ))
      id l (Base.disk 0 (R / 2)) := by
    apply (recenter_limit hR hf ha0).congr
    intro k v _
    change ((Exp.f lam)^[d k] (ξ k + (e k : ℂ) * (v + a k)) - ξ k) / (e k : ℂ) - a k = _
    rw [mul_add, hmul, hdiv]
    congr 3
    ring
  have hh' : TendstoLocallyUniformlyOn
      (fun k v => (h k (w - ξ k + (e k : ℂ) * v) - w) / (e k : ℂ))
      id l (Base.disk 0 (R / 2)) := by
    apply (recenter_limit hR hh ha0).congr
    intro k v _
    change (h k ((e k : ℂ) * (v + a k)) - ξ k) / (e k : ℂ) - a k = _
    rw [mul_add, hmul, hdiv, add_comm ((e k : ℂ) * v)]
  have hmem : (0 : ℂ) ∈ Base.disk 0 (R / 2) := Metric.mem_ball_self (by linarith)
  have hdispl : Tendsto (fun k => ((Exp.f lam)^[d k] w - w) / (e k : ℂ)) l (𝓝 0) := by
    simpa using hf'.tendsto_at hmem
  have hFhol (k : ℕ) (v : ℂ) : HasDerivAt
      (fun v => ((Exp.f lam)^[d k] (w + (e k : ℂ) * v) - w) / (e k : ℂ))
      (deriv ((Exp.f lam)^[d k]) (w + (e k : ℂ) * v)) v := by
    have hlin := (hasDerivAt_const_mul (x := v) (e k : ℂ)).const_add w
    have hbase : DifferentiableAt ℂ ((Exp.f lam)^[d k]) (w + (e k : ℂ) * v) :=
      (hasDerivAt_iterate lam (d k) (w + (e k : ℂ) * v)).differentiableAt
    have hcomp := hbase.hasDerivAt.comp v hlin
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ (ec k)] using
      (hcomp.sub_const w).div_const (e k : ℂ)
  have hderiv : Tendsto (fun k => deriv ((Exp.f lam)^[d k]) w) l (𝓝 1) := by
    have h := hf'.deriv (Eventually.of_forall fun k v _ =>
      (hFhol k v).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
    simpa only [Function.comp_def, (hasDerivAt_id (x := (0 : ℂ))).deriv,
      (hFhol _ _).deriv, mul_zero, add_zero] using h.tendsto_at hmem
  have hprev : Tendsto (fun k => (Exp.f lam)^[n k - d k] (z k)) l (𝓝 w) := by
    apply scaled_displacement_tendsto he helim
    have hR0 : (0 : ℂ) ∈ Base.disk 0 R := Metric.mem_ball_self hR
    have ht := (hh.tendsto_at hR0).add hshift
    apply (show Tendsto _ l (𝓝 (0 : ℂ)) from by simpa only [id, zero_add] using ht).congr'
    filter_upwards [hd] with k hk
    simp only [mul_zero, hk.2.2.2.1, ← add_div, sub_add_sub_cancel]
  have hpos := hd.mono fun _ hk => hk.1
  have htimes := (return_times_aperiodic hrep hpos
    (scaled_displacement_tendsto he helim hdispl) hderiv).2
  refine ⟨z, n, d, h, hn, hmin, hshift, hsmall, ?_, hdn, hf', hh', hdispl, hderiv, hprev, htimes⟩
  filter_upwards [hout, hd] with k hk hdk
  exact ⟨hk, hdk⟩

theorem endpointLimitSet_forward_conditional
    (awayReturn : MAwayWidth.awayWidthReturnAlong_type) : endpointLimitSet_forward_type := by
  intro lam c hlam hJ hrep hc hc' w hw
  obtain ⟨Γ, R, r, _, _, _, _, _, h⟩ :=
    endpointLimitSet_returns_conditional awayReturn lam c hlam hJ hrep hc hc' w hw
  obtain ⟨z, n, d, g, hn, hmin, hshift, hsmall, hd, _, _, _, _, _, hprev, _⟩ :=
    h atTop le_rfl tolerance tolerance_pos tolerance_tendsto
  have hξ : Tendsto (fun k => (Exp.f lam)^[n k] (z k)) atTop (𝓝 w) :=
    scaled_displacement_tendsto tolerance_pos tolerance_tendsto hshift
  have hfcont : Continuous (Exp.f lam) := continuous_const.mul Complex.continuous_exp
  have hnext : Tendsto (fun k => (Exp.f lam)^[n k + 1] (z k)) atTop (𝓝 (Exp.f lam w)) := by
    simpa only [Function.comp_def, iterate_succ_apply'] using hfcont.continuousAt.tendsto.comp hξ
  have hprev' : Tendsto (fun k => (Exp.f lam)^[n k - d k + 1] (z k)) atTop (𝓝 (Exp.f lam w)) := by
    simpa only [Function.comp_def, iterate_succ_apply'] using hfcont.continuousAt.tendsto.comp hprev
  have hnorm : c ≤ ‖Exp.f lam w‖ := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ge_of_tendsto hprev'.norm ?_
    filter_upwards [eventually_modulus_gt ha hmin, hd] with k hmk hdk
    exact hmk.le.trans (modulus_le_mark lam z n (by omega : n k - d k + 1 ≤ n k))
  have hs : Tendsto (fun k => MInverseRadius.truncatedInverseRadius lam (n k) (z k)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun k => radius_ne_top lam (n k) (z k))).mp
    simpa only [div_mul_cancel₀ _ (tolerance_pos _).ne', mul_zero] using hsmall.mul tolerance_tendsto
  obtain ⟨C, _, hC⟩ := truncatedInverseRadius_step hlam (‖w‖ + 1)
  have hbound : ∀ᶠ k in atTop, MInverseRadius.truncatedInverseRadius lam (n k + 1) (z k) ≤
      ENNReal.ofReal C * MInverseRadius.truncatedInverseRadius lam (n k) (z k) := by
    filter_upwards [(tendsto_order.1 hξ.norm).2 _ (lt_add_one ‖w‖)] with k hk
    exact hC (n k) (z k) hk.le
  have hs' : Tendsto (fun k => MInverseRadius.truncatedInverseRadius lam (n k + 1) (z k)) atTop (𝓝 0) := by
    have hprod := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal C))
      (Or.inr ENNReal.zero_ne_top) hs (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hprod
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall fun _ => bot_le) hbound
  refine ⟨z, fun k => n k + 1, ?_, modulus_liminf_ge ?_ hnext, hs', hnext⟩
  · exact tendsto_atTop_mono (fun k => Nat.le_succ (n k)) hn
  · intro a ha
    filter_upwards [eventually_modulus_gt ha hmin, (tendsto_order.1 hnext.norm).1 a (ha.trans_le hnorm)]
      with k hmk hnk j hj
    rcases le_or_gt j (n k) with hj' | hj'
    · exact hmk.le.trans (modulus_le_mark lam z n hj')
    · obtain rfl : j = n k + 1 := by omega
      exact hnk.le

theorem endpointLimitSet_aperiodic_recurrent_conditional
    (awayReturn : MAwayWidth.awayWidthReturnAlong_type) : endpointLimitSet_aperiodic_recurrent_type := by
  intro lam c hlam hJ hrep hc hc' w hw
  obtain ⟨Γ, R, r, _, _, _, _, _, h⟩ :=
    endpointLimitSet_returns_conditional awayReturn lam c hlam hJ hrep hc hc' w hw
  obtain ⟨z, n, d, g, _, _, _, _, hd, _, _, _, hdispl, hderiv, _, htimes⟩ :=
    h atTop le_rfl tolerance tolerance_pos tolerance_tendsto
  have hlim : Tendsto (fun k => (Exp.f lam)^[d k] w) atTop (𝓝 w) :=
    scaled_displacement_tendsto tolerance_pos tolerance_tendsto hdispl
  exact ⟨(return_times_aperiodic hrep (hd.mono fun _ hk => hk.2.1) hlim hderiv).1,
    d, htimes, hlim⟩

end YeChenExp

theorem _root_.«YeChenExp».«endpointLimitSet_aperiodic_recurrent» : _root_.«Specs».«YeChenExp».«MEndpointReturns».«endpointLimitSet_aperiodic_recurrent_type» :=
  @_root_.«YeChenExp».«endpointLimitSet_aperiodic_recurrent_conditional» (@_root_.«YeChenExp».«awayWidthReturnAlong»)
theorem _root_.«YeChenExp».«endpointLimitSet_closed» : _root_.«Specs».«YeChenExp».«MEndpointReturns».«endpointLimitSet_closed_type» :=
  @_root_.«YeChenExp».«endpointLimitSet_closed_conditional»
theorem _root_.«YeChenExp».«endpointLimitSet_forward» : _root_.«Specs».«YeChenExp».«MEndpointReturns».«endpointLimitSet_forward_type» :=
  @_root_.«YeChenExp».«endpointLimitSet_forward_conditional» (@_root_.«YeChenExp».«awayWidthReturnAlong»)
theorem _root_.«YeChenExp».«endpointLimitSet_returns» : _root_.«Specs».«YeChenExp».«MEndpointReturns».«endpointLimitSet_returns_type» :=
  @_root_.«YeChenExp».«endpointLimitSet_returns_conditional» (@_root_.«YeChenExp».«awayWidthReturnAlong»)
