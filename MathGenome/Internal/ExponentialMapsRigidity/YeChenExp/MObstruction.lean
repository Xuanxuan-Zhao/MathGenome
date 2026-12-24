import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MObstruction
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Contractible

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLastRadius
noncomputable section

open Function Set Filter
open scoped ENNReal Topology

namespace YeChenExp

private theorem obstruction_f_ne_zero {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    Specs.YeChenExp.Exp.f c z ≠ 0 :=
  mul_ne_zero hc (Complex.exp_ne_zero z)

open Specs.YeChenExp in
private theorem obstruction_hasDerivAt_f (c z : ℂ) :
    HasDerivAt (Exp.f c) (Exp.f c z) z :=
  (Complex.hasDerivAt_exp z).const_mul c

open Specs.YeChenExp in
private theorem obstruction_iterate_ne_zero {c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 0 < n) (z : ℂ) : (Exp.f c)^[n] z ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [iterate_succ_apply']
  exact obstruction_f_ne_zero hc _

open Specs.YeChenExp in
private theorem obstruction_iterate_derivative {c : ℂ} (hc : c ≠ 0) (n : ℕ) (z : ℂ) :
    ∃ A, A ≠ 0 ∧ HasStrictDerivAt ((Exp.f c)^[n]) A z := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, hasStrictDerivAt_id z⟩
  | succ j ih =>
    obtain ⟨A, hA, hderiv⟩ := ih
    refine ⟨Exp.f c ((Exp.f c)^[j] z) * A,
      mul_ne_zero (obstruction_f_ne_zero hc _) hA, ?_⟩
    rw [iterate_succ']
    exact ((Complex.hasStrictDerivAt_exp _).const_mul c).comp z hderiv

open Specs.YeChenExp in
private theorem obstruction_D_ne_zero {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    Exp.D c n ≠ 0 := by
  obtain ⟨A, hA, hd⟩ := obstruction_iterate_derivative hc n 0
  simpa only [Exp.D, hd.hasDerivAt.deriv] using hA

open Specs.YeChenExp in
private theorem obstruction_log_step {c y x : ℂ} {r : ℝ} (hc : c ≠ 0) (hr : 0 < r)
    {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn (Metric.ball y r) g)
    (hzero : ∀ z ∈ Metric.ball y r, g z ≠ 0) (hx : Exp.f c x = g y) :
    ∃ l : ℂ → ℂ, D12Complex.HolomorphicOn (Metric.ball y r) l ∧ l y = x ∧
      EqOn (Exp.f c ∘ l) g (Metric.ball y r) := by
  let U := Metric.ball y r
  have hy : y ∈ U := Metric.mem_ball_self hr
  have : ContractibleSpace U := (convex_ball y r).contractibleSpace ⟨y, hy⟩
  have hsc : IsSimplyConnected U := SimplyConnectedSpace.ofContractible U
  have hgcont : ContinuousOn g U :=
    fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt
  obtain ⟨l₀, hl₀, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc Metric.isOpen_ball
    (hgcont.div_const c) (by
      rintro ⟨z, hz, hz0⟩
      exact (div_ne_zero (hzero z hz) hc) hz0)
  have he' (z : ℂ) (hz : z ∈ U) : Exp.f c (l₀ z) = g z := by
    change c * Complex.exp (l₀ z) = g z
    rw [show Complex.exp (l₀ z) = g z / c from he hz, mul_comm, div_mul_cancel₀ _ hc]
  have hshift : Complex.exp (x - l₀ y) = 1 := by
    rw [Complex.exp_sub, mul_left_cancel₀ hc (hx.trans (he' y hy).symm),
      div_self (Complex.exp_ne_zero _)]
  let l : ℂ → ℂ := fun z => l₀ z + (x - l₀ y)
  have hright : EqOn (Exp.f c ∘ l) g U := by
    intro z hz
    change c * Complex.exp (l₀ z + (x - l₀ y)) = g z
    rw [Complex.exp_add, hshift, mul_one]
    exact he' z hz
  refine ⟨l, ⟨Metric.isOpen_ball, ?_⟩, by dsimp [l]; abel, hright⟩
  intro z hz
  have hlcont : ContinuousOn l U := hl₀.add continuousOn_const
  have hloc : (Exp.f c ∘ l) =ᶠ[𝓝 z] g :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hright
  exact (HasDerivAt.of_comp_left ((hlcont z hz).continuousAt
    (Metric.isOpen_ball.mem_nhds hz)) (obstruction_hasDerivAt_f c _)
    (hg.2 z hz).hasDerivAt (obstruction_f_ne_zero hc _) hloc).differentiableAt

open Specs.YeChenExp in
private theorem obstruction_marked {c x : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ}
    (hg : D12Complex.HolomorphicOn (Base.disk ((Exp.f c)^[n] x) r) g)
    (hmark : g ((Exp.f c)^[n] x) = x)
    (hright : RightInvOn g ((Exp.f c)^[n]) (Base.disk ((Exp.f c)^[n] x) r)) :
    MInverseRadius.IsMarkedInverseBranch c n x r g :=
  ⟨⟨hg, hright.injOn⟩, hright, hmark⟩

open Specs.YeChenExp in
private theorem obstruction_inverse_unique {c y x : ℂ} (hc : c ≠ 0)
    {n : ℕ} {r : ℝ} (hr : 0 < r) {g h : ℂ → ℂ}
    (hg : D12Complex.HolomorphicOn (Metric.ball y r) g)
    (hh : D12Complex.HolomorphicOn (Metric.ball y r) h)
    (hgm : g y = x) (hhm : h y = x)
    (hgr : RightInvOn g ((Exp.f c)^[n]) (Metric.ball y r))
    (hhr : RightInvOn h ((Exp.f c)^[n]) (Metric.ball y r)) :
    EqOn g h (Metric.ball y r) := by
  let U := Metric.ball y r
  have hy : y ∈ U := Metric.mem_ball_self hr
  obtain ⟨A, hA, hderiv⟩ := obstruction_iterate_derivative hc n x
  have hgcont : ContinuousAt g y := (hg.2 y hy).continuousAt
  have hhcont : ContinuousAt h y := (hh.2 y hy).continuousAt
  let l := hderiv.localInverse _ _ _ hA
  have hleft (w : ℂ) (hw : w = x) : ∀ᶠ z in 𝓝 w, l ((Exp.f c)^[n] z) = z := by
    rw [hw]
    exact hderiv.eventually_left_inverse hA
  have hgleft := hgcont.eventually (hleft _ hgm)
  have hhleft := hhcont.eventually (hleft _ hhm)
  have hloc : g =ᶠ[𝓝 y] h := by
    filter_upwards [hgleft, hhleft, Metric.isOpen_ball.mem_nhds hy] with z hz hz' hzU
    rw [hgr hzU] at hz
    rw [hhr hzU] at hz'
    exact hz.symm.trans hz'
  have hgA : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from fun z hz => (hg.2 z hz).differentiableWithinAt)
      |>.analyticOnNhd Metric.isOpen_ball
  have hhA : AnalyticOnNhd ℂ h U :=
    (show DifferentiableOn ℂ h U from fun z hz => (hh.2 z hz).differentiableWithinAt)
      |>.analyticOnNhd Metric.isOpen_ball
  exact hgA.eqOn_of_preconnected_of_eventuallyEq hhA (convex_ball y r).isPreconnected hy hloc

open Specs.YeChenExp in
private theorem obstruction_radius_branch {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (hrad : MInverseRadius.inverseRadius c n 0 = ENNReal.ofReal δ) :
    ∃ g, MInverseRadius.IsMarkedInverseBranch c n 0 δ g := by
  classical
  let y := Exp.a c n
  have havail (z : ℂ) (hz : z ∈ Metric.ball y δ) :
      ∃ t g, dist z y < t ∧ 0 < t ∧ MInverseRadius.IsMarkedInverseBranch c n 0 t g := by
    have ht : ENNReal.ofReal (dist z y) < MInverseRadius.inverseRadius c n 0 := by
      rw [hrad]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hz
    change _ < sSup _ at ht
    obtain ⟨_, ⟨t, ⟨htpos, g, hg⟩, rfl⟩, ht⟩ := lt_sSup_iff.mp ht
    exact ⟨t, g, (ENNReal.ofReal_lt_ofReal_iff htpos).mp ht, htpos, hg⟩
  choose t g hg using havail
  let G : ℂ → ℂ := fun z => if hz : z ∈ Metric.ball y δ then g z hz z else 0
  have hG (z : ℂ) (hz : z ∈ Metric.ball y δ) : G z = g z hz z := by
    unfold G
    rw [dite_eq_left hz]
  have hagree {t' : ℝ} {g' : ℂ → ℂ}
      (hg' : MInverseRadius.IsMarkedInverseBranch c n 0 t' g') :
      EqOn G g' (Metric.ball y δ ∩ Metric.ball y t') := by
    intro z ⟨hz, hzt⟩
    rw [hG z hz]
    obtain ⟨hzt₁, ht₁, h₁⟩ := hg z hz
    have hmin : z ∈ Metric.ball y (min (t z hz) t') := by
      exact lt_min hzt₁ hzt
    have hpos : 0 < min (t z hz) t' :=
      lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hmin)
    have hs₁ := Metric.ball_subset_ball (min_le_left (t z hz) t') (x := y)
    have hs₂ := Metric.ball_subset_ball (min_le_right (t z hz) t') (x := y)
    exact obstruction_inverse_unique hc hpos
      ⟨Metric.isOpen_ball, fun w hw => h₁.1.1.2 w (hs₁ hw)⟩
      ⟨Metric.isOpen_ball, fun w hw => hg'.1.1.2 w (hs₂ hw)⟩
      h₁.2.2 hg'.2.2 (h₁.2.1.mono hs₁) (hg'.2.1.mono hs₂) hmin
  have hy : y ∈ Metric.ball y δ := Metric.mem_ball_self hδ
  refine ⟨G, obstruction_marked ⟨Metric.isOpen_ball, ?_⟩ ?_ ?_⟩
  · intro z hz
    have hloc : G =ᶠ[𝓝 z] g z hz := Filter.mem_of_superset
      ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
        ⟨hz, (hg z hz).1⟩) (hagree (hg z hz).2.2)
    exact ((hg z hz).2.2.1.1.2 z (hg z hz).1).congr_of_eventuallyEq hloc
  · change G y = 0
    rw [hG y hy]
    exact (hg y hy).2.2.2.2
  · intro z hz
    change z ∈ Metric.ball y δ at hz
    rw [hG z hz]
    exact (hg z hz).2.2.2.1 (show z ∈ Metric.ball y (t z hz) from (hg z hz).1)

open Specs.YeChenExp in
private theorem obstruction_boundary {c : ℂ} (hc : c ≠ 0) {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hrad : MInverseRadius.inverseRadius c n 0 = ENNReal.ofReal δ) :
    ∃ (g₀ G : ℂ → ℂ) (d : ℕ) (t : ℝ) (v : ℂ), 1 ≤ d ∧ d ≤ n ∧ δ < t ∧
      MInverseRadius.IsMarkedInverseBranch c n 0 δ g₀ ∧
      MInverseRadius.IsMarkedInverseBranch c (n - d) (Exp.a c d) t G ∧
      EqOn G ((Exp.f c)^[d] ∘ g₀) (Base.disk (Exp.a c n) δ) ∧
      v ∈ Metric.sphere (Exp.a c n) δ ∧ G v = 0 ∧ v = Exp.a c (n - d) := by
  classical
  let y := Exp.a c n
  obtain ⟨g₀, hg₀⟩ := obstruction_radius_branch hc hδ hrad
  have hcenter (i : ℕ) (hi : i ≤ n) : (Exp.f c)^[n - i] (Exp.a c i) = y := by
    change (Exp.f c)^[n - i] ((Exp.f c)^[i] 0) = (Exp.f c)^[n] 0
    rw [← iterate_add_apply, Nat.sub_add_cancel hi]
  let P (i : ℕ) := i ≤ n ∧ ∃ (t : ℝ) (G : ℂ → ℂ), δ < t ∧
    MInverseRadius.IsMarkedInverseBranch c (n - i) (Exp.a c i) t G
  have hex : ∃ i, P i := by
    refine ⟨n, le_rfl, δ + 1, id, by linarith, ?_⟩
    rw [Nat.sub_self]
    exact obstruction_marked ⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩ rfl
      (fun _ _ => rfl)
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  obtain ⟨hdn, t, G, ht, hG⟩ := hd
  have hdpos : 0 < d := by
    by_contra! h
    have hd0 : d = 0 := by omega
    have hG₀ : MInverseRadius.IsMarkedInverseBranch c n 0 t G := by
      simpa [hd0, Exp.a] using hG
    have ht_le : ENNReal.ofReal t ≤ MInverseRadius.inverseRadius c n 0 :=
      le_sSup ⟨t, ⟨hδ.trans ht, G, hG₀⟩, rfl⟩
    rw [hrad] at ht_le
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (hδ.trans ht)).mpr ht)) ht_le
  have hGh : D12Complex.HolomorphicOn (Metric.ball y t) G := by
    simpa only [Base.disk, ← hcenter d hdn] using hG.1.1
  have hGm : G y = Exp.a c d := by simpa only [hcenter d hdn] using hG.2.2
  have hGr : RightInvOn G ((Exp.f c)^[n - d]) (Metric.ball y t) := by
    simpa only [Base.disk, ← hcenter d hdn] using hG.2.1
  have hGhz : ∃ v ∈ Metric.closedBall y δ, G v = 0 := by
    by_contra! hnonzero
    let U := Metric.ball y t ∩ G ⁻¹' ({0} : Set ℂ)ᶜ
    have hcont : ContinuousOn G (Metric.ball y t) :=
      fun z hz => (hGh.2 z hz).continuousAt.continuousWithinAt
    have hU : IsOpen U :=
      hcont.isOpen_inter_preimage Metric.isOpen_ball isClosed_singleton.isOpen_compl
    have hsub : Metric.closedBall y δ ⊆ U := fun z hz =>
      ⟨Metric.closedBall_subset_ball ht hz, hnonzero z hz⟩
    obtain ⟨η, hη, hlarge⟩ :=
      (isCompact_closedBall y δ).exists_thickening_subset_open hU hsub
    have hball : Metric.ball y (δ + η) ⊆ U := by
      rw [add_comm δ η, ← thickening_ball hη hδ]
      exact (Metric.thickening_subset_of_subset η Metric.ball_subset_closedBall).trans hlarge
    have hstepmark : Exp.f c (Exp.a c (d - 1)) = G y := by
      rw [hGm]
      conv_rhs => rw [show d = (d - 1) + 1 by omega, Exp.a, iterate_succ_apply', ← Exp.a]
    obtain ⟨l, hl, hlm, hstep⟩ := obstruction_log_step hc (by linarith : 0 < δ + η)
      ⟨Metric.isOpen_ball, fun z hz => hGh.2 z (hball hz).1⟩
      (fun z hz => (hball hz).2) hstepmark
    have hd' : d - 1 ≤ n := by omega
    have hidx : n - (d - 1) = (n - d) + 1 := by omega
    have hlr : RightInvOn l ((Exp.f c)^[n - (d - 1)]) (Metric.ball y (δ + η)) := by
      intro z hz
      rw [hidx, iterate_succ_apply, show Exp.f c (l z) = G z from hstep hz]
      exact hGr (hball hz).1
    have hprev : P (d - 1) := ⟨hd', δ + η, l, by linarith, obstruction_marked
      (by simpa only [Base.disk, hcenter (d - 1) hd'] using hl)
      (by simpa only [hcenter (d - 1) hd'] using hlm)
      (by simpa only [Base.disk, hcenter (d - 1) hd'] using hlr)⟩
    exact (Nat.find_min hex (show d - 1 < d by omega)) hprev
  obtain ⟨v, hv, hvzero⟩ := hGhz
  let g := ((Exp.f c)^[d]) ∘ g₀
  have hg : D12Complex.HolomorphicOn (Metric.ball y δ) g := by
    refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
    obtain ⟨_, _, hderiv⟩ := obstruction_iterate_derivative hc d (g₀ z)
    exact hderiv.hasDerivAt.differentiableAt.comp z (hg₀.1.1.2 z hz)
  have hgm : g y = Exp.a c d := by
    change (Exp.f c)^[d] (g₀ y) = (Exp.f c)^[d] 0
    rw [show g₀ y = 0 from hg₀.2.2]
  have hgr : RightInvOn g ((Exp.f c)^[n - d]) (Metric.ball y δ) := by
    intro z hz
    change (Exp.f c)^[n - d] ((Exp.f c)^[d] (g₀ z)) = z
    rw [← iterate_add_apply, Nat.sub_add_cancel hdn]
    exact hg₀.2.1 hz
  have hGg : EqOn G g (Metric.ball y δ) :=
    obstruction_inverse_unique hc hδ
      ⟨Metric.isOpen_ball, fun z hz => hGh.2 z (Metric.ball_subset_ball ht.le hz)⟩
      hg hGm hgm (hGr.mono (Metric.ball_subset_ball ht.le)) hgr
  have hvs : v ∈ Metric.sphere y δ := by
    apply Metric.mem_sphere.mpr (le_antisymm (Metric.mem_closedBall.mp hv) ?_)
    by_contra! hlt
    have hvg : g v = 0 := (hGg (Metric.mem_ball.mpr hlt)).symm.trans hvzero
    exact obstruction_iterate_ne_zero hc hdpos _ hvg
  have hva : v = Exp.a c (n - d) := by
    have he := hGr (Metric.closedBall_subset_ball ht hv)
    change (Exp.f c)^[n - d] (G v) = v at he
    rw [hvzero] at he
    exact he.symm
  exact ⟨g₀, G, d, t, v, hdpos, hdn, ht, hg₀, hG, hGg, hvs, hvzero, hva⟩

open Specs.YeChenExp in
private theorem obstruction_record_bounds (c : ℂ) {j p₀ : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p₀) :
    (Exp.b c p₀).toReal ≤ (Exp.b c j).toReal ∧ (Exp.b c j).toReal ≤ ‖Exp.a c j‖ := by
  have h₁ : Exp.b c j ≤ ENNReal.ofReal ‖Exp.a c j‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
  have h₂ : Exp.b c p₀ ≤ Exp.b c j := by
    unfold Exp.b
    apply Finset.le_inf
    intro i hi
    obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
    exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hil, hir.trans hjp⟩)
  refine ⟨ENNReal.toReal_mono ((h₁.trans_lt ENNReal.ofReal_lt_top).ne) h₂, ?_⟩
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁

open Specs.YeChenExp in
private theorem obstruction_orbit_step (c : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    Exp.a c j = Exp.f c (Exp.a c (j - 1)) := by
  conv_lhs => rw [show j = (j - 1) + 1 by omega, Exp.a, iterate_succ_apply', ← Exp.a]

open Specs.YeChenExp in
theorem earlier_visit_from_obstruction_conditional :
    MLastRadius.last_inverse_radius_bounds_type →
      MObstruction.earlier_visit_from_obstruction_type := by
  intro hRadius c μ Γ hReg hΓ
  have hc : c ≠ 0 := hReg.1.1
  obtain ⟨s₀, L, C, hs₀, hL, hC, hrecord⟩ := hRadius c μ Γ hReg hΓ
  let C₄ : ℝ := 4 * C
  let ε : ℝ := 1 / (2 * C₄)
  have hC₄ : 0 < C₄ := by dsimp [C₄]; positivity
  refine ⟨s₀, ε, L, C, C₄, hs₀, by dsimp [ε]; positivity, hL, hC, hC₄, ?_⟩
  intro s hs hs'
  obtain ⟨p₀, hp₀, hfirst, hscale, hscaleLo, hscaleHi, hvisit⟩ := hrecord s hs hs'
  let r := (Exp.b c p₀).toReal
  have hr : 0 < r := (mul_pos hL hs).trans_le hscaleLo
  refine ⟨p₀, hp₀, hfirst, hscale, hscaleLo, hscaleHi, ?_⟩
  intro hsmall
  let m : ℕ → ℝ := fun i => 2 * r - ‖Exp.a c i‖
  have hD (i : ℕ) : 0 < ‖Exp.D c i‖ := norm_pos_iff.mpr (obstruction_D_ne_zero hc i)
  have hm₀ : m p₀ = r := by
    change 2 * r - ‖Exp.a c p₀‖ = r
    change r = ‖Exp.a c p₀‖ at hscale
    rw [← hscale]
    ring
  obtain ⟨p, hp, hpmax⟩ := (Finset.Icc 1 p₀).exists_max_image
    (fun j => m j / ‖Exp.D c j‖) ⟨p₀, Finset.mem_Icc.mpr ⟨hp₀, le_rfl⟩⟩
  obtain ⟨hp1, hpp₀⟩ := Finset.mem_Icc.mp hp
  have hmax (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ p₀) :
      m j / ‖Exp.D c j‖ ≤ m p / ‖Exp.D c p‖ := hpmax j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)
  have hcompare : r / ‖Exp.D c p₀‖ ≤ m p / ‖Exp.D c p‖ := by
    simpa only [hm₀] using hmax p₀ hp₀ le_rfl
  have hmp : 0 < m p := (div_pos_iff_of_pos_right (hD p)).mp
    ((div_pos hr (hD p₀)).trans_le hcompare)
  have hnormp : ‖Exp.a c p‖ < 2 * r := by dsimp [m] at hmp; linarith
  obtain ⟨hrp, hbpa, _, hδlow, hδhigh⟩ := hvisit p hp1 hpp₀ hnormp.le
  have hmp_le : m p ≤ r := by dsimp [m]; linarith
  have hcross := (div_le_div_iff₀ (hD p₀) (hD p)).mp hcompare
  have hDp : ‖Exp.D c p‖ ≤ ‖Exp.D c p₀‖ := by
    apply le_of_mul_le_mul_left _ hr
    calc
      r * ‖Exp.D c p‖ ≤ m p * ‖Exp.D c p₀‖ := hcross
      _ ≤ r * ‖Exp.D c p₀‖ := mul_le_mul_of_nonneg_right hmp_le (hD p₀).le
  have hhalf : C₄ * ‖Exp.D c p₀‖ < 1 / 2 := by
    have ht := (lt_div_iff₀ (show 0 < 2 * C₄ by positivity)).mp hsmall
    nlinarith
  have hsmallC : C * ‖Exp.D c p‖ < 1 := by
    have hh := mul_le_mul_of_nonneg_left hDp hC.le
    dsimp [C₄] at hhalf
    linarith
  let R := MInverseRadius.inverseRadius c (p - 1) 0
  change ENNReal.ofReal (L * ‖Exp.D c p‖) ≤ R at hδlow
  change min R 1 ≤ ENNReal.ofReal (C * ‖Exp.D c p‖) at hδhigh
  have hRlt : R < 1 := by
    have hs' : ENNReal.ofReal (C * ‖Exp.D c p‖) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmallC
    by_contra! h
    rw [min_eq_right h] at hδhigh
    exact (not_le_of_gt hs') hδhigh
  have hRfin : R ≠ ⊤ := (hRlt.trans ENNReal.one_lt_top).ne
  let δ := R.toReal
  have hR : R = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hRfin).symm
  have hδlo : L * ‖Exp.D c p‖ ≤ δ := by
    simpa only [ENNReal.toReal_ofReal (mul_pos hL (hD p)).le] using
      ENNReal.toReal_mono hRfin hδlow
  have hδpos : 0 < δ := (mul_pos hL (hD p)).trans_le hδlo
  have hδhi : δ ≤ C * ‖Exp.D c p‖ := by
    rw [min_eq_left hRlt.le] at hδhigh
    simpa only [ENNReal.toReal_ofReal (mul_pos hC (hD p)).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hδhigh
  have hδlt : δ < 1 := hδhi.trans_lt hsmallC
  obtain ⟨g₀, G, d, t, v, hd, hdp, ht, hg₀, hG, he, hv, hGv, hva⟩ :=
    obstruction_boundary hc hδpos hR
  let k := p - d
  let y := Exp.a c (p - 1)
  have hdk : d < p := by omega
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkp₀ : k ≤ p₀ := by dsimp [k]; omega
  have hidx : p - 1 - d = k - 1 := by dsimp [k]; omega
  rw [hidx] at hG hva
  have hvnorm : ‖v - y‖ = δ := by
    simpa only [dist_eq_norm] using Metric.mem_sphere.mp hv
  have hdifference : Exp.a c k - Exp.a c p =
      Exp.a c p * (Complex.exp (v - y) - 1) := by
    rw [obstruction_orbit_step c hk1, obstruction_orbit_step c hp1, ← hva]
    change c * Complex.exp v - c * Complex.exp y =
      c * Complex.exp y * (Complex.exp (v - y) - 1)
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  have hclose : ‖Exp.a c k - Exp.a c p‖ ≤ C₄ * r * ‖Exp.D c p‖ := calc
    ‖Exp.a c k - Exp.a c p‖ =
        ‖Exp.a c p‖ * ‖Complex.exp (v - y) - 1‖ := by rw [hdifference, norm_mul]
    _ ≤ (2 * r) * (2 * δ) :=
      mul_le_mul hnormp.le
        (by simpa only [hvnorm] using
          Complex.norm_exp_sub_one_le (show ‖v - y‖ ≤ 1 by rw [hvnorm]; exact hδlt.le))
        (norm_nonneg _) (by positivity)
    _ ≤ (2 * r) * (2 * (C * ‖Exp.D c p‖)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C₄ * r * ‖Exp.D c p‖ := by dsimp [C₄]; ring
  have hmclose : m p - C₄ * r * ‖Exp.D c p‖ ≤ m k := by
    have hh := (norm_sub_norm_le (Exp.a c k) (Exp.a c p)).trans hclose
    dsimp [m]
    linarith
  have hbound : C₄ * r * ‖Exp.D c p‖ ≤ m p * (C₄ * ‖Exp.D c p₀‖) := by
    convert mul_le_mul_of_nonneg_left hcross hC₄.le using 1 <;> ring
  have hmk : 0 < m k := by
    have hh : m p * (C₄ * ‖Exp.D c p₀‖) < m p * 1 :=
      mul_lt_mul_of_pos_left (hhalf.trans (by norm_num)) hmp
    linarith
  have hratio : 1 - C₄ * ‖Exp.D c p₀‖ ≤ ‖Exp.D c k‖ / ‖Exp.D c p‖ := by
    calc
      1 - C₄ * ‖Exp.D c p₀‖ ≤ m k / m p := by
        apply (le_div_iff₀ hmp).mpr
        linarith
      _ ≤ ‖Exp.D c k‖ / ‖Exp.D c p‖ := by
        apply (div_le_div_iff₀ hmp (hD p)).mpr
        simpa only [mul_comm (‖Exp.D c k‖) (m p)] using
          (div_le_div_iff₀ (hD k) (hD p)).mp (hmax k hk1 hkp₀)
  obtain ⟨hrk, hbka⟩ := obstruction_record_bounds c hk1 hkp₀
  exact ⟨p, d, hp1, hpp₀, hd, hdk, hmax, hmp, hDp, hrp, hbpa,
    δ, hδpos, hδlt, hδlo, hδhi, hR, g₀, G, t, v, ht, hg₀, hG, he, hv, hGv, hva,
    hclose, hratio, by linarith, hmk, hrk, hbka⟩

end YeChenExp

theorem _root_.«YeChenExp».«earlier_visit_from_obstruction» : _root_.«Specs».«YeChenExp».«MObstruction».«earlier_visit_from_obstruction_type» :=
  @_root_.«YeChenExp».«earlier_visit_from_obstruction_conditional» (@_root_.«YeChenExp».«last_inverse_radius_bounds»)
