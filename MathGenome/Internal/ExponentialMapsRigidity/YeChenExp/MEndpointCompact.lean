import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointCompact
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEndpointReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAwayWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoIdentity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Set Filter Function
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MEndpointCompact Specs.YeChenExp.MEndpointReturns

/-- Surjectivity on a compact forward-invariant set whose points have
arbitrarily late returns. -/
private theorem image_eq_of_compact_returns {F : ℂ → ℂ} {K : Set ℂ}
    (hF : Continuous F) (hK : IsCompact K) (hmap : MapsTo F K K)
    (hrec : ∀ w ∈ K, ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      Tendsto (fun k => F^[d k] w) atTop (𝓝 w)) :
    F '' K = K := by
  refine Subset.antisymm (image_subset_iff.mpr hmap) ?_
  intro w hw
  obtain ⟨d, hd, hwlim⟩ := hrec w hw
  have hiter : ∀ n : ℕ, F^[n] w ∈ K := by
    intro n
    exact hmap.iterate n hw
  let y : ℕ → ℂ := fun k => F^[d k - 1] w
  obtain ⟨u, hu, φ, hφ, hy⟩ := hK.isSeqCompact (x := y) fun k => hiter (d k - 1)
  have hpos : ∀ᶠ k in atTop, 1 ≤ d k := (tendsto_atTop.1 hd) 1
  have heq : (fun k => F (y k)) =ᶠ[atTop] fun k => F^[d k] w := by
    filter_upwards [hpos] with k hk
    dsimp [y]
    have hsucc : (d k - 1).succ = d k := by omega
    rw [← iterate_succ_apply' F (d k - 1) w, hsucc]
  have hyw : Tendsto (fun k => F (y k)) atTop (𝓝 w) := hwlim.congr' heq.symm
  refine ⟨u, hu, ?_⟩
  exact tendsto_nhds_unique ((hF.continuousAt (x := u)).tendsto.comp hy)
    (hyw.comp hφ.tendsto_atTop)

private theorem endpointLimitSet_image_eq_of_compact
    (hforward : endpointLimitSet_forward_type)
    (hrecurrent : endpointLimitSet_aperiodic_recurrent_type)
    (hcompact : endpointLimitSet_compact_type) :
    endpointLimitSet_image_eq_type := by
  intro lam c hlam hJ hrep hc hc'
  refine image_eq_of_compact_returns ?_ (hcompact lam c hlam hJ hrep hc hc')
    (hforward lam c hlam hJ hrep hc hc') ?_
  · exact continuous_const.mul Complex.continuous_exp
  · intro w hw
    exact (hrecurrent lam c hlam hJ hrep hc hc' w hw).2

private theorem endpointLimitSet_reaches_closedBall
    (hreturns : endpointLimitSet_returns_type) {lam : ℂ} {c : ℝ}
    (hlam : lam ≠ 0) (hJ : Specs.YeChenExp.Julia.J lam = univ)
    (hrep : ∀ p w, Specs.YeChenExp.Exp.PeriodicPoint lam p w →
      Specs.YeChenExp.Exp.Repelling lam p w)
    (hc : 0 < c) (hc' : c < 1 / 4) {w : ℂ}
    (hw : w ∈ Specs.YeChenExp.MEndpoint.endpointLimitSet lam c) :
    ∃ j : ℕ, ‖(Specs.YeChenExp.Exp.f lam)^[j] w‖ ≤ 2 := by
  let e : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have he : Tendsto e atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨Γ, R, r, _, _, _, _, _, h⟩ := hreturns lam c hlam hJ hrep hc hc' w hw
  obtain ⟨z, n, d, hInv, _, _, _, _, _, _, _, _, _, hderiv, _, hd⟩ :=
    h atTop le_rfl e (fun k => inv_pos.mpr (by positivity)) he
  by_contra! hmiss
  have hprod (n : ℕ) : 1 ≤ ∏ j ∈ Finset.range n, ‖(f lam)^[j + 1] w‖ :=
    Finset.one_le_prod₀ fun j _ => (by norm_num : (1 : ℝ) ≤ 2).trans (hmiss (j + 1)).le
  have hlarge : ∀ᶠ k in atTop, 2 ≤ ‖deriv ((f lam)^[d k]) w‖ := by
    filter_upwards [(tendsto_atTop.1 hd) 1] with k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d k ≠ 0)
    rw [hm, (hasDerivAt_iterate lam (m + 1) w).deriv, norm_prod, Finset.prod_range_succ]
    calc
      2 = 1 * 2 := by ring
      _ ≤ (∏ j ∈ Finset.range m, ‖(f lam)^[j + 1] w‖) *
          ‖(f lam)^[m + 1] w‖ :=
        mul_le_mul (hprod m) (hmiss (m + 1)).le (by norm_num) (by positivity)
  have hsmall : ∀ᶠ k in atTop, ‖deriv ((f lam)^[d k]) w‖ < 2 :=
    hderiv.norm.eventually_lt_const (by norm_num)
  exact (hlarge.and hsmall).exists.elim fun k hk => (not_lt_of_ge hk.1) hk.2

/-- Starting outside the disk, take a maximum-modulus point up to the first
entry. The suffix remains outside the disk until its last point. -/
private theorem maximalPoint_before_entry {F : ℂ → ℂ} {w : ℂ}
    (hw : 2 < ‖w‖) (hentry : ∃ j : ℕ, ‖F^[j] w‖ ≤ 2) :
    ∃ (m ℓ : ℕ), let p := F^[m] w
      0 < ℓ ∧ ‖w‖ ≤ ‖p‖ ∧ ‖F p‖ ≤ ‖p‖ ∧
        (∀ j < ℓ, 2 < ‖F^[j] p‖) ∧ ‖F^[ℓ] p‖ ≤ 2 := by
  let N := Nat.find hentry
  have hN : ‖F^[N] w‖ ≤ 2 := Nat.find_spec hentry
  have hbefore (j : ℕ) (hj : j < N) : 2 < ‖F^[j] w‖ :=
    lt_of_not_ge (Nat.find_min hentry hj)
  obtain ⟨m, hm, hmax⟩ :=
    Finset.exists_max_image (Finset.Iic N) (fun k => ‖F^[k] w‖) Finset.nonempty_Iic
  have hdom : ‖w‖ ≤ ‖F^[m] w‖ := by
    simpa using hmax 0 (Finset.mem_Iic.mpr (Nat.zero_le N))
  have hmN : m < N := by
    have hle := Finset.mem_Iic.mp hm
    by_contra! h
    have heq : m = N := le_antisymm hle h
    exact (hw.trans_le hdom).not_ge (heq ▸ hN)
  refine ⟨m, N - m, Nat.sub_pos_of_lt hmN, hdom, ?_, ?_, ?_⟩
  · rw [← iterate_succ_apply' F m w]
    exact hmax _ (Finset.mem_Iic.mpr hmN)
  · intro j hj
    rw [← iterate_add_apply]
    exact hbefore _ (by omega)
  · rw [← iterate_add_apply, Nat.sub_add_cancel hmN.le]
    exact hN

private theorem tendsto_abs_im_of_controlled_image {lam : ℂ} (hlam : lam ≠ 0)
    {c : ℝ} (hc : 0 < c) {p : ℕ → ℂ}
    (hp : Tendsto (fun k => ‖p k‖) atTop atTop)
    (hlower : ∀ k, c ≤ ‖f lam (p k)‖) (hupper : ∀ k, ‖f lam (p k)‖ ≤ ‖p k‖) :
    Tendsto (fun k => |(p k).im|) atTop atTop := by
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  let A := |Real.log (c / ‖lam‖)| + |Real.log (2 / ‖lam‖)|
  have hre (k : ℕ) : |(p k).re| ≤ ‖p k‖ / 2 + A := by
    have hpk : 0 < ‖p k‖ := hc.trans_le ((hlower k).trans (hupper k))
    rw [re_log_f_div hlam, norm_div]
    apply abs_le.mpr
    constructor
    · have h := Real.log_le_log (div_pos hc hlampos)
        (div_le_div_of_nonneg_right (hlower k) hlampos.le)
      dsimp [A]
      linarith [neg_abs_le (Real.log (c / ‖lam‖)),
        abs_nonneg (Real.log (2 / ‖lam‖))]
    · have h := Real.log_le_log (div_pos (hc.trans_le (hlower k)) hlampos)
        (div_le_div_of_nonneg_right (hupper k) hlampos.le)
      have hfact : ‖p k‖ / ‖lam‖ = (‖p k‖ / 2) * (2 / ‖lam‖) := by ring
      rw [hfact, Real.log_mul (by positivity) (by positivity)] at h
      have hlog := Real.log_le_sub_one_of_pos (show 0 < ‖p k‖ / 2 by positivity)
      dsimp [A]
      linarith [le_abs_self (Real.log (2 / ‖lam‖)),
        abs_nonneg (Real.log (c / ‖lam‖))]
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [tendsto_atTop.mp hp (2 * (b + A))] with k hk
  linarith [Complex.norm_le_abs_re_add_abs_im (p k), hre k]

private theorem exists_large_points_before_entry {lam : ℂ} {c : ℝ} {K : Set ℂ}
    (hlam : lam ≠ 0) (hc : 0 < c) (hmap : MapsTo (f lam) K K)
    (haway : ∀ w ∈ K, c ≤ ‖w‖)
    (hentry : ∀ w ∈ K, ∃ j : ℕ, ‖(f lam)^[j] w‖ ≤ 2)
    (hunbounded : ¬ Bornology.IsBounded K) :
    ∃ (p : ℕ → ℂ) (ℓ : ℕ → ℕ) (ζ₀ : ℂ),
      (∀ k, p k ∈ K ∧ 0 < ℓ k ∧ (∀ j < ℓ k, 2 < ‖(f lam)^[j] (p k)‖) ∧
        c ≤ ‖(f lam)^[ℓ k] (p k)‖ ∧ ‖(f lam)^[ℓ k] (p k)‖ ≤ 2) ∧
      Tendsto (fun k => |(p k).im|) atTop atTop ∧
      Tendsto (fun k => (f lam)^[ℓ k] (p k)) atTop (𝓝 ζ₀) := by
  classical
  rw [isBounded_iff_forall_norm_le] at hunbounded
  push Not at hunbounded
  choose w hw hwlarge using fun k : ℕ => hunbounded ((k : ℝ) + 2)
  have hw₂ (k : ℕ) : (2 : ℝ) < ‖w k‖ := by linarith [hwlarge k, Nat.cast_nonneg (α := ℝ) k]
  choose m ℓ hℓ hpmax hupper hbefore hafter using
    fun k => maximalPoint_before_entry (hw₂ k) (hentry (w k) (hw k))
  let p (k : ℕ) := (f lam)^[m k] (w k)
  have hpK (k : ℕ) : p k ∈ K := hmap.iterate (m k) (hw k)
  have hpt : Tendsto (fun k => ‖p k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (by linarith [hwlarge k] : (k : ℝ) ≤ ‖w k‖).trans (hpmax k)
  have him := tendsto_abs_im_of_controlled_image hlam hc hpt
    (fun k => haway _ (hmap (hpK k))) hupper
  let ζ (k : ℕ) := (f lam)^[ℓ k] (p k)
  have hζ (k : ℕ) : ζ k ∈ Metric.closedBall 0 2 := by
    simpa [ζ, Metric.mem_closedBall, dist_zero_right, p] using hafter k
  obtain ⟨ζ₀, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 2).isSeqCompact hζ
  refine ⟨p ∘ φ, ℓ ∘ φ, ζ₀, fun k => ?_, him.comp hφ.tendsto_atTop, hlim⟩
  exact ⟨hpK (φ k), hℓ (φ k), hbefore (φ k),
    haway _ (hmap.iterate (ℓ (φ k)) (hpK (φ k))), hafter (φ k)⟩

private theorem endpointLimitSet_approximate {lam : ℂ} {c : ℝ} (hc : 0 < c)
    {p : ℂ} (hp : p ∈ Specs.YeChenExp.MEndpoint.endpointLimitSet lam c)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (z : ℂ) (n : ℕ), N ≤ n ∧
      (∀ j ≤ n, c / 2 ≤ ‖(f lam)^[j] z‖) ∧
      ‖(f lam)^[n] z - p‖ < ε ∧
      (Specs.YeChenExp.MInverseRadius.truncatedInverseRadius lam n z).toReal < ε := by
  obtain ⟨z, n, hn, hmin, hs, hp'⟩ := hp
  have haway : ∀ᶠ k in atTop, c / 2 < segmentModulus lam z n k := by
    refine eventually_lt_of_lt_liminf ((half_lt_self hc).trans_le hmin) ?_
    refine ⟨0, ?_⟩
    rw [eventually_map]
    refine Eventually.of_forall fun k => ?_
    change 0 ≤ segmentModulus lam z n k
    exact Finset.le_inf' Finset.nonempty_Iic _ fun j _ =>
      norm_nonneg ((f lam)^[j] (z k))
  have hs' : Tendsto
      (fun k => (Specs.YeChenExp.MInverseRadius.truncatedInverseRadius lam (n k) (z k)).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hs
  have hclose := (Metric.tendsto_atTop.mp hp') ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (haway.and ((tendsto_atTop.mp hn N).and
    (hs'.eventually_lt_const hε)))
  let k := max K hclose.choose
  obtain ⟨hk, hkN, hks⟩ := hK k (le_max_left ..)
  refine ⟨z k, n k, hkN, ?_, ?_, hks⟩
  · intro j hj
    exact hk.le.trans <| Finset.inf'_le _ (Finset.mem_Iic.mpr hj)
  · rw [← dist_eq_norm]
    exact hclose.choose_spec k (le_max_right ..)

open Specs.YeChenExp.MInverseRadius

/-- A marked logarithm pulls a disk of relative radius at most one half
into the unit disk at the chosen preimage. -/
private theorem markedLogarithm {lam x : ℂ} (hlam : lam ≠ 0) {r : ℝ}
    (_hr : 0 < r) (hr' : r ≤ ‖f lam x‖ / 2) :
    ∃ g : ℂ → ℂ, IsMarkedInverseBranch lam 1 x r g ∧
      MapsTo g (disk (f lam x) r) (disk x 1) := by
  let y := f lam x
  let t := fun v : ℂ => (v - y) / y
  let g := fun v : ℂ => x + Complex.log (1 + t v)
  have hy : y ≠ 0 := f_ne_zero hlam x
  have ht (v : ℂ) (hv : v ∈ disk y r) : ‖t v‖ < 1 / 2 := by
    rw [show t v = (v - y) / y from rfl, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hy)).mpr (by
      have hv' : ‖v - y‖ < r := dist_eq_norm v y ▸ hv
      linarith)
  have hs (v : ℂ) (hv : v ∈ disk y r) : 1 + t v ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((ht v hv).trans (by norm_num))
  have hinv : RightInvOn g (f lam) (disk y r) := by
    intro v hv
    change lam * Complex.exp (x + Complex.log (1 + t v)) = v
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs v hv)), ← mul_assoc]
    change y * (1 + (v - y) / y) = v
    field_simp
    ring
  refine ⟨g, ?_, ?_⟩
  · change UnivalentOn (disk y r) g ∧ RightInvOn g (f lam) (disk y r) ∧ g y = x
    refine ⟨⟨⟨Metric.isOpen_ball, ?_⟩, hinv.injOn⟩, hinv, by simp [g, t]⟩
    intro v hv
    exact ((((differentiableAt_id.sub_const y).div_const y).const_add 1).clog
      (hs v hv)).const_add x
  · intro v hv
    change dist (x + Complex.log (1 + t v)) x < 1
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (Complex.norm_log_one_add_half_le_self (ht v hv).le).trans_lt (by
      linarith [ht v hv])

/-- Composing the marked logarithms along an orbit above modulus two
leaves a terminal disk of uniform positive radius. -/
private theorem inverseBranch_before_entry {lam x : ℂ} (hlam : lam ≠ 0)
    (m : ℕ) :
    ∀ r : ℝ, 0 < r → r ≤ ‖(f lam)^[m] x‖ / 2 →
      (∀ j, 1 ≤ j → j < m → 2 < ‖(f lam)^[j] x‖) →
      ∃ g : ℂ → ℂ, IsMarkedInverseBranch lam m x r g := by
  induction m with
  | zero =>
    intro r _ _ _
    exact ⟨id, ⟨⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, injective_id.injOn⟩,
      fun _ _ => rfl, rfl⟩⟩
  | succ m ih =>
    intro r hr hr' hlarge
    let y := (f lam)^[m] x
    have hfy : f lam y = (f lam)^[m + 1] x := (iterate_succ_apply' ..).symm
    obtain ⟨L, hL, hmap⟩ := markedLogarithm (x := y) hlam hr (hfy.symm ▸ hr')
    cases m with
    | zero =>
      exact ⟨L, hL⟩
    | succ m =>
      have hy : 1 ≤ ‖y‖ / 2 := by
        have h := hlarge (m + 1) (by omega) (by omega)
        change 2 < ‖y‖ at h
        linarith
      obtain ⟨g, hgu, hgi, hg0⟩ := ih 1 zero_lt_one hy
        (fun j hj hj' => hlarge j hj (by omega))
      obtain ⟨hLu, hLi, hL0⟩ := hL
      let G := g ∘ L
      have hInv : RightInvOn G (f lam)^[m + 1 + 1] (disk (f lam y) r) := by
        intro v hv
        rw [iterate_succ_apply']
        exact (congrArg (f lam) (hgi (hmap hv))).trans (hLi hv)
      refine ⟨G, ?_⟩
      change UnivalentOn (disk ((f lam)^[m + 1 + 1] x) r) G ∧
        RightInvOn G (f lam)^[m + 1 + 1] (disk ((f lam)^[m + 1 + 1] x) r) ∧
        G ((f lam)^[m + 1 + 1] x) = x
      rw [← hfy]
      refine ⟨⟨⟨Metric.isOpen_ball, ?_⟩, hInv.injOn⟩, hInv, ?_⟩
      · intro v hv
        exact (hgu.1.2 _ (hmap hv)).comp v (hLu.1.2 v hv)
      · exact (congrArg g hL0).trans hg0

private theorem inverseBranch_scale {lam x : ℂ} {c r : ℝ} {m : ℕ} {g : ℂ → ℂ}
    (hc : 0 < c) (hr : 0 < r) (hm : 0 < m)
    (hlast : c ≤ ‖(f lam)^[m] x‖)
    (hbefore : ∀ j, 1 ≤ j → j < m → 2 < ‖(f lam)^[j] x‖)
    (hg : IsMarkedInverseBranch lam m x r g) :
    let e := ‖deriv g ((f lam)^[m] x)‖
    0 < e ∧ e ≤ 1 / c := by
  let y := (f lam)^[m] x
  obtain ⟨hgu, hgi, hg0⟩ := hg
  have hy : y ∈ disk y r := Metric.mem_ball_self hr
  have hdg := (hgu.1.2 y hy).hasDerivAt
  have hd := (show HasDerivAt (f lam)^[m] _ (g y) by rw [show g y = x from hg0]; exact hasDerivAt_iterate lam m x).comp y hdg
  have hid : (f lam)^[m] ∘ g =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.ball_mem_nhds y hr] with v hv
    exact hgi hv
  have hprod : (∏ j ∈ Finset.range m, (f lam)^[j + 1] x) * deriv g y = 1 :=
    ((hd.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id y))
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_prod, norm_one] at hnorm
  have he : 0 < ‖deriv g y‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro hz
    rw [← hz, mul_zero] at hnorm
    norm_num at hnorm
  have hbound : c ≤ ∏ j ∈ Finset.range m, ‖(f lam)^[j + 1] x‖ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Finset.prod_range_succ]
    have hn : 1 ≤ ∏ j ∈ Finset.range n, ‖(f lam)^[j + 1] x‖ := by
      apply Finset.one_le_prod₀
      intro j hj
      exact (by norm_num : (1 : ℝ) ≤ 2).trans
        (hbefore (j + 1) (by omega) (by simpa using Finset.mem_range.mp hj)).le
    simpa only [one_mul] using mul_le_mul hn hlast hc.le (by positivity)
  refine ⟨he, (le_div_iff₀ hc).mpr ?_⟩
  rw [mul_comm, ← hnorm]
  exact mul_le_mul_of_nonneg_right hbound he.le

/-- A return near the upper mark transfers to the lower disk. Applying
the quarter theorem on small disks centered at the evaluation points gives
a uniform error bound for the transferred return. -/
private theorem transferred_return
    {F : ℂ → ℂ} {ζ ξ : ℕ → ℂ} {ζ₀ : ℂ} {ℓ d : ℕ → ℕ} {g : ℕ → ℂ → ℂ}
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hζ : Tendsto ζ atTop (𝓝 ζ₀))
    (hgu : ∀ k, UnivalentOn (disk (ζ k) R) (g k))
    (hgi : ∀ k, RightInvOn (g k) F^[ℓ k] (disk (ζ k) R))
    (he : ∀ k, 0 < ‖deriv (g k) (ζ k)‖)
    (hξ : ∀ᶠ k in atTop, ‖g k (ζ k) - ξ k‖ <
      r / 4 * ‖deriv (g k) (ζ k)‖)
    (hreturn : TendstoLocallyUniformlyOn
      (fun k v => (F^[d k] (ξ k + (‖deriv (g k) (ζ k)‖ : ℂ) * v) - ξ k) /
        (‖deriv (g k) (ζ k)‖ : ℂ)) id atTop (disk 0 r)) :
    ∃ ρ > 0, TendstoUniformlyOn (fun k => F^[d k]) id atTop (disk ζ₀ ρ) := by
  let e := fun k => ‖deriv (g k) (ζ k)‖
  obtain ⟨a, b, ha, hb, htwo⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let ρ := min (R / 8) (r / (8 * b))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ ≤ R / 8 := min_le_left ..
  have hρr : ρ * (8 * b) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hζ' : ∀ᶠ k in atTop, dist (ζ k) ζ₀ < ρ :=
    hζ (Metric.ball_mem_nhds _ hρ)
  have hret := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp
    hreturn (Metric.closedBall 0 (r / 2)) (Metric.closedBall_subset_ball (by linarith))
    (isCompact_closedBall 0 (r / 2))
  have hzero (k : ℕ) : ζ k ∈ Metric.closedBall (ζ k) (1 / 2 * R) :=
    Metric.mem_closedBall_self (by positivity)
  refine ⟨ρ, hρ, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  let η := min ε (R / 4)
  have hη : 0 < η := lt_min hε (by positivity)
  have hηR : η ≤ R / 4 := min_le_right ..
  have hηε : η ≤ ε := min_le_left ..
  filter_upwards [hζ', hξ, Metric.tendstoUniformlyOn_iff.mp hret (η * a / 4)
    (by positivity)] with k hkζ hkξ hkret z hz
  have hzd : dist z (ζ k) < 2 * ρ := by
    have hz' : dist z ζ₀ < ρ := hz
    linarith [dist_triangle z ζ₀ (ζ k), dist_comm ζ₀ (ζ k)]
  have hzhalf : z ∈ Metric.closedBall (ζ k) (1 / 2 * R) :=
    Metric.mem_closedBall.mpr (by linarith)
  have hzfull : z ∈ disk (ζ k) R := show dist z (ζ k) < R by linarith
  obtain ⟨hder, hquo⟩ := htwo (g k) (ζ k) R hR (hgu k) _ (hzero k) z hzhalf
  have hdist : ‖g k z - g k (ζ k)‖ ≤ (r / 4) * e k := by
    by_cases h : ζ k = z
    · rw [← h, sub_self, norm_zero]
      positivity
    · have hn : 0 < ‖z - ζ k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
      have hq := (hquo h).2
      rw [norm_div, div_le_iff₀ hn] at hq
      have hz' : ‖z - ζ k‖ ≤ 2 * ρ := by rw [← dist_eq_norm]; exact hzd.le
      calc
        _ ≤ b * e k * ‖z - ζ k‖ := hq
        _ = (b * ‖z - ζ k‖) * e k := by ring
        _ ≤ (r / 4) * e k := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left hz' hb.le]) (he k).le
  let v := (g k z - ξ k) / (e k : ℂ)
  have he₀ : (e k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he k).ne'
  have hnorme : ‖(e k : ℂ)‖ = e k := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (he k)]
  have hv : v ∈ Metric.closedBall (0 : ℂ) (r / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, show v = _ from rfl, norm_div, hnorme]
    apply (div_le_iff₀ (he k)).mpr
    change ‖g k z - ξ k‖ ≤ r / 2 * e k
    change ‖g k (ζ k) - ξ k‖ < r / 4 * e k at hkξ
    linarith [norm_sub_le_norm_sub_add_norm_sub (g k z) (g k (ζ k)) (ξ k)]
  have hvEq : ξ k + (e k : ℂ) * v = g k z := by
    dsimp [v]
    field_simp
    ring
  have herr := hkret v hv
  change dist v ((F^[d k] (ξ k + (e k : ℂ) * v) - ξ k) / (e k : ℂ)) < _ at herr
  rw [dist_comm, dist_eq_norm, hvEq, show v = _ from rfl, ← sub_div,
    sub_sub_sub_cancel_right, norm_div, hnorme, div_lt_iff₀ (he k)] at herr
  have hsub : disk z η ⊆ disk (ζ k) R := by
    intro u hu
    change dist u z < η at hu
    change dist u (ζ k) < R
    linarith [dist_triangle u z (ζ k)]
  have hquarter := quarter (g k) z η hη
    ⟨⟨Metric.isOpen_ball, fun u hu => (hgu k).1.2 u (hsub hu)⟩, (hgu k).2.mono hsub⟩
  have hmem : F^[d k] (g k z) ∈ disk (g k z) (η * ‖deriv (g k) z‖ / 4) := by
    change dist _ _ < _
    rw [dist_eq_norm]
    exact herr.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hder.1 hη.le])
  obtain ⟨u, hu, heq⟩ := hquarter hmem
  have heq' : u = F^[d k] z := calc
    u = F^[ℓ k] (g k u) := (hgi k (hsub hu)).symm
    _ = F^[ℓ k] (F^[d k] (g k z)) := congrArg _ heq
    _ = F^[d k] (F^[ℓ k] (g k z)) := (Function.Commute.iterate_iterate (Function.Commute.refl F) _ _) _
    _ = F^[d k] z := congrArg _ (hgi k hzfull)
  change dist z (F^[d k] z) < ε
  rw [← heq', dist_comm]
  exact (show dist u z < η from hu).trans_le hηε

open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CWidthDef Specs.YeChenExp.MAwayWidth

/-- The disk around a terminal mark fits in its complementary component
whenever the mark is sufficiently far from the horizontal strip. -/
private theorem width_zero_lower_bound {lam : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary lam Γ)
    {H : ℝ} (hstrip : ∀ w ∈ Γ, |w.im| ≤ H) {z : ℂ} {n : ℕ}
    {b : ℝ} (hb : 0 < b) (hfar : H + b ≤ |((f lam)^[n] z).im|) :
    (f lam)^[n] z ∉ Γ ∧ b ≤ additiveWidth lam Γ z n 0 0 := by
  let ξ := (f lam)^[n] z
  let U := connectedComponentIn Γᶜ ξ
  have hdisj : Metric.ball ξ b ⊆ Γᶜ := by
    intro v hv hvΓ
    have hm : |v.im - ξ.im| ≤ dist v ξ := by
      rw [dist_eq_norm]
      exact Complex.abs_im_le_norm (v - ξ)
    have ht : |ξ.im| ≤ |v.im| + |v.im - ξ.im| := by
      simpa only [sub_zero, abs_sub_comm, add_comm] using abs_sub_le ξ.im v.im 0
    exact (not_lt_of_ge hfar) (by linarith [hstrip v hvΓ, Metric.mem_ball.mp hv])
  have hξ := hdisj (Metric.mem_ball_self hb)
  have hξU : ξ ∈ U := mem_connectedComponentIn hξ
  have hball : Metric.ball ξ b ⊆ U :=
    (convex_ball ξ b).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hb) hdisj
  have hU : IsOpen U := hΓ.2.2.1.isOpen_compl.connectedComponentIn
  have hUproper : U ≠ univ := by
    obtain ⟨v, hv⟩ := hΓ.2.1
    intro heq
    have hvU : v ∈ U := heq ▸ mem_univ v
    exact (connectedComponentIn_subset Γᶜ ξ hvU) hv
  have hfront : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨⟨ξ, hξU⟩, hUproper⟩
  have hdist : b ≤ Metric.infDist ξ (frontier U) := (Metric.le_infDist hfront).mpr (by
    intro v hv
    by_contra! h
    have h' := hball (Metric.mem_ball.mpr ((dist_comm ξ v) ▸ h))
    exact Set.disjoint_left.mp disjoint_interior_frontier (hU.interior_eq.symm ▸ h') hv)
  have hwidth : additiveWidth lam Γ z n 0 0 = Specs.YeChenExp.Geometry.conformalRadius U ξ := by
    simp [additiveWidth, ξ, U]
    rfl
  rw [hwidth]
  exact ⟨hξ, hdist.trans (conformalRadius_boundary_bounds hU (hΓ.2.2.2.2.2 ξ hξ)
    hUproper hξU).1⟩

/-- The boundedness argument with its horizontal cut and moving-endpoint
return estimate supplied explicitly. -/
private theorem endpointLimitSet_bounded_of_awayWidth
    (hawayWidth : awayWidthReturn_type)
    (hclosed : endpointLimitSet_closed_type)
    (hforward : endpointLimitSet_forward_type)
    (hreturns : endpointLimitSet_returns_type)
    {lam : ℂ} {c : ℝ} (hlam : lam ≠ 0) (hJ : Specs.YeChenExp.Julia.J lam = univ)
    (hrep : ∀ p w, Specs.YeChenExp.Exp.PeriodicPoint lam p w →
      Specs.YeChenExp.Exp.Repelling lam p w)
    (hc : 0 < c) (hc' : c < 1 / 4)
    {Γ : Set ℂ} (hΓ : PuzzleBoundary lam Γ) (havoid : CentralOrbitAvoids lam Γ)
    {H : ℝ} (hstrip : ∀ w ∈ Γ, |w.im| ≤ H) :
    Bornology.IsBounded (Specs.YeChenExp.MEndpoint.endpointLimitSet lam c) := by
  let K := Specs.YeChenExp.MEndpoint.endpointLimitSet lam c
  have hKaway (w : ℂ) (hw : w ∈ K) : c ≤ ‖w‖ := by
    apply le_of_not_gt
    intro h
    exact (hclosed lam c hlam hc hc').2 hw (show dist w 0 < c from (dist_zero_right w).symm ▸ h)
  by_contra hbad
  obtain ⟨p, ℓ, ζ₀, hp, him, hζ⟩ := exists_large_points_before_entry hlam hc
    (hforward lam c hlam hJ hrep hc hc') hKaway
    (fun _ => endpointLimitSet_reaches_closedBall hreturns hlam hJ hrep hc hc') hbad
  let ζ := fun k => (f lam)^[ℓ k] (p k)
  let R := c / 4
  have hR : 0 < R := by positivity
  choose g hg using fun k => inverseBranch_before_entry (x := p k) hlam (ℓ k) R hR
    (by dsimp [R]; linarith [(hp k).2.2.2.1])
    (fun j _ hj => (hp k).2.2.1 j hj)
  let e := fun k => ‖deriv (g k) (ζ k)‖
  have he (k : ℕ) : 0 < e k ∧ e k ≤ 1 / c :=
    inverseBranch_scale hc hR (hp k).2.1 (hp k).2.2.2.1
      (fun j _ hj => (hp k).2.2.1 j hj) (hg k)
  let t := fun k : ℕ => ((k : ℝ) + 1)⁻¹
  have htpos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have htle (k : ℕ) : t k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose z n hn hzaway hzclose hs using fun k =>
    endpointLimitSet_approximate hc (hp k).1 (mul_pos (he k).1 (htpos k)) k
  let ξ := fun k => (f lam)^[n k] (z k)
  have hclose₀ : Tendsto (fun k => e k * t k) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => (1 / c) * t k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => mul_nonneg (he k).1.le (htpos k).le)
      (fun k => mul_le_mul_of_nonneg_right (he k).2 (htpos k).le)
  have hs₀ : Tendsto (fun k => (truncatedInverseRadius lam (n k) (z k)).toReal)
      atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hclose₀
        (fun _ => ENNReal.toReal_nonneg) (fun k => (hs k).le)
  have hξim : Tendsto (fun k => |(ξ k).im|) atTop atTop := by
    have hdiff (k : ℕ) : |(p k).im| ≤ |(ξ k).im| + 1 / c := by
      have hi : |(p k).im - (ξ k).im| ≤ ‖ξ k - p k‖ := by
        rw [abs_sub_comm]
        exact Complex.abs_im_le_norm (ξ k - p k)
      have hall := abs_sub_le (p k).im (ξ k).im 0
      rw [sub_zero, sub_zero] at hall
      have hb := mul_le_of_le_one_right (he k).1.le (htle k)
      linarith [hzclose k, (he k).2]
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [tendsto_atTop.mp him (b + 1 / c)] with k hk
    linarith [hdiff k]
  let C := 1 / c
  have hC : 0 < C := by positivity
  have hwide : Tendsto (fun k => additiveWidth lam Γ (z k) (n k) 0 0 / e k)
      atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    let B := max 1 (b * C)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
    filter_upwards [tendsto_atTop.mp hξim (H + B)] with k hk
    apply (le_div_iff₀ (he k).1).mpr
    refine le_trans ?_ (width_zero_lower_bound hΓ hstrip hB hk).2
    exact (mul_le_mul_of_nonneg_right (le_max_right 0 b) (he k).1.le).trans <|
      (mul_le_mul_of_nonneg_left (he k).2 (le_max_left 0 b)).trans (by
        dsimp [B]
        rw [max_mul_of_nonneg _ _ hC.le, zero_mul]
        exact max_le (zero_le_one.trans (le_max_left ..)) (le_max_right ..))
  have haw : ∀ᶠ k in atTop, AwaySegment lam Γ (c / 2) (z k) (n k) ∧
      0 < e k ∧ e k ≤ C := by
    filter_upwards [tendsto_atTop.mp hξim (H + 1)] with k hk
    exact ⟨⟨(width_zero_lower_bound hΓ hstrip zero_lt_one hk).1, hzaway k⟩, he k⟩
  obtain ⟨r, hr, hreturn⟩ := hawayWidth lam Γ (c / 2) C hΓ havoid
    (by rw [hJ]; exact mem_univ _) (by positivity) hC
  have hsbound : ∀ᶠ k in atTop, (truncatedInverseRadius lam (n k) (z k)).toReal ≤
      C * e k := Eventually.of_forall fun k => (hs k).le.trans (by
    rw [mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (he k).1.le
    exact (htle k).trans ((le_div_iff₀ hc).mpr (by linarith)))
  obtain ⟨d, _, hd, _, hlocal, _⟩ := hreturn z n e haw hwide
    (Or.inr ⟨hs₀, hsbound⟩)
  have hξ : ∀ᶠ k in atTop, ‖g k (ζ k) - ξ k‖ < r / 4 * e k := by
    filter_upwards [ht.eventually_lt_const (show 0 < r / 4 by positivity)] with k hk
    have hgk : g k (ζ k) = p k := (hg k).2.2
    rw [hgk, norm_sub_rev]
    exact (hzclose k).trans (by rw [mul_comm]; exact mul_lt_mul_of_pos_right hk (he k).1)
  obtain ⟨ρ, hρ, hlim⟩ := transferred_return hR hr hζ
    (fun k => (hg k).1) (fun k => (hg k).2.1) (fun k => (he k).1) hξ hlocal
  let D := fun k => max 1 (d k)
  have hD (k : ℕ) : 0 < D k := zero_lt_one.trans_le (le_max_left ..)
  have heq : (fun k => (f lam)^[d k]) =ᶠ[atTop] fun k => (f lam)^[D k] := by
    filter_upwards [hd] with k hk
    rw [show D k = d k from max_eq_right hk.1]
  have hlimD : TendstoUniformlyOn (fun k => (f lam)^[D k]) id atTop (disk ζ₀ ρ) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [heq, Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with k hk h z hz
    rw [← hk]
    exact h z hz
  exact no_identity_limit_of_julia_eq_univ lam hlam hJ ζ₀ ρ hρ D hD
    hlimD.tendstoLocallyUniformlyOn

private theorem exists_horizontal_cut
    (htwo : Specs.YeChenExp.TwoBands.two_bands_type) {lam : ℂ} (hlam : lam ≠ 0) :
    ∃ (Γ : Set ℂ) (H : ℝ), PuzzleBoundary lam Γ ∧ CentralOrbitAvoids lam Γ ∧
      ∀ w ∈ Γ, |w.im| ≤ H := by
  obtain ⟨_, _, _, _, _, _, k, _, hΓ, havoid, _⟩ :=
    htwo hlam (∅ : Set ℂ) isCompact_empty
  refine ⟨Specs.YeChenExp.TwoBands.highBandBoundary lam k,
    2 * Real.pi + |2 * Real.pi * (k : ℝ)|, hΓ, havoid, ?_⟩
  intro w hw
  have hwband := Set.mem_iInter.mp hw 0
  change w ∈ id '' Specs.YeChenExp.HighFixed.highFixedBand k at hwband
  rw [image_id] at hwband
  have him : |w.im - 2 * Real.pi * (k : ℝ)| ≤ 2 * Real.pi := hwband.2
  exact (by simpa only [sub_zero] using abs_sub_le w.im (2 * Real.pi * (k : ℝ)) 0 :
    |w.im| ≤ |w.im - 2 * Real.pi * (k : ℝ)| + |2 * Real.pi * (k : ℝ)|).trans
      (add_le_add him le_rfl)

/-- The endpoint limit set of the away-from-zero segments is compact. -/
theorem endpointLimitSet_compact : endpointLimitSet_compact_type := by
  intro lam c hlam hJ hrep hc hc'
  obtain ⟨Γ, H, hΓ, havoid, hstrip⟩ := exists_horizontal_cut two_bands hlam
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨(endpointLimitSet_closed lam c hlam hc hc').1,
      endpointLimitSet_bounded_of_awayWidth awayWidthReturn endpointLimitSet_closed
        endpointLimitSet_forward endpointLimitSet_returns hlam hJ hrep hc hc'
        hΓ havoid hstrip⟩

/-- The exponential map sends the endpoint limit set onto itself. -/
theorem endpointLimitSet_image_eq : endpointLimitSet_image_eq_type :=
  endpointLimitSet_image_eq_of_compact endpointLimitSet_forward
    endpointLimitSet_aperiodic_recurrent endpointLimitSet_compact

end YeChenExp
