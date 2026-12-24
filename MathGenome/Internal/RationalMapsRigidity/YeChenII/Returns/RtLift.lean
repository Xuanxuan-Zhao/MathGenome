import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalHolomorphicInverse
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Set Metric Function Filter
open scoped Topology ContDiff

namespace YeChenII

open RtCylDataSpec
open D12Complex (HolomorphicOn sphereFinite sphereFinite_injective finiteChart)

private lemma ball_step {a z v : ℂ} {R s T : ℝ}
    (hz : z ∈ ball a R) (hv : ‖v - z‖ ≤ s) (h : R + s ≤ T) :
    v ∈ ball a T := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have he : v - a = (v - z) + (z - a) := by ring
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma window_deriv_ne {W : ℂ → ℂ} {v d : ℂ}
    (hb : ‖deriv W v / d - 1‖ ≤ (1 : ℝ) / 4) :
    deriv W v ≠ 0 := by
  intro h
  rw [h, zero_div, zero_sub, norm_neg, norm_one] at hb
  norm_num at hb

private lemma window_secant {W : ℂ → ℂ} {a v z d : ℂ}
    (hW : HolomorphicOn (ball a 10) W) (hd : d ≠ 0)
    (hD : ∀ u ∈ ball a 10, ‖deriv W u / d - 1‖ ≤ (1 : ℝ) / 4)
    (hz : z ∈ ball a 10) (hv : v ∈ ball a 10) :
    (3 / 4 : ℝ) * ‖v - z‖ * ‖d‖ ≤ ‖W v - W z‖ := by
  let E : ℂ → ℂ := fun u => W u / d - u
  have hE (u : ℂ) (hu : u ∈ ball a 10) :
      HasDerivAt E (deriv W u / d - 1) u :=
    (((hW.2 u hu).hasDerivAt).div_const d).sub (hasDerivAt_id u)
  have hm := (convex_ball a (10 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hE u hu).differentiableAt)
    (fun u hu => by rw [(hE u hu).deriv]; exact hD u hu) hz hv
  have hEq : E v - E z = (W v - W z) / d - (v - z) := by
    dsimp [E]
    ring
  rw [hEq] at hm
  have h₂ := norm_sub_norm_le (v - z) ((W v - W z) / d)
  rw [norm_sub_rev (v - z) ((W v - W z) / d), norm_div] at h₂
  apply (le_div_iff₀ (norm_pos_iff.mpr hd)).mp
  linarith

private lemma circle_lift {W : ℂ → ℂ} {a z d b : ℂ} {τ : ℝ}
    (hW : HolomorphicOn (ball a 10) W) (hi : InjOn W (ball a 10))
    (hd : d ≠ 0) (hD : ∀ u ∈ ball a 10, ‖deriv W u / d - 1‖ ≤ (1 : ℝ) / 4)
    (hz : z ∈ ball a 7) (hτ : 0 < τ) (hsmall : τ < 1 / 100)
    (hb : ‖b - W z‖ ≤ τ * ‖d‖) :
    ∃ v, ‖v - z‖ < 2 * τ ∧ W v = b ∧ deriv W v ≠ 0 := by
  have hsub : closedBall z (2 * τ) ⊆ ball a 10 := by
    intro v hv
    exact ball_step hz (by simpa [dist_eq_norm] using hv) (by linarith)
  have hz' := hsub (mem_closedBall_self (by positivity))
  let f := fun v => W v - W z
  let g := fun v => W v - b
  have hf : HolomorphicOn (ball a 10) f :=
    ⟨hW.1, fun u hu => (hW.2 u hu).sub_const _⟩
  have hg : HolomorphicOn (ball a 10) g :=
    ⟨hW.1, fun u hu => (hW.2 u hu).sub_const _⟩
  obtain ⟨_, s, t, hs, ht, hcount⟩ :=
    D12Complex.Rouche.circle (ball a 10) z (2 * τ) f g (by positivity) hf hg hsub (by
      intro v hv
      have hv' := hsub (sphere_subset_closedBall hv)
      have hlower := window_secant hW hd hD hz' hv'
      rw [mem_sphere, dist_eq_norm] at hv
      rw [hv] at hlower
      have he : g v - f v = -(b - W z) := by dsimp [f, g]; ring
      rw [he, norm_neg]
      have hpos := mul_pos hτ (norm_pos_iff.mpr hd)
      change ‖b - W z‖ < ‖W v - W z‖
      nlinarith)
  have hzs : z ∈ ball z (2 * τ) := mem_ball_self (by positivity)
  have hs' : s = {z} := by
    ext v
    rw [hs, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, he⟩
      exact hi (hsub (ball_subset_closedBall hv)) hz' (sub_eq_zero.mp he)
    · rintro rfl
      exact ⟨hzs, sub_self _⟩
  have hord : analyticOrderNatAt f z = 1 := by
    unfold analyticOrderNatAt
    have ha := (Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (eventually_of_mem (isOpen_ball.mem_nhds hz') (fun u hu => hW.2 u hu)))
    rw [ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (window_deriv_ne (hD z hz'))]
    rfl
  rw [hs', Finset.sum_singleton, hord] at hcount
  have htne : t.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hcount
    omega
  obtain ⟨v, hv⟩ := htne
  obtain ⟨hv', he⟩ := (ht v).1 hv
  have ht' : t = {v} := by
    ext w
    rw [ht, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwzero⟩
      exact hi (hsub (ball_subset_closedBall hw)) (hsub (ball_subset_closedBall hv'))
        ((sub_eq_zero.mp hwzero).trans (sub_eq_zero.mp he).symm)
    · rintro rfl
      exact ⟨hv', he⟩
  rw [ht', Finset.sum_singleton] at hcount
  have hfinite : analyticOrderAt g v ≠ ⊤ := by
    intro h
    simp [analyticOrderNatAt, h] at hcount
  have horder : analyticOrderAt g v = 1 := by
    rw [← Nat.cast_analyticOrderNatAt hfinite, ← hcount]
    rfl
  have ha : AnalyticAt ℂ g v := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (eventually_of_mem (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hv')))
      (fun w hw => hg.2 w hw))
  have hsimp : analyticOrderAt (deriv g) v = 0 :=
    (analyticOrderAt_deriv_eq_iff ha he (n := 0)).mp (by simpa using horder)
  have hgne := ha.deriv.analyticOrderAt_eq_zero.mp hsimp
  have hdg : deriv g v = deriv W v :=
    (((hW.2 v (hsub (ball_subset_closedBall hv'))).hasDerivAt).sub_const b).deriv
  rw [hdg] at hgne
  exact ⟨v, by simpa [dist_eq_norm] using hv', sub_eq_zero.mp he, hgne⟩

private lemma center_window {r : CylinderReturn} {C : CylinderData} {ε : ℝ}
    (hval : CylinderWindowValueBound r C 10 ε)
    (hε : ε ≤ 1 / 4)
    (hstop : ∀ y ∈ C.heights.withEnds, CylinderStopLongReturnBound r C.τ (C.center y))
    {y : ℝ} (hy : y ∈ C.heights.withEnds) {z : ℂ} (hz : z ∈ ball (C.graph y) 7)
    (hd : C.step r y ≠ 0) :
    r.iterate r.h (C.W z) ∈ finiteChart.source ∧
      ‖r.finiteIterate r.h (C.W z) - C.W z‖ ≤ C.τ * ‖C.step r y‖ := by
  let u := C.inverseChart r y (C.W z)
  have h₀ : ‖z - C.graph y‖ < 7 := by simpa [dist_eq_norm] using hz
  have hb : z - C.graph y ∈ closedBall (0 : ℂ) 10 := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have he := hval y hy _ hb
  rw [show C.graph y + (z - C.graph y) = z by ring] at he
  have hu : u ∈ closedBall (0 : ℂ) 100 := by
    rw [mem_closedBall, dist_zero_right]
    have ht := norm_sub_norm_le u (z - C.graph y)
    change ‖u - (z - C.graph y)‖ ≤ ε at he
    linarith
  have hEq : C.center y + C.step r y * u = C.W z := by
    have hu' : C.step r y * u = C.W z - C.center y := by
      dsimp [u, CylinderData.inverseChart]
      field_simp
    rw [hu']
    ring
  have hh := hstop y hy u hu
  change r.iterate r.h (C.center y + C.step r y * u) ∈ finiteChart.source ∧ _ at hh
  change _ ∧ ‖r.finiteIterate r.h (C.center y + C.step r y * u) -
    (C.center y + C.step r y * u)‖ ≤ C.τ * ‖C.step r y‖ at hh
  rwa [hEq] at hh

private lemma finite_iterate_diff (r : CylinderReturn) {W : ℂ → ℂ} {z : ℂ}
    (hW : DifferentiableAt ℂ W z)
    (hf : r.iterate r.h (W z) ∈ finiteChart.source) :
    DifferentiableAt ℂ (fun v => r.finiteIterate r.h (W v)) z := by
  obtain ⟨F, hF⟩ := rat_iterate r.affineMap.map r.h
  have hH := rat_holomorphic F
  rw [hF] at hH
  have hP := D12Complex.sphereHolomorphicOn_chart univ _
    hH .finite
  have hAt := hP.2 (W z) (by simp)
  have ha := D12Complex.planeSphereHolomorphicAt_finite hAt hf
  exact ha.differentiableAt.comp z hW

private lemma local_lift_holomorphic {W B q : ℂ → ℂ} {a : ℂ} {s : ℝ}
    (hW : HolomorphicOn (ball a 10) W) (hi : InjOn W (ball a 10))
    (hs : 7 + s ≤ 10)
    (hB : HolomorphicOn (ball a 7) B)
    (hq : ∀ z ∈ ball a 7, ‖q z - z‖ < s ∧ W (q z) = B z ∧ deriv W (q z) ≠ 0) :
    HolomorphicOn (ball a 7) q := by
  refine ⟨isOpen_ball, fun z hz => ?_⟩
  obtain ⟨hqnorm, hqeq, hqd⟩ := hq z hz
  have hqmem := ball_step hz hqnorm.le hs
  obtain ⟨U, V, inv, hU, hV, hsub, hpair, _, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse _ W (q z) hW hqmem hqd
  have hVz : B z ∈ V := hqeq ▸ hV
  have hinv := (hpair.2.1.2 _ hVz).comp z (hB.2 _ hz)
  apply hinv.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz,
    (hB.2 _ hz).continuousAt.eventually_mem (hpair.2.1.1.mem_nhds hVz)] with w hw hwV
  symm
  exact hi (hsub (hpair.2.2.2.1 hwV))
    (ball_step hw (hq w hw).1.le hs)
    ((hpair.2.2.2.2.2 hwV).trans (hq w hw).2.1.symm)

private lemma withEnds_convex (J : CylinderInterval) : Convex ℝ J.withEnds := by
  apply (convex_iff_ordConnected.mpr _)
  refine ⟨fun x hx y hy z hz => ?_⟩
  exact ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr hz.1),
    (EReal.coe_le_coe_iff.mpr hz.2).trans hy.2⟩

private lemma graph_slope {C : CylinderData}
    (hx : ContDiffOn ℝ ∞ C.x₀ C.heights.withEnds)
    (hd : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| < 1 / 10)
    {y y' : ℝ} (hy : y ∈ C.heights.withEnds) (hy' : y' ∈ C.heights.withEnds) :
    |C.x₀ y' - C.x₀ y| ≤ (1 / 10 : ℝ) * |y' - y| := by
  simpa only [Real.norm_eq_abs] using
    (withEnds_convex C.heights).norm_image_sub_le_of_norm_derivWithin_le
      (hx.differentiableOn (by simp)) (fun z hz => by rw [Real.norm_eq_abs]; exact (hd z hz).le)
      hy hy'

private lemma graph_re (C : CylinderData) (y : ℝ) : (C.graph y).re = C.x₀ y := by
  simp [CylinderData.graph, Complex.mul_re]

private lemma graph_im (C : CylinderData) (y : ℝ) : (C.graph y).im = y := by
  simp [CylinderData.graph, Complex.mul_im]

private lemma height_dist {C : CylinderData} {z : ℂ} {y R : ℝ}
    (hz : z ∈ ball (C.graph y) R) : |z.im - y| < R := by
  have hb := Complex.abs_im_le_norm (z - C.graph y)
  rw [Complex.sub_im, graph_im] at hb
  exact hb.trans_lt (by simpa [dist_eq_norm] using hz)

private lemma graph_ball_of_parts {C : CylinderData} {z : ℂ} {y R : ℝ}
    (h : |z.re - C.x₀ y| + |z.im - y| < R) : z ∈ ball (C.graph y) R := by
  rw [mem_ball, dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simpa only [Complex.sub_re, Complex.sub_im, graph_re, graph_im] using h

private lemma representative (z : ℂ) (x : ℝ) : ∃ j : ℤ, |(z + (j : ℂ)).re - x| < 1 := by
  refine ⟨⌊x - z.re⌋, ?_⟩
  simp only [Complex.add_re, Complex.intCast_re]
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le (x - z.re), Int.lt_floor_add_one (x - z.re)]

private lemma strip_open (J : CylinderInterval) (R : ℝ) : IsOpen (J.strip R) := by
  exact (isOpen_lt continuous_const
    (continuous_coe_real_ereal.comp (Complex.continuous_im.add continuous_const))).inter
    (isOpen_lt (continuous_coe_real_ereal.comp (Complex.continuous_im.sub continuous_const))
      continuous_const)

private lemma strip_of_height {J : CylinderInterval} {z : ℂ} {y R : ℝ}
    (hy : y ∈ J.withEnds) (h : |z.im - y| < R) : z ∈ J.strip R := by
  obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.mp h
  exact ⟨hy.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)),
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hy.2⟩

private lemma strip_height {J : CylinderInterval} {z : ℂ}
    (hJ : (0 : ℝ) ∈ J.interior) (hz : z ∈ J.strip 4) :
    ∃ y ∈ J.withEnds, |z.im - y| < 4 := by
  by_cases h₁ : (z.im : EReal) < J.lower
  · have hco := EReal.coe_toReal (ne_top_of_lt hJ.1) (ne_bot_of_gt h₁)
    refine ⟨J.lower.toReal, ⟨hco.ge, hco.le.trans (hJ.1.trans hJ.2).le⟩, ?_⟩
    have h₁' : (z.im : EReal) < (J.lower.toReal : EReal) := by rwa [hco]
    have hl : (J.lower.toReal : EReal) < ((z.im + 4 : ℝ) : EReal) := by rw [hco]; exact hz.1
    have hd := EReal.coe_lt_coe_iff.mp h₁'
    have hlt := EReal.coe_lt_coe_iff.mp hl
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  · by_cases h₂ : J.upper < (z.im : EReal)
    · have hco := EReal.coe_toReal (ne_top_of_lt h₂) (ne_bot_of_gt hJ.2)
      refine ⟨J.upper.toReal, ⟨(hJ.1.trans hJ.2).le.trans hco.ge, hco.le⟩, ?_⟩
      have hu : (J.upper.toReal : EReal) < (z.im : EReal) := by rwa [hco]
      have hl : ((z.im - 4 : ℝ) : EReal) < (J.upper.toReal : EReal) := by rw [hco]; exact hz.2
      have hd := EReal.coe_lt_coe_iff.mp hu
      have hlt := EReal.coe_lt_coe_iff.mp hl
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    · exact ⟨z.im, ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩, by norm_num⟩

private lemma translate_ball_segment {δ : ℂ → ℂ} {a z : ℂ} {R : ℝ}
    (hper : ∀ v ∈ ball a R, v + 1 ∈ ball a R → δ (v + 1) = δ v)
    {j : ℤ} (hz : z ∈ ball a R) (hj : z + (j : ℂ) ∈ ball a R) :
    δ (z + (j : ℂ)) = δ z := by
  have hn (w : ℂ) (n : ℕ) (hw : w ∈ ball a R) (hw' : w + (n : ℂ) ∈ ball a R) :
      δ (w + (n : ℂ)) = δ w := by
    have hm (m : ℕ) (hle : m ≤ n) : w + (m : ℂ) ∈ ball a R := by
      by_cases he : n = 0
      · have : m = 0 := by omega
        simp [this, hw]
      · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
        have hcoef : (m : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hnpos).mpr (by exact_mod_cast hle)⟩
        have ht := (convex_ball a R).add_smul_sub_mem hw hw' hcoef
        rw [show w + (n : ℂ) - w = (n : ℂ) by ring, Complex.real_smul] at ht
        push_cast at ht
        convert ht using 1
        field_simp
    suffices hh : ∀ m : ℕ, m ≤ n → δ (w + (m : ℂ)) = δ w from hh n le_rfl
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hle
      have hp := hper _ (hm m (by omega)) (by simpa [Nat.cast_succ, add_assoc] using hm (m+1) hle)
      simpa [Nat.cast_succ, add_assoc] using hp.trans (ih (by omega))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using hn z n hz hj
  · push_cast at hj ⊢
    have he : z + -(n : ℂ) + (n : ℂ) = z := by ring
    have := hn (z + -(n : ℂ)) n hj (he.symm ▸ hz)
    rwa [he, eq_comm] at this

private lemma lift_locally (r : CylinderReturn) (C : CylinderData) (ε : ℝ)
    (hε : ε ≤ 1 / 4) (hτ : 0 < C.τ) (hsmall : C.τ < 1 / 100)
    (hgraph : CylinderGraph r C) (hwin : FixedCylinderWindows r C ε)
    (hstop : ∀ y ∈ C.heights.withEnds, CylinderStopLongReturnBound r C.τ (C.center y)) :
    ∃ δ : ℂ → ℂ, ∀ y ∈ C.heights.withEnds,
      HolomorphicOn (ball (C.graph y) 7) δ ∧
      (∀ z ∈ ball (C.graph y) 7,
        (∃! v : ℂ, ‖v - z‖ ≤ 2 * C.τ ∧
          r.iterate r.h (C.W z) = sphereFinite (C.W v)) ∧
        ‖δ z‖ < 2 * C.τ ∧
        r.iterate r.h (C.W z) = sphereFinite (C.W (z + δ z)) ∧
        deriv C.W (z + δ z) ≠ 0) ∧
      ∀ z ∈ ball (C.graph y) 7, z + 1 ∈ ball (C.graph y) 7 →
        δ (z + 1) = δ z := by
  classical
  let B : ℂ → ℂ := fun z => r.finiteIterate r.h (C.W z)
  have hW (y : ℝ) (hy : y ∈ C.heights.withEnds) : HolomorphicOn (ball (C.graph y) 10) C.W :=
    ⟨isOpen_ball, fun _ hz => hwin.1.1.2 _ ((hwin.1.2 y hy).1 (ball_subset_closedBall hz))⟩
  have hI (y : ℝ) (hy : y ∈ C.heights.withEnds) : InjOn C.W (ball (C.graph y) 10) :=
    (hwin.1.2 y hy).2.mono ball_subset_closedBall
  have hD (y : ℝ) (hy : y ∈ C.heights.withEnds) (z : ℂ) (hz : z ∈ ball (C.graph y) 10) :
      ‖deriv C.W z / C.step r y - 1‖ ≤ (1 : ℝ) / 4 := by
    have hh := hwin.2.2.1 y hy (z - C.graph y) (by
      have hm := ball_subset_closedBall hz
      simpa [dist_eq_norm] using hm)
    rw [show C.graph y + (z - C.graph y) = z by ring] at hh
    exact hh.trans hε
  have hs (y : ℝ) (hy : y ∈ C.heights.withEnds) (z : ℂ) (hz : z ∈ ball (C.graph y) 7) :=
    center_window hwin.2.1 hε hstop hy hz (hgraph.2.2.2.2.2.2.2.2.2.2.2.2 y hy).2.2
  have hfinite (y : ℝ) (hy : y ∈ C.heights.withEnds) (z : ℂ) (hz : z ∈ ball (C.graph y) 7) :
      r.iterate r.h (C.W z) = sphereFinite (B z) :=
    (finiteChart.left_inv (hs y hy z hz).1).symm
  have hroot (y : ℝ) (hy : y ∈ C.heights.withEnds) (z : ℂ) (hz : z ∈ ball (C.graph y) 7) :
      ∃ v, ‖v - z‖ < 2 * C.τ ∧ C.W v = B z ∧ deriv C.W v ≠ 0 := by
    exact circle_lift (hW y hy) (hI y hy)
      (hgraph.2.2.2.2.2.2.2.2.2.2.2.2 y hy).2.2 (hD y hy) hz hτ hsmall (hs y hy z hz).2
  let q (z : ℂ) : ℂ :=
    if hg : ∃ y ∈ C.heights.withEnds, z ∈ ball (C.graph y) 7
    then (hroot hg.choose hg.choose_spec.1 z hg.choose_spec.2).choose else z
  have hq (y : ℝ) (hy : y ∈ C.heights.withEnds) (z : ℂ) (hz : z ∈ ball (C.graph y) 7) :
      ‖q z - z‖ < 2 * C.τ ∧ C.W (q z) = B z ∧ deriv C.W (q z) ≠ 0 := by
    let hg : ∃ y ∈ C.heights.withEnds, z ∈ ball (C.graph y) 7 := ⟨y, hy, hz⟩
    simpa only [q, dite_eq_left hg] using (hroot hg.choose hg.choose_spec.1 z hg.choose_spec.2).choose_spec
  have hqs (y : ℝ) (hy : y ∈ C.heights.withEnds) (z : ℂ) (hz : z ∈ ball (C.graph y) 7) :
      r.iterate r.h (C.W z) = sphereFinite (C.W (q z)) := by
    rw [(hq y hy z hz).2.1]
    exact hfinite y hy z hz
  let δ : ℂ → ℂ := fun z => q z - z
  refine ⟨δ, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · have hB : HolomorphicOn (ball (C.graph y) 7) B :=
      ⟨isOpen_ball, fun z hz => finite_iterate_diff r
        (hW y hy |>.2 z (ball_step hz (by simp : ‖z-z‖ ≤ 0) (by norm_num)))
        (hs y hy z hz).1⟩
    have hqhol := local_lift_holomorphic (hW y hy) (hI y hy) (by linarith) hB (hq y hy)
    exact ⟨isOpen_ball, fun z hz => (hqhol.2 z hz).sub differentiableAt_id⟩
  · intro z hz
    have hqeq : z + δ z = q z := by dsimp [δ]; ring
    refine ⟨⟨q z, ⟨(hq y hy z hz).1.le, hqs y hy z hz⟩, ?_⟩,
      (hq y hy z hz).1, ?_, ?_⟩
    · intro v hv
      exact hI y hy (ball_step hz hv.1 (by linarith))
        (ball_step hz (hq y hy z hz).1.le (by linarith))
        (sphereFinite_injective (hv.2.symm.trans (hqs y hy z hz)))
    · rw [hqeq]
      exact hqs y hy z hz
    · rw [hqeq]
      exact (hq y hy z hz).2.2
  · intro z hz hz'
    have hz9 := ball_step hz (by simp : ‖z-z‖ ≤ 0) (by norm_num : (7 : ℝ) + 0 ≤ 9)
    have hq9 := ball_step hz (hq y hy z hz).1.le (by linarith : 7 + 2 * C.τ ≤ 9)
    have ht := (hwin.2.2.2.1 y hy z hz9).2.2
    have htq := (hwin.2.2.2.1 y hy (q z) hq9).2.2
    have hleft := hqs y hy (z + 1) hz'
    have hright := hqs y hy z hz
    have hc := ((Function.Commute.refl r.affineMap.map.val).iterate_iterate r.h r.k) (sphereFinite (C.W z))
    change r.iterate r.h (C.W (z + 1)) = _ at hleft
    unfold CylinderReturn.iterate at ht htq hleft hright
    rw [ht, hright, htq, hleft] at hc
    have hqball := ball_step hz' (hq y hy _ hz').1.le (by linarith : 7 + 2 * C.τ ≤ 10)
    have hqball' := ball_step hz' (show ‖(q z + 1) - (z + 1)‖ ≤ 2 * C.τ by
      rw [show q z + 1 - (z + 1) = q z - z by ring]
      exact (hq y hy z hz).1.le) (by linarith : 7 + 2 * C.τ ≤ 10)
    have he := hI y hy hqball hqball' (sphereFinite_injective hc)
    dsimp [δ]
    rw [he]
    ring

private lemma extend_lift {C : CylinderData} {δ : ℂ → ℂ}
    (hJ : (0 : ℝ) ∈ C.heights.interior)
    (hx : ContDiffOn ℝ ∞ C.x₀ C.heights.withEnds)
    (hd : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| < 1 / 10)
    (hhol : ∀ y ∈ C.heights.withEnds, HolomorphicOn (ball (C.graph y) 7) δ)
    (hper : ∀ y ∈ C.heights.withEnds, ∀ z ∈ ball (C.graph y) 7,
      z + 1 ∈ ball (C.graph y) 7 → δ (z + 1) = δ z)
    (hnorm : ∀ y ∈ C.heights.withEnds, ∀ z ∈ ball (C.graph y) 7, ‖δ z‖ ≤ 2 * C.τ) :
    ∃ Δ : ℂ → ℂ,
      (∀ y ∈ C.heights.withEnds, EqOn Δ δ (ball (C.graph y) 5 ∩ C.heights.strip 4)) ∧
      CylinderLiftOnStrip {C with Δ := Δ} ∧
      CylinderLiftDerivativeBound {C with Δ := Δ} 2 := by
  classical
  let P (z : ℂ) (j : ℤ) := ∃ y ∈ C.heights.withEnds, z + (j : ℂ) ∈ ball (C.graph y) 5
  have hex (z : ℂ) (hz : z ∈ C.heights.strip 4) : ∃ j, P z j := by
    obtain ⟨y, hy, hdist⟩ := strip_height hJ hz
    obtain ⟨j, hj⟩ := representative z (C.x₀ y)
    refine ⟨j, y, hy, graph_ball_of_parts ?_⟩
    simpa only [Complex.add_im, Complex.intCast_im, add_zero] using
      (show |(z + (j : ℂ)).re - C.x₀ y| + |z.im - y| < 5 by linarith)
  have hsame (z : ℂ) (j k : ℤ) (hj : P z j) (hk : P z k) :
      δ (z + (j : ℂ)) = δ (z + (k : ℂ)) := by
    obtain ⟨y, hy, hj⟩ := hj
    obtain ⟨t, ht, hk⟩ := hk
    have hjim : |z.im - y| < 5 := by simpa using height_dist hj
    have hkim : |z.im - t| < 5 := by simpa using height_dist hk
    have hyt : |t - y| < 10 := by
      rw [show t - y = -(z.im - t) + (z.im - y) by ring]
      exact (abs_add_le ..).trans_lt (by rw [abs_neg]; linarith)
    have hxt := (graph_slope hx hd hy ht).trans_lt
      (show (1 / 10 : ℝ) * |t - y| < 1 by linarith)
    obtain ⟨i, hi⟩ := representative z (C.x₀ y)
    have hiy : z + (i : ℂ) ∈ ball (C.graph y) 7 := by
      apply graph_ball_of_parts
      simp only [Complex.add_im, Complex.intCast_im, add_zero]
      linarith
    have hit : z + (i : ℂ) ∈ ball (C.graph t) 7 := by
      apply graph_ball_of_parts
      simp only [Complex.add_im, Complex.intCast_im, add_zero]
      have hr : |(z + (i : ℂ)).re - C.x₀ t| < 2 := by
        rw [show (z + (i : ℂ)).re - C.x₀ t =
          ((z + (i : ℂ)).re - C.x₀ y) + -(C.x₀ t - C.x₀ y) by ring]
        exact (abs_add_le ..).trans_lt (by rw [abs_neg]; linarith)
      linarith
    have hh (u : ℝ) (hu : u ∈ C.heights.withEnds) (n : ℤ)
        (hn : z + (n : ℂ) ∈ ball (C.graph u) 5)
        (hiu : z + (i : ℂ) ∈ ball (C.graph u) 7) :
        δ (z + (i : ℂ)) = δ (z + (n : ℂ)) := by
      have he : (z + (n : ℂ)) + ((i - n : ℤ) : ℂ) = z + (i : ℂ) := by push_cast; ring
      have hnb := ball_step hn (by simp : ‖(z + (n : ℂ)) - (z + (n : ℂ))‖ ≤ 0)
        (by norm_num : (5 : ℝ) + 0 ≤ 7)
      exact he ▸ translate_ball_segment (hper u hu) hnb (he.symm ▸ hiu)
    exact (hh y hy j hj hiy).symm.trans (hh t ht k hk hit)
  let Δ (z : ℂ) : ℂ := if h : ∃ j, P z j then δ (z + (h.choose : ℂ)) else 0
  have hΔ (z : ℂ) (j : ℤ) (hj : P z j) : Δ z = δ (z + (j : ℂ)) := by
    let h : ∃ j, P z j := ⟨j, hj⟩
    rw [show Δ z = δ (z + (h.choose : ℂ)) by simp only [Δ, dite_eq_left h]]
    exact hsame z _ j h.choose_spec hj
  have hagree (y : ℝ) (hy : y ∈ C.heights.withEnds) :
      EqOn Δ δ (ball (C.graph y) 5 ∩ C.heights.strip 4) := by
    intro z hz
    have hh := hΔ z 0 ⟨y, hy, by simpa using hz.1⟩
    simpa using hh
  have hD : HolomorphicOn (C.heights.strip 4) Δ := by
    refine ⟨strip_open _ _, fun z hz => ?_⟩
    obtain ⟨j, y, hy, hj⟩ := hex z hz
    have hj' := ball_step hj (by simp : ‖(z + (j : ℂ)) - (z + (j : ℂ))‖ ≤ 0)
      (by norm_num : (5 : ℝ) + 0 ≤ 7)
    apply ((hhol y hy |>.2 _ hj').comp z (differentiableAt_id.add_const (j : ℂ))).congr_of_eventuallyEq
    have hopen : IsOpen ((fun w : ℂ => w + (j : ℂ)) ⁻¹' ball (C.graph y) 5) :=
      isOpen_ball.preimage (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds hj] with w hw
    exact hΔ w j ⟨y, hy, hw⟩
  have hbound (z : ℂ) (hz : z ∈ C.heights.strip 4) : ‖Δ z‖ ≤ 2 * C.τ := by
    obtain ⟨j, y, hy, hj⟩ := hex z hz
    rw [hΔ z j ⟨y, hy, hj⟩]
    exact hnorm y hy _ (ball_step hj (by simp) (by norm_num : (5 : ℝ) + 0 ≤ 7))
  refine ⟨Δ, hagree, ⟨⟨hD.1, fun z hz => differentiableAt_id.add (hD.2 z hz)⟩, ?_, hbound⟩, ?_⟩
  · intro z hz
    obtain ⟨j, y, hy, hj⟩ := hex z hz
    have he : z + 1 + ((j - 1 : ℤ) : ℂ) = z + (j : ℂ) := by push_cast; ring
    change Δ (z + 1) = Δ z
    rw [hΔ (z + 1) (j - 1) ⟨y, hy, he.symm ▸ hj⟩, he, hΔ z j ⟨y, hy, hj⟩]
  · intro z hz
    change ‖deriv Δ z‖ ≤ 2 * C.τ
    have hsub : closedBall z 1 ⊆ C.heights.strip 4 := by
      intro w hw
      have hdist := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_im] at hdist
      have hw' : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
      have ha := abs_le.mp (hdist.trans hw')
      exact ⟨hz.1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)),
        (EReal.coe_le_coe_iff.mpr (by linarith)).trans_lt hz.2⟩
    have hdiff : DifferentiableOn ℂ Δ (closure (ball z 1)) := by
      rw [closure_ball z one_ne_zero]
      exact fun w hw => (hD.2 w (hsub hw)).differentiableWithinAt
    simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1) hdiff.diffContOnCl
      (fun w hw => hbound w (hsub (sphere_subset_closedBall hw)))

theorem cylinder_lift : RtLiftSpec.cylinder_lift_type := by
  intro r C ε _ hε hτ hsmall hgraph hwin hstop
  obtain ⟨δ, hδ⟩ := lift_locally r C ε hε hτ hsmall hgraph hwin hstop
  obtain ⟨Δ, hagree, hlift, hderiv⟩ := extend_lift hgraph.2.1 hgraph.2.2.2.1 hwin.2.2.2.2
    (fun y hy => (hδ y hy).1) (fun y hy => (hδ y hy).2.2)
    (fun y hy z hz => ((hδ y hy).2.1 z hz).2.1.le)
  refine ⟨δ, Δ, fun y hy => ⟨(hδ y hy).1, (hδ y hy).2.1, (hδ y hy).2.2, hagree y hy⟩,
    hlift, hderiv, ?_⟩
  refine ⟨fun y hy z hz => hwin.2.2.2.1 y hy z
    (ball_step hz (by simp : ‖z-z‖ ≤ 0) (by norm_num)), ?_⟩
  intro y hy z hz
  have hz4 := strip_of_height hy (height_dist hz)
  have hz5 := ball_step hz (by simp : ‖z-z‖ ≤ 0) (by norm_num : (4 : ℝ) + 0 ≤ 5)
  have hz7 := ball_step hz (by simp : ‖z-z‖ ≤ 0) (by norm_num : (4 : ℝ) + 0 ≤ 7)
  have hminus5 := ball_step hz (by simp : ‖z - 1 - z‖ ≤ (1 : ℝ)) (by norm_num : (4 : ℝ) + 1 ≤ 5)
  have hminus7 := ball_step hminus5 (by simp : ‖(z-1)-(z-1)‖ ≤ 0) (by norm_num : (5 : ℝ) + 0 ≤ 7)
  have hminus4 : z - 1 ∈ C.heights.strip 4 := by
    simpa only [CylinderInterval.strip, mem_ofPred_eq, Complex.sub_im, Complex.one_im, sub_zero] using hz4
  have hΔz := hagree y hy ⟨hz5, hz4⟩
  have hΔm := hagree y hy ⟨hminus5, hminus4⟩
  have hper : Δ (z - 1) = Δ z := by
    simpa only [sub_add_cancel] using (hlift.2.1 (z - 1) hminus4).symm
  have hbz : ‖Δ z‖ ≤ 2 * C.τ := hlift.2.2 z hz4
  have hwdom {w : ℂ} (hw : w ∈ ball (C.graph y) 10) : w ∈ C.windowDomain :=
    (hwin.1.2 y hy).1 (ball_subset_closedBall hw)
  change z ∈ C.heights.strip 4 ∧ z + Δ z ∈ C.windowDomain ∧
    z + Δ z - 1 ∈ C.windowDomain ∧
    r.iterate r.h (C.W z) = sphereFinite (C.W (z + Δ z)) ∧
    r.iterate (r.h - r.k) (C.W z) = sphereFinite (C.W (z + Δ z - 1))
  refine ⟨hz4, hwdom (ball_step hz (by simpa only [add_sub_cancel_left] using hbz) (by linarith)),
    hwdom (ball_step hminus5 (by
      rw [show z + Δ z - 1 - (z - 1) = Δ z by ring]) (by linarith)), ?_, ?_⟩
  · rw [hΔz]
    exact ((hδ y hy).2.1 z hz7).2.2.1
  · have htrans := (hwin.2.2.2.1 y hy _ (ball_step hminus5
      (by simp : ‖z - 1 - (z - 1)‖ ≤ 0) (by norm_num : (5 : ℝ) + 0 ≤ 9))).2.2
    rw [sub_add_cancel] at htrans
    have heq := ((hδ y hy).2.1 (z - 1) hminus7).2.2.1
    rw [← hΔm, hper, show z - 1 + Δ z = z + Δ z - 1 by ring] at heq
    unfold CylinderReturn.iterate at htrans heq ⊢
    rw [← htrans, ← iterate_add_apply, Nat.sub_add_cancel (le_of_lt r.times.2)]
    exact heq

end YeChenII
