import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoRadialLimit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M142
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.OpenPos

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M142
open Set Function Filter MeasureTheory Metric D12Complex
open scoped Topology

noncomputable section

namespace YeChenExp

open Specs.YeChenExp

open private component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra

private theorem scaled_return_invariance {c : ℂ} {μ : ℂ → ℂ}
    (hc : c ≠ 0) (hμ : InvariantCoefficient (Exp.f c) μ)
    (s : ℝ) (hs : 0 < s) (d : ℕ) :
    pullback (fun z => (Exp.f c)^[d] ((s : ℂ) * z) / (s : ℂ))
        (fun z => μ ((s : ℂ) * z)) =ᵐ[planeArea] fun z => μ ((s : ℂ) * z) := by
  let F := Exp.f c
  let m : ℂ → ℂ := fun z => (s : ℂ) * z
  let G : ℂ → ℂ := fun z => (F^[d]) (m z) / (s : ℂ)
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hF (z : ℂ) : HasDerivAt F (F z) z := (Complex.hasDerivAt_exp z).const_mul c
  have hFd : Differentiable ℂ F := fun z => (hF z).differentiableAt
  have hm (z : ℂ) : HasDerivAt m (s : ℂ) z := by
    simpa [m] using (hasDerivAt_id z).const_mul (s : ℂ)
  have hmhol : HolomorphicOn univ m := ⟨isOpen_univ, fun z _ => (hm z).differentiableAt⟩
  have hiter : pullback (F^[d]) μ =ᵐ[planeArea.restrict univ] μ :=
    invariant_pullback_iterate univ F μ ⟨isOpen_univ, fun z _ => hFd z⟩
      (component_nonconstant isOpen_univ fun z _ => by
        rw [(hF z).deriv]
        exact mul_ne_zero hc (Complex.exp_ne_zero z))
      (mapsTo_univ _ _) (by rw [Measure.restrict_univ]; exact hμ) d
  have htransport := pullback_congr_ae univ univ m _ _ hmhol
    (component_nonconstant isOpen_univ fun z _ => (hm z).deriv.symm ▸ hs₀)
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) hiter
  rw [Measure.restrict_univ] at htransport
  filter_upwards [htransport] with z hz
  have hGd := (((hFd.iterate d (m z)).hasDerivAt.comp z (hm z)).div_const (s : ℂ)).deriv
  change deriv G z = deriv (F^[d]) (m z) * (s : ℂ) / (s : ℂ) at hGd
  rw [mul_div_cancel_right₀ _ hs₀] at hGd
  have hval : m (G z) = (F^[d]) (m z) := by
    change (s : ℂ) * ((F^[d]) (m z) / (s : ℂ)) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs₀]
  have hphase : starRingEnd ℂ (deriv m z) / deriv m z = 1 := by
    rw [(hm z).deriv, Complex.conj_ofReal, div_self hs₀]
  simpa only [Specs.YeChenExp.Field.pullback, hphase, mul_one, ← hGd, ← hval] using hz

private theorem radial_invariance_impossible {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ}
    (hG : UnivalentOn (ball 0 R) G)
    (hG₀ : ∀ z ∈ ball 0 R, G z ≠ 0)
    (ω : ℂ) (hω : ω ≠ 0)
    (hinv : pullback G (fun z => ω * (z / starRingEnd ℂ z))
      =ᵐ[planeArea.restrict (ball 0 R ∩ ({0} : Set ℂ)ᶜ)]
        fun z => ω * (z / starRingEnd ℂ z)) : False := by
  let D : Set ℂ := ball 0 R
  let P : Set ℂ := D ∩ ({0} : Set ℂ)ᶜ
  let H : ℂ → ℂ := fun z => z * deriv G z / G z
  have hP : IsOpen P := isOpen_ball.inter isClosed_singleton.isOpen_compl
  have hdiff : DifferentiableOn ℂ G D := fun z hz => (hG.1.2 z hz).differentiableWithinAt
  have hDa : AnalyticOnNhd ℂ G D := hdiff.analyticOnNhd isOpen_ball
  have hHa : AnalyticOnNhd ℂ H D := (analyticOnNhd_id.mul hDa.deriv).div hDa hG₀
  have hAE : (fun z => (H z).im) =ᵐ[planeArea.restrict P] fun _ => 0 := by
    filter_upwards [hinv, ae_restrict_mem hP.measurableSet] with z hz hzP
    have hz₀ : z ≠ 0 := hzP.2
    have hg₀ := hG₀ z hzP.1
    have hd₀ := deriv_ne_zero_of_univalent hG hzP.1
    have hzbar : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz₀
    have hgbar : starRingEnd ℂ (G z) ≠ 0 := (map_ne_zero _).mpr hg₀
    change (ω * (G z / starRingEnd ℂ (G z))) *
      (starRingEnd ℂ (deriv G z) / deriv G z) = ω * (z / starRingEnd ℂ z) at hz
    rw [mul_assoc] at hz
    have heq := mul_left_cancel₀ hω hz
    apply Complex.conj_eq_iff_im.mp
    change starRingEnd ℂ (z * deriv G z / G z) = z * deriv G z / G z
    rw [map_div₀, map_mul]
    field_simp [hzbar, hgbar, hd₀] at heq
    field_simp [hgbar, hg₀]
    linear_combination heq
  have hreal : EqOn (fun z => (H z).im) (fun _ => 0) P :=
    Measure.eqOn_open_of_ae_eq hAE hP
      (Complex.continuous_im.comp_continuousOn (hHa.continuousOn.mono inter_subset_left))
      continuousOn_const
  have hzero : (0 : ℂ) ∈ D := mem_ball_self hR
  have him : ∀ z ∈ D, (H z).im = 0 := by
    intro z hz
    by_cases h : z = 0
    · simp [H, h]
    · exact hreal ⟨hz, h⟩
  obtain ⟨k, hk⟩ := hHa.eq_const_of_im_eq_const him isOpen_ball
    ⟨⟨0, hzero⟩, (convex_ball 0 R).isPreconnected⟩
  have hk₀ : k = 0 := by simpa [H] using (hk 0 hzero).symm
  have hx : (↑(R / 2) : ℂ) ∈ D := by
    change (↑(R / 2) : ℂ) ∈ ball (0 : ℂ) R
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  have hx₀ : (↑(R / 2) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hR).ne'
  exact (div_ne_zero (mul_ne_zero hx₀ (deriv_ne_zero_of_univalent hG hx)) (hG₀ _ hx))
    ((hk _ hx).trans hk₀)


theorem no_radial_limit_conditional :
    Specs.YeChenExp.M142.return_with_halfPlaneLift_type →
      Specs.YeChenExp.MNoRadialLimit.no_radial_limit_type := by
  intro hreturn c μ Γ hreg hΓ l _ htail s hs hst ω hω hL1
  classical
  let U : FreeUltrafilter := ⟨Ultrafilter.of l, (Ultrafilter.of_le l).trans htail⟩
  let u := freeFilter U
  have hu : u ≤ l := Ultrafilter.of_le l
  let : u.NeBot := freeFilter_neBot U
  obtain ⟨s₀, L, C, hs₀, hL, hC, K, hK, hKhalf, hret⟩ := hreturn c μ Γ hreg hΓ
  have hsmall : ∀ᶠ n in u, s n < s₀ :=
    (hst.mono_left hu).eventually (gt_mem_nhds hs₀)
  have hchoice (n : ℕ) : ∃ (p d : ℕ), s n < s₀ →
      1 ≤ d ∧ L * s n ≤ ‖Exp.a c p‖ ∧ ‖Exp.a c d‖ ≤ C * ‖Exp.a c p‖ ∧
      ‖Exp.a c p‖ ≤ C * s n ∧ L ≤ ‖Exp.D c d‖ ∧ ‖Exp.D c d‖ ≤ C ∧
      UnivalentOn (disk 0 (L * ‖Exp.a c p‖)) ((Exp.f c)^[d]) := by
    by_cases hn : s n < s₀
    · obtain ⟨p, d, _, hd, _, hrlo, hrhi, _, _, ha, hDlo, hDhi, huni, _⟩ :=
        hret (s n) (hs n) hn
      exact ⟨p, d, fun _ => ⟨hd, hrlo, ha, hrhi, hDlo, hDhi, huni⟩⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose p d hd using hchoice
  let R := L * L
  let D : Set ℂ := ball 0 R
  let G (n : ℕ) (z : ℂ) : ℂ := (Exp.f c)^[d n] ((s n : ℂ) * z) / (s n : ℂ)
  let B : Set ℂ := closedBall 0 (C * C)
  let A : Set ℂ := {z : ℂ | L ≤ ‖z‖} ∩ closedBall 0 C
  have hR : 0 < R := mul_pos hL hL
  have hzero : (0 : ℂ) ∈ D := mem_ball_self hR
  have hD : IsDomain D := ⟨⟨0, hzero⟩, isOpen_ball, (convex_ball 0 R).isPreconnected⟩
  have hA : IsCompact A :=
    (isCompact_closedBall 0 C).inter_left (isClosed_le continuous_const continuous_norm)
  have hA₀ : (0 : ℂ) ∉ A := fun h => hL.not_ge (by simpa using h.1)
  have hbase (n : ℕ) : (s n : ℂ) ≠ 0 := by exact_mod_cast (hs n).ne'
  have hscaled : ∀ᶠ n in u, UnivalentOn D (G n) ∧ G n 0 ∈ B ∧ deriv (G n) 0 ∈ A := by
    filter_upwards [hsmall] with n hn
    obtain ⟨_, hrlo, ha, hrhi, hDlo, hDhi, huni⟩ := hd n hn
    have hmap : MapsTo (fun z : ℂ => (s n : ℂ) * z) D
        (disk 0 (L * ‖Exp.a c (p n)‖)) := by
      intro z hz
      have hz' : ‖z‖ < R := mem_ball_zero_iff.mp hz
      apply mem_ball_zero_iff.mpr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs n)]
      calc
        s n * ‖z‖ < s n * R := mul_lt_mul_of_pos_left hz' (hs n)
        _ = L * (L * s n) := by dsimp [R]; ring
        _ ≤ L * ‖Exp.a c (p n)‖ := mul_le_mul_of_nonneg_left hrlo hL.le
    have hm (z : ℂ) : HasDerivAt (fun z : ℂ => (s n : ℂ) * z) (s n : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s n : ℂ)
    have hder (z : ℂ) (hz : z ∈ D) :
        HasDerivAt (G n) (deriv ((Exp.f c)^[d n]) ((s n : ℂ) * z)) z := by
      have h := (((huni.1.2 _ (hmap hz)).hasDerivAt.comp z (hm z)).div_const (s n : ℂ))
      simpa only [G, Function.comp_apply, mul_div_cancel_right₀ _ (hbase n)] using h
    refine ⟨⟨⟨isOpen_ball, fun z hz => (hder z hz).differentiableAt⟩, ?_⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      apply mul_left_cancel₀ (hbase n)
      apply huni.2 (hmap hx) (hmap hy)
      exact (div_left_inj' (hbase n)).mp hxy
    · apply mem_closedBall_zero_iff.mpr
      dsimp only [G]
      rw [mul_zero]
      change ‖Exp.a c (d n) / (s n : ℂ)‖ ≤ C * C
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hs n)]
      apply (div_le_iff₀ (hs n)).mpr
      exact ha.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhi hC.le)
    · rw [(hder 0 hzero).deriv, mul_zero]
      exact ⟨hDlo, by simpa [mem_closedBall, dist_zero_right, Exp.D] using hDhi⟩
  obtain ⟨g, hg, _, _, hconv⟩ := koebe_marked_ultralimit U (fun _ => D) D G
    (fun _ => 0) 0 B A hD hzero tendsto_const_nhds (isCompact_closedBall 0 _) hA hA₀
    hscaled (fun _ _ h => Eventually.of_forall fun _ => h)
  have hgne : ∀ z ∈ D, g z ≠ 0 := by
    have homit : ∀ᶠ n in u, ∀ z ∈ D, G n z ≠ (0 : ℂ) := by
      filter_upwards [hsmall] with n hn z _
      have hpos : 0 < d n := (hd n hn).1
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hnonzero : (Exp.f c)^[d n] ((s n : ℂ) * z) ≠ 0 := by
        rw [hj, iterate_succ_apply']
        exact mul_ne_zero hreg.1.1 (Complex.exp_ne_zero _)
      exact div_ne_zero hnonzero (hbase n)
    rcases omitted_moving_value_ultralimit U (fun _ => D) D G g (fun _ => 0) 0 hD
        hconv tendsto_const_nhds homit with h | h
    · exact h
    · exfalso
      have heq : g =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
        Eventually.mono (isOpen_ball.mem_nhds hzero) fun z hz => h hz
      exact deriv_ne_zero_of_univalent hg hzero (heq.deriv_eq.trans (deriv_const _ _))
  let V : Set ℂ := ({0} : Set ℂ)ᶜ
  let P := D ∩ V
  let ν (n : ℕ) (z : ℂ) := μ ((s n : ℂ) * z)
  let η (z : ℂ) := ω * (z / starRingEnd ℂ z)
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hPo : IsOpen P := isOpen_ball.inter hVo
  have hconvP : HolomorphicConvergesOn u (fun _ => D) P G g :=
    ⟨⟨hPo, fun z hz => hconv.1.2 z hz.1⟩, hconv.2.1,
      fun K hK hsub => hconv.2.2 hK (hsub.trans inter_subset_left)⟩
  have hL1u : LocallyL1ConvergesOn u (fun _ => V) V ν η := by
    intro K hK hKV
    obtain ⟨hη, hν, hlim⟩ := hL1 hK hKV
    exact ⟨hη, hν.filter_mono hu, hlim.mono_left hu⟩
  have hpb := pullback_locallyL1_of_conformal u (fun _ => D) (fun _ => V) P V G g ν η
    hconvP (fun z hz => deriv_ne_zero_of_univalent hg hz.1) hVo
    (fun z hz => hgne z hz.1) hL1u
  have hinv := ae_invariance_of_locallyL1 u (fun _ => D) (fun _ => V) P V G g ν η
    hPo inter_subset_right hL1u hpb <| Eventually.of_forall fun n =>
      (scaled_return_invariance hreg.1.1 hreg.1.2.2.2.2 (s n) (hs n) (d n)).filter_mono
        (ae_mono (Measure.restrict_le_self))
  have hωnorm : ‖ω‖ = 1 := by simpa [Specs.YeChenExp.Base.T, mem_sphere, dist_zero_right] using hω
  exact radial_invariance_impossible hR hg hgne ω (by
    intro hz
    simp [hz] at hωnorm) hinv

end YeChenExp

theorem _root_.«YeChenExp».«no_radial_limit» : _root_.«Specs».«YeChenExp».«MNoRadialLimit».«no_radial_limit_type» :=
  @_root_.«YeChenExp».«no_radial_limit_conditional» (@_root_.«YeChenExp».«return_with_halfPlaneLift»)
