import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

open Set Function Metric
open scoped Topology BigOperators

namespace YeChenExp

private theorem fixed_point_in_disk {U : Set ℂ} {F : ℂ → ℂ} {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hU : closedBall x r ⊆ U) (hF : D12Complex.HolomorphicOn U F)
    (hm : MapsTo F (closedBall x r) (ball x r)) :
    ∃ z ∈ ball x r, F z = z := by
  let L : ℂ → ℂ := fun z => z - x
  let H : ℂ → ℂ := fun z => z - F z
  have hL : D12Complex.HolomorphicOn U L :=
    ⟨hF.1, fun z _ => differentiableAt_id.sub_const x⟩
  have hH : D12Complex.HolomorphicOn U H :=
    ⟨hF.1, fun z hz => differentiableAt_id.sub (hF.2 z hz)⟩
  have hboundary : ∀ z ∈ sphere x r, ‖H z - L z‖ < ‖L z‖ := by
    intro z hz
    have heq : H z - L z = -(F z - x) := by dsimp [H, L]; ring
    change ‖H z - L z‖ < ‖z - x‖
    rw [heq, norm_neg, ← dist_eq_norm_sub, ← dist_eq_norm_sub, mem_sphere.1 hz]
    exact mem_ball.1 (hm (sphere_subset_closedBall hz))
  obtain ⟨horders, s, t, hs, ht, hcount⟩ :=
    D12Complex.Rouche.circle U x r L H hr hL hH hU hboundary
  have hx : x ∈ ball x r := mem_ball_self hr
  have hLx : L x = 0 := sub_self x
  have hxs : x ∈ s := (hs x).2 ⟨hx, hLx⟩
  have hpos : 0 < analyticOrderNatAt L x :=
    (D12Complex.LocalZeroFactorization.finiteOrder_zero_iff _ _ _ (horders x hx).1).1 hLx
  have hsum : 0 < ∑ a ∈ s, analyticOrderNatAt L a :=
    hpos.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxs)
  rw [hcount] at hsum
  obtain ⟨z, hz⟩ : t.Nonempty := Finset.nonempty_of_ne_empty (by
    intro he
    simp [he] at hsum)
  obtain ⟨hzball, hHz⟩ := (ht z).1 hz
  exact ⟨z, hzball, (sub_eq_zero.mp hHz).symm⟩

/-- Equality in Schwarz–Pick would make the map onto the unit disk. The
image of the closed disk is compact and lies entirely in the open disk. -/
private theorem strict_deriv_at_unit_disk_fixed_point
    {U : Set ℂ} {F : ℂ → ℂ} {z : ℂ}
    (hU : closedBall 0 1 ⊆ U) (hF : D12Complex.HolomorphicOn U F)
    (hm : MapsTo F (closedBall 0 1) (ball 0 1)) (hz : z ∈ ball 0 1)
    (hfix : F z = z) : ‖deriv F z‖ < 1 := by
  have hFo : D12Complex.HolomorphicOn (ball 0 1) F :=
    ⟨isOpen_ball, fun w hw => hF.2 w (hU (ball_subset_closedBall hw))⟩
  have hmo := hm.mono_left ball_subset_closedBall
  have hden : 0 < 1 - ‖z‖ ^ 2 := by
    have hnorm := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have hle := D12Complex.SchwarzPick.derivative_le F hFo hmo z hz
  rw [hfix, div_le_div_iff_of_pos_right hden] at hle
  refine lt_of_le_of_ne hle (fun he => ?_)
  have heq : ‖deriv F z‖ / (1 - ‖F z‖ ^ 2) = 1 / (1 - ‖z‖ ^ 2) := by
    rw [he, hfix]
  obtain ⟨I, hI⟩ :=
    (D12Complex.SchwarzPick.derivative_eq_iff F hFo hmo z hz).1 heq
  have himage : F '' closedBall 0 1 = ball 0 1 := by
    refine Subset.antisymm (mapsTo_iff_image_subset.mp hm) ?_
    intro w hw
    exact ⟨I w, ball_subset_closedBall (hI.2.2.2.1 hw), hI.2.2.2.2.2 hw⟩
  have hclosed : IsClosed (ball (0 : ℂ) 1) := by
    rw [← himage]
    exact ((isCompact_closedBall 0 1).image_of_continuousOn
      (fun w hw => (hF.2 w (hU hw)).continuousAt.continuousWithinAt)).isClosed
  have hOne : (1 : ℂ) ∈ closure (ball 0 1) := by
    rw [closure_ball _ one_ne_zero]
    simp
  rw [hclosed.closure_eq] at hOne
  simp at hOne

theorem attracting_fixed_point_of_mapsTo_closedBall :
    Specs.YeChenExp.NoTrapping.attracting_fixed_point_of_mapsTo_closedBall_type := by
  intro U F x r hr hU hF hm
  obtain ⟨z, hz, hfix⟩ := fixed_point_in_disk hr hU hF hm
  refine ⟨z, hz, hfix, ?_⟩
  let A : ℂ → ℂ := fun w => x + (r : ℂ) * w
  let B : ℂ → ℂ := fun w => (w - x) / (r : ℂ)
  let G : ℂ → ℂ := B ∘ F ∘ A
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hA (w : ℂ) : HasDerivAt A (r : ℂ) w := by
    simpa [A] using ((hasDerivAt_id w).const_mul (r : ℂ)).const_add x
  have hB (w : ℂ) : HasDerivAt B ((r : ℂ)⁻¹) w := by
    simpa [B, div_eq_mul_inv] using ((hasDerivAt_id w).sub_const x).mul_const ((r : ℂ)⁻¹)
  have hAB (w : ℂ) : A (B w) = w := by
    dsimp [A, B]
    field_simp
    ring
  have hAnorm (w : ℂ) : dist (A w) x = r * ‖w‖ := by
    rw [dist_eq_norm_sub]
    simp [A, Real.norm_eq_abs, abs_of_pos hr]
  have hAc : MapsTo A (closedBall 0 1) (closedBall x r) := by
    intro w hw
    rw [mem_closedBall, hAnorm]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hr.le
  have hBb : MapsTo B (ball x r) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hw' := mem_ball.1 hw
    rw [← hAB w, hAnorm] at hw'
    exact (mul_lt_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using hw')
  have hG (w : ℂ) (hw : A w ∈ U) : HasDerivAt G (deriv F (A w)) w := by
    have hc := (hB (F (A w))).comp w
      (((hF.2 _ hw).hasDerivAt).comp w (hA w))
    have he : (r : ℂ)⁻¹ * (deriv F (A w) * (r : ℂ)) = deriv F (A w) := by
      field_simp
    simpa only [he] using hc
  have hpre : closedBall 0 1 ⊆ A ⁻¹' U := fun _ hw => hU (hAc hw)
  have hopen : IsOpen (A ⁻¹' U) :=
    hF.1.preimage (continuous_iff_continuousAt.mpr (fun w => (hA w).continuousAt))
  have hgfix : G (B z) = B z := by
    change B (F (A (B z))) = B z
    rw [hAB, hfix]
  have hglt := strict_deriv_at_unit_disk_fixed_point hpre
    ⟨hopen, fun w hw => (hG w hw).differentiableAt⟩
    (hBb.comp (hm.comp hAc)) (hBb hz) hgfix
  rwa [(hG (B z) (by simpa only [hAB] using hU (ball_subset_closedBall hz))).deriv, hAB] at hglt

theorem attracting_of_mapsTo_closedBall :
    Specs.YeChenExp.NoTrapping.attracting_of_mapsTo_closedBall_type := by
  intro c n x r hn hr hm
  obtain ⟨z, hz, hf, hd⟩ := attracting_fixed_point_of_mapsTo_closedBall hr
    (subset_univ _) ⟨isOpen_univ, fun w _ => (hasDerivAt_iterate c n w).differentiableAt⟩ hm
  exact ⟨z, hz, ⟨hn, hf⟩, hd⟩

theorem attracting_of_mapsTo_chart_disk :
    Specs.YeChenExp.NoTrapping.attracting_of_mapsTo_chart_disk_type := by
  intro c n U φ x r hn hr hU hφ hm
  obtain ⟨ε, hε, hbig⟩ := (isCompact_closedBall x r).exists_thickening_subset_open hφ.1.1 hU
  rw [thickening_closedBall hε hr.le] at hbig
  let V := ball x (ε + r)
  have hCV : closedBall x r ⊆ V := closedBall_subset_ball (by linarith)
  have hV : D12Complex.IsDomain V :=
    ⟨⟨x, mem_ball_self (by linarith)⟩, isOpen_ball, (convex_ball x (ε + r)).isPreconnected⟩
  have hφV : D12Complex.HolomorphicOn V φ :=
    ⟨isOpen_ball, fun z hz => hφ.1.2 z (hbig hz)⟩
  have hinj := hφ.2.mono hbig
  obtain ⟨ψ, hp, _⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse V φ hV hφV hinj
  let F : ℂ → ℂ := (f c)^[n]
  let G : ℂ → ℂ := ψ ∘ F ∘ φ
  have hmV : MapsTo (F ∘ φ) (closedBall x r) (φ '' V) := by
    intro w hw
    exact image_mono (ball_subset_closedBall.trans hCV) (hm (mem_image_of_mem φ hw))
  let N : Set ℂ := V ∩ (F ∘ φ) ⁻¹' (φ '' V)
  have hCN : closedBall x r ⊆ N := fun w hw => ⟨hCV hw, hmV hw⟩
  have hN : IsOpen N := by
    have hcont : ContinuousOn (F ∘ φ) V := fun w hw =>
      (((hasDerivAt_iterate c n (φ w)).differentiableAt).comp w
        (hφV.2 w hw)).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hV.2.1 hp.2.1.1
  have hG : D12Complex.HolomorphicOn N G := by
    refine ⟨hN, fun w hw => ?_⟩
    exact (hp.2.1.2 _ hw.2).comp w
      (((hasDerivAt_iterate c n (φ w)).differentiableAt).comp w (hφV.2 w hw.1))
  have hmG : MapsTo G (closedBall x r) (ball x r) := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := hm (mem_image_of_mem φ hw)
    change φ y = F (φ w) at hyw
    change ψ (F (φ w)) ∈ ball x r
    rw [← hyw, hp.2.2.2.2.1 (hCV (ball_subset_closedBall hy))]
    exact hy
  obtain ⟨w, hw, hfix, hd⟩ :=
    attracting_fixed_point_of_mapsTo_closedBall hr hCN hG hmG
  have hcomm : EqOn (φ ∘ G) (F ∘ φ) (closedBall x r) :=
    fun z hz => hp.2.2.2.2.2 (hmV hz)
  have hwc := ball_subset_closedBall hw
  have hFfix : F (φ w) = φ w := by
    have he := hcomm hwc
    change φ (G w) = F (φ w) at he
    rwa [hfix, eq_comm] at he
  have hderiv : deriv G w = deriv F (φ w) := by
    have hφw := (hφV.2 w (hCV hwc)).hasDerivAt
    have hright := (((hasDerivAt_iterate c n (φ w)).differentiableAt).hasDerivAt).comp w hφw
    have he : (φ ∘ G) =ᶠ[𝓝 w] (F ∘ φ) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact hcomm (ball_subset_closedBall hv)
    have hl : HasDerivAt (φ ∘ G) (deriv φ w * deriv G w) w := by
      apply HasDerivAt.comp w _ (hG.2 w (hCN hwc)).hasDerivAt
      rw [hfix]
      exact hφw
    have he' := he.deriv_eq
    rw [hl.deriv, hright.deriv] at he'
    have hne := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      V φ hV hφV hinj w (hCV hwc)
    exact mul_left_cancel₀ hne (he'.trans (mul_comm _ _))
  refine ⟨G, w, hw, hcomm, hfix, hderiv, ⟨⟨hn, hFfix⟩, ?_⟩⟩
  change ‖deriv F (φ w)‖ < 1
  rwa [← hderiv]

theorem no_trapping_closedBall : Specs.YeChenExp.NoTrapping.no_trapping_closedBall_type := by
  intro c hc n x r hn hr hm
  obtain ⟨z, _, hz⟩ := attracting_of_mapsTo_closedBall hn hr hm
  exact hc ⟨n, z, hz⟩

theorem no_trapping_chart_disk : Specs.YeChenExp.NoTrapping.no_trapping_chart_disk_type := by
  intro c hc n U φ x r hn hr hU hφ hm
  obtain ⟨_, w, _, _, _, _, hw⟩ := attracting_of_mapsTo_chart_disk hn hr hU hφ hm
  exact hc ⟨n, φ w, hw⟩

theorem no_trapping_affine : Specs.YeChenExp.NoTrapping.no_trapping_affine_type := by
  intro c hc n a b x r hn hb hr hm
  let φ : ℂ → ℂ := fun z => a + b * z
  have hφ : UnivalentOn univ φ := by
    refine ⟨⟨isOpen_univ, fun z _ => ?_⟩, fun y _ z _ he => ?_⟩
    · exact (differentiableAt_id.const_mul b).const_add a
    · exact mul_left_cancel₀ hb (add_left_cancel he)
  apply no_trapping_chart_disk hc hn hr (subset_univ _) hφ
  rintro _ ⟨z, hz, rfl⟩
  let w := ((f c)^[n] (φ z) - a) / b
  refine ⟨w, hm hz, ?_⟩
  change a + b * (((f c)^[n] (φ z) - a) / b) = (f c)^[n] (φ z)
  field_simp
  ring

theorem not_hyperbolic_of_all_repelling :
    Specs.YeChenExp.NoTrapping.not_hyperbolic_of_all_repelling_type := by
  rintro c h ⟨n, z, hp, ha⟩
  exact (not_lt_of_ge (h n z hp).2.le) ha

end YeChenExp
