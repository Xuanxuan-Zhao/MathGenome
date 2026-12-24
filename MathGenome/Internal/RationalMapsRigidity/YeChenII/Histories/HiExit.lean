import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiExit
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiNonreturn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNonreturn
open Filter Function Metric Set
open scoped Topology unitInterval

namespace YeChenII

open DiskSpec HiExitSpec HiNonreturnSpec HiRescaledSpec LimitSpec RatdefsSpec
private theorem plane_holomorphic_analytic {U : Set ℂ} {F : ℂ → ℂ}
    (hF : HolomorphicOn U F) : AnalyticOnNhd ℂ F U :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (hF.2 _ hz).differentiableWithinAt) hF.1

open private polygon_side_data prefix_zero_converges smaller_target_disk
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceFill
open private chordal_le_norm_sub from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

noncomputable section

theorem rescaledExitRelationGap_conditional
    (nonreturn : rescaledPrefixNonreturn_type) : rescaledExitRelationGap_type := by
  intro d f u h hh O H y r R hr hrR hO hOV hOB hH heq
  obtain ⟨v, hv⟩ := hO.1
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hO.2.1 v hv
  let K := closedBall v (ρ / 2)
  have hKO : K ⊆ O := (closedBall_subset_ball (by linarith)).trans hρO
  obtain ⟨δ, hδ, _, hsep⟩ := nonreturn hh v (ρ / 2) (by positivity) (hKO.trans hOB)
  let P := (r + R) / 2
  have hrP : r < P := by dsimp [P]; linarith
  have hPR : P < R := by dsimp [P]; linarith
  let D := ‖y‖ + r + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hDa : 1 ≤ D := by dsimp [D]; linarith [norm_nonneg y]
  have hDz (z : ℂ) (hz : z ∈ O) : ‖z‖ ≤ D := by
    have hz' : ‖z - y‖ < r := by simpa [DiskSpec.disk, dist_eq_norm] using hOV hz
    have htri := norm_add_le (z - y) y
    rw [sub_add_cancel] at htri
    dsimp [D]
    linarith
  have hHa := plane_holomorphic_analytic hH.1
  have hP : closedBall y P ⊆ disk y R := closedBall_subset_ball hPR
  obtain ⟨M, hM, hMb⟩ := ((isCompact_closedBall y P).image_of_continuousOn
    (hHa.deriv.continuousOn.mono hP)).isBounded.exists_pos_norm_le
  refine ⟨hOB, min ((P - r) / D) (δ / (M * D)), lt_min (div_pos (sub_pos.mpr hrP) hD)
    (div_pos hδ (mul_pos hM hD)), ?_⟩
  intro j V a b hj _ hVO hUO hrel
  by_contra! ha
  let T : ℂ → ℂ := fun z => (a : ℂ) * z + b
  let e := |a - 1| + ‖b‖
  have he₁ : e * D < P - r := (lt_div_iff₀ hD).mp (ha.trans_le (min_le_left ..))
  have he₂ : e * (M * D) < δ :=
    (lt_div_iff₀ (mul_pos hM hD)).mp (ha.trans_le (min_le_right ..))
  have hdisp (z : ℂ) (hz : z ∈ O) : ‖T z - z‖ ≤ e * D := by
    have hident : T z - z = ((a - 1 : ℝ) : ℂ) * z + b := by
      simp [T, sub_mul]
      ring
    rw [hident]
    calc
      _ ≤ |a - 1| * ‖z‖ + ‖b‖ := by
        have ht := norm_add_le (((a - 1 : ℝ) : ℂ) * z) b
        rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
      _ ≤ |a - 1| * D + ‖b‖ * D := add_le_add
        (mul_le_mul_of_nonneg_left (hDz z hz) (abs_nonneg _))
        (le_mul_of_one_le_right (norm_nonneg _) hDa)
      _ = e * D := (add_mul ..).symm
  have hTP : MapsTo T O (closedBall y P) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z - y‖ < r := by simpa [DiskSpec.disk, dist_eq_norm] using hOV hz
    have ht := norm_add_le (T z - z) (z - y)
    rw [sub_add_sub_cancel] at ht
    linarith [hdisp z hz]
  have hOP : O ⊆ closedBall y P :=
    hOV.trans (ball_subset_ball hrP.le |>.trans ball_subset_closedBall)
  obtain ⟨⟨v', ρ', hρ', rfl⟩, _, _, _, G, hG, hlocal⟩ := hrel
  have hTa : AnalyticOnNhd ℂ (H ∘ T) O := by
    intro z hz
    apply (hHa _ (hP (hTP hz))).comp
    exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hv' : v' ∈ disk v' ρ' := mem_ball_self hρ'
  have hGO : EqOn G (H ∘ T) O := by
    apply ((plane_holomorphic_analytic hG.1).mono hOB).eqOn_of_preconnected_of_eventuallyEq
      hTa hO.2.2 (hVO hv')
    filter_upwards [isOpen_ball.mem_nhds hv'] with z hz
    exact (hlocal hz).trans (heq (hUO hz))
  have hbnd (z : ℂ) (hz : z ∈ K) :
      D12Complex.Chordal.chordal (sphereFinite (G z)) (sphereFinite (h.F z))
        ≤ e * (M * D) := by
    have hzO := hKO hz
    calc
      _ ≤ ‖G z - h.F z‖ := chordal_le_norm_sub _ _
      _ = ‖H (T z) - H z‖ := by rw [hGO hzO, heq hzO]; rfl
      _ ≤ M * ‖T z - z‖ := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hHa x (hP hx)).differentiableAt)
        (fun x hx => hMb _ (mem_image_of_mem _ hx)) (convex_closedBall ..)
        (hOP hzO) (hTP hzO)
      _ ≤ e * (M * D) := by
        simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hdisp z hzO) hM.le
  have hsup : sSup ((fun z => D12Complex.Chordal.chordal
      (sphereFinite (G z)) (sphereFinite (h.F z))) '' K) ≤ e * (M * D) :=
    csSup_le ((show K.Nonempty from ⟨v, mem_closedBall_self (by positivity : 0 ≤ ρ / 2)⟩).image _)
      (by rintro _ ⟨z, hz, rfl⟩; exact hbnd z hz)
  exact (not_lt_of_ge ((hsep j G hj hG).trans hsup)) he₂

private theorem component_simply_connected
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    {y z w : ℂ} {r s : ℝ} (hz : z ∈ disk y r ∩ h.kernel) (hs : 0 < s)
    (hchart : ∀ᶠ n in freeFilter u,
      h.terminalChart n '' disk w s ⊆ (h.levels.history n).level 0)
    (himage : MapsTo h.F (connectedComponentIn (disk y r ∩ h.kernel) z) (disk w s)) :
    IsSimplyConnected (connectedComponentIn (disk y r ∩ h.kernel) z) := by
  let O := connectedComponentIn (disk y r ∩ h.kernel) z
  have hh' : HasRescaledHistory h := hh.elim And.left And.left
  have hB : IsOpen h.kernel := (isDomain_pointedKernel _ hh'.2.2.2.1.1 hh'.2.2.2.1.2.1).2.1
  have hO := connectedComponentIn_subset (disk y r ∩ h.kernel) z
  have hF := plane_holomorphic_analytic (prefix_zero_converges h hh').1
  apply simplyConnected_of_polygonalFill O
    ⟨⟨z, mem_connectedComponentIn hz⟩, (isOpen_ball.inter hB).connectedComponentIn,
      isPreconnected_connectedComponentIn⟩
  intro a p _ _ A' B' hAB hinfty
  let Ω := sphereFinite ⁻¹' A'
  obtain ⟨ho, hc, hconn, hbd, hbdO⟩ := polygon_side_data p hAB hinfty
  have hK := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdB := hbdO.trans (hO.trans inter_subset_right)
  have hFcont : ContinuousOn (fun v => ‖h.F v - w‖) (frontier Ω) :=
    ((hF.continuousOn.mono hbdB).sub continuousOn_const).norm
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hbd.nonempty hFcont
  have hbs : ‖h.F b - w‖ < s := by
    simpa [DiskSpec.disk, dist_eq_norm] using himage (hbdO hb)
  let L := (‖h.F b - w‖ + s) / 2
  have hL : L < s := by dsimp [L]; linarith
  have hprefix : ∃ Kt : Set ℂ, IsCompact Kt ∧ Kt ⊆ disk w s ∧ ∀ᶠ n in freeFilter u,
      MapsTo (h.prefix 0 n) (frontier Ω) Kt := by
    refine ⟨closedBall w L, isCompact_closedBall _ _, closedBall_subset_ball hL, ?_⟩
    filter_upwards [(prefix_zero_converges h hh').2.2 (frontier Ω) hK hbdB
      ((s - ‖h.F b - w‖) / 2) (by linarith)] with n hn
    intro v hv
    have ht := dist_triangle (h.prefix 0 n v) (h.F v) w
    have hm : ‖h.F v - w‖ ≤ ‖h.F b - w‖ := hmax hv
    rw [mem_closedBall]
    rw [dist_eq_norm (h.F v) w] at ht
    dsimp [L]
    linarith [hn v hv]
  have hΩB := rescaledSourceFill h hh Ω ho hc hconn hbd hbdB w s hs hchart hprefix
  have hclB : closure Ω ⊆ h.kernel := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hΩB hbdB
  obtain ⟨c, hc', hmax'⟩ := hK.exists_isMaxOn hbd.nonempty
    ((continuous_id.sub continuous_const).norm.continuousOn (s := frontier Ω))
  have hcr : ‖c - y‖ < r := by simpa [DiskSpec.disk, dist_eq_norm] using (hO (hbdO hc')).1
  have hclV : closure Ω ⊆ disk y r := by
    intro v hv
    have hd : DifferentiableOn ℂ (fun q : ℂ => q - y) (closure Ω) :=
      (differentiable_id.sub_const y).differentiableOn
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
      (hc.isBounded.subset subset_closure) hd.diffContOnCl (fun q hq => hmax' hq) hv
    simpa [DiskSpec.disk, dist_eq_norm] using hle.trans_lt hcr
  change Ω ⊆ connectedComponentIn (disk y r ∩ h.kernel) z
  rw [connectedComponentIn_eq (hbdO hb)]
  exact subset_closure.trans (hconn.isPreconnected.subset_connectedComponentIn
    (frontier_subset_closure hb) (subset_inter hclV hclB))

theorem rescaledExitNeighborhood_conditional : rescaledExitNeighborhood_type := by
  intro d f u h hh U H x y p hU hH _ hy' hp hbefore heq s hs hchart
  have hh' : HasRescaledHistory h := hh.elim And.left And.left
  have hB : IsOpen h.kernel := (isDomain_pointedKernel _ hh'.2.2.2.1.1 hh'.2.2.2.1.2.1).2.1
  have hHa := plane_holomorphic_analytic hH
  have hyU : y ∈ U := by simpa using hp 1
  have hstrict := (hHa y hyU).hasStrictDerivAt
  let inv := hstrict.localInverse H (deriv H y) y hy'
  have hinv : ∀ᶠ z in 𝓝 y, inv (H z) = z := hstrict.eventually_left_inverse hy'
  obtain ⟨R, hR, hRb⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (inter_mem (hU.mem_nhds hyU) hinv)
  have hRU : disk y R ⊆ U := fun z hz => (hRb hz).1
  have hRinj : InjOn H (disk y R) := by
    intro v hv w hw hvw
    exact ((hRb hv).2).symm.trans ((congrArg inv hvw).trans (hRb hw).2)
  have hRH : UnivalentOn (disk y R) H :=
    ⟨⟨isOpen_ball, fun z hz => (hHa z (hRU hz)).differentiableAt⟩, hRinj⟩
  obtain ⟨r, hr, hrR, hws⟩ : ∃ r : ℝ, 0 < r ∧ r < R ∧
      (h.terminal = .positiveScale → H '' closedBall y r ⊆ disk (H y) s) := by
    by_cases hpos : h.terminal = .positiveScale
    · have hpre : H ⁻¹' disk (H y) s ∈ 𝓝 y :=
        (hHa y hyU).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hs hpos)))
      obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
      refine ⟨min η R / 2, by positivity, ?_, fun _ => ?_⟩
      · have := min_le_right η R
        linarith
      · have hlt : min η R / 2 < η := by linarith [min_le_left η R]
        exact image_subset_iff.mpr ((closedBall_subset_ball hlt).trans hsub)
    · exact ⟨R / 2, by positivity, by linarith, fun he => (hpos he).elim⟩
  have hclU : closedBall y r ⊆ U := (closedBall_subset_ball hrR).trans hRU
  have hcompact := (isCompact_closedBall y r).image_of_continuousOn (hHa.continuousOn.mono hclU)
  refine ⟨r, R, hr, hrR, hRU, hRH, fun he => ⟨hcompact, hws he⟩, ?_⟩
  have hpath : p ⁻¹' disk y r ∈ 𝓝 (1 : unitInterval) := by
    change p ⁻¹' ball y r ∈ 𝓝 (1 : unitInterval)
    apply p.continuous.continuousAt
    rw [p.target]
    exact isOpen_ball.mem_nhds (mem_ball_self hr)
  have h01 : (0 : unitInterval) < 1 := by norm_num
  obtain ⟨t, ht, htp⟩ := exists_Ioc_subset_of_mem_nhds hpath ⟨0, h01⟩
  obtain ⟨t₀, htt, ht₀⟩ := exists_between ht
  let O := connectedComponentIn (disk y r ∩ h.kernel) (p t₀)
  have htail (t' : unitInterval) (ht' : t₀ ≤ t') (h1 : t' < 1) :
      p t' ∈ disk y r ∩ h.kernel := ⟨htp ⟨htt.trans_le ht', h1.le⟩, hbefore _ h1⟩
  have hbase := htail t₀ le_rfl ht₀
  have htailO : MapsTo p (Ico t₀ 1) O := by
    have hi : p '' Ico t₀ 1 ⊆ O :=
      (isPreconnected_Ico.image p p.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ ⟨le_rfl, ht₀⟩) (image_subset_iff.mpr fun _ ht' => htail _ ht'.1 ht'.2)
    exact fun t' ht' => hi (mem_image_of_mem _ ht')
  have hycl : y ∈ closure O := by
    have h1 : (1 : unitInterval) ∈ closure (Ico t₀ 1) := by
      rw [closure_Ico ht₀.ne]
      exact ⟨ht₀.le, le_rfl⟩
    have hpy := image_closure_subset_closure_image p.continuous (mem_image_of_mem p h1)
    rw [← p.target]
    exact closure_mono (show p '' Ico t₀ 1 ⊆ O from image_subset_iff.mpr htailO) hpy
  have hpre : p '' Iio (1 : unitInterval) ⊆ connectedComponentIn (h.kernel ∩ U) x := by
    have hx : x ∈ p '' Iio (1 : unitInterval) := ⟨0, h01, p.source⟩
    exact (isPreconnected_Iio.image p p.continuous.continuousOn).subset_connectedComponentIn hx
      (image_subset_iff.mpr fun t' ht' => ⟨hbefore _ ht', hp _⟩)
  have hO := connectedComponentIn_subset (disk y r ∩ h.kernel) (p t₀)
  have hOV := hO.trans inter_subset_left
  have hOB := hO.trans inter_subset_right
  have heqO : EqOn h.F H O := by
    have hp₀ := hpre (mem_image_of_mem p ht₀)
    apply heq.mono
    rw [connectedComponentIn_eq hp₀]
    exact connectedComponentIn_mono _ (subset_inter inter_subset_right
      (inter_subset_left.trans (ball_subset_ball hrR.le |>.trans hRU)))
  have hFO : UnivalentOn O h.F := by
    refine ⟨⟨(isOpen_ball.inter hB).connectedComponentIn, fun z hz => ?_⟩, ?_⟩
    · exact (plane_holomorphic_analytic (prefix_zero_converges h hh').1 _ (hOB hz)).differentiableAt
    · intro v hv w hw hvw
      apply hRinj (ball_subset_ball hrR.le (hOV hv)) (ball_subset_ball hrR.le (hOV hw))
      rw [← heqO hv, ← heqO hw, hvw]
  refine ⟨t₀, ht₀, fun t' ht' h' => htailO ⟨ht', h'⟩, hycl, ?_, hFO, heqO⟩
  rcases hh with hpos | hsmall
  · exact component_simply_connected (Or.inl hpos) hbase (hs hpos.2.1) (hchart hpos.2.1)
      (fun z hz => heqO hz ▸ hws hpos.2.1 (mem_image_of_mem H (ball_subset_closedBall (hOV hz))))
  · obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.exists_pos_norm_le
    have hM' : 0 < M + 1 := by linarith
    apply component_simply_connected (Or.inr hsmall) hbase hM' (smaller_target_disk h hsmall hM')
    intro z hz
    have hle := hbound _ (mem_image_of_mem H (ball_subset_closedBall (hOV hz)))
    rw [heqO hz]
    simpa [DiskSpec.disk, dist_zero_right] using hle.trans_lt (show M < M + 1 by linarith)

end
end YeChenII

theorem _root_.«YeChenII».«rescaledExitNeighborhood» : _root_.«YeChenII».«HiExitSpec».«rescaledExitNeighborhood_type» :=
  @_root_.«YeChenII».«rescaledExitNeighborhood_conditional»
theorem _root_.«YeChenII».«rescaledExitRelationGap» : _root_.«YeChenII».«HiExitSpec».«rescaledExitRelationGap_type» :=
  @_root_.«YeChenII».«rescaledExitRelationGap_conditional» (@_root_.«YeChenII».«rescaledPrefixNonreturn»)
