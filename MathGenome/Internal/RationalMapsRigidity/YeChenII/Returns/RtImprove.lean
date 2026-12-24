import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtImprove
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtAffineIsolation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPropagate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Carry
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtAffineIsolation
noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenII

open DiskSpec (S sphereFinite finiteChart disk UnivalentOn)
open RtTwoSpec RtCylDataSpec RtPropagateSpec RtImproveSpec RtAffineIsolationSpec
open LimitSpec (TendstoLocallyUniformlyOn)

open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

open private normalizedPrefix prefix_univalent prefix_sphere inverseChart_chart
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPropagate

private theorem graph_scale {r : CylinderReturn} {C : CylinderData} (hg : CylinderGraph r C)
    {y : ℝ} (hy : y ∈ C.heights.withEnds) :
    r.iterate r.k (C.center y) ∈ finiteChart.source ∧ C.step r y ≠ 0 := by
  rcases hg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
  exact (h y hy).2

private theorem graph_zero {r : CylinderReturn} {C : CylinderData} (hg : CylinderGraph r C) :
    (0 : ℝ) ∈ C.heights.withEnds :=
  ⟨hg.2.1.1.le, hg.2.1.2.le⟩

private theorem prefix_at_zero (r : CylinderReturn) (C : CylinderData) (y : ℝ)
    (hd : C.step r y ≠ 0) : normalizedPrefix r C y r.k 0 = 1 := by
  change (r.finiteIterate r.k (C.center y + C.step r y * 0) - C.center y) / C.step r y = 1
  rw [mul_zero, add_zero]
  exact div_self hd

private theorem prefix_deriv_at_zero (r : CylinderReturn) (C : CylinderData) (y : ℝ)
    (hd : C.step r y ≠ 0) (ha : DifferentiableAt ℂ (r.finiteIterate r.k) (C.center y)) :
    deriv (normalizedPrefix r C y r.k) 0 - 1 = deriv r.displacement (C.center y) := by
  have hc : HasDerivAt (C.chart r y) (C.step r y) 0 := by
    exact (hasDerivAt_const_mul (x := (0 : ℂ)) (C.step r y)).const_add (C.center y)
  have hcz : C.chart r y 0 = C.center y := by simp [CylinderData.chart]
  have h := ha.hasDerivAt
  rw [← hcz] at h
  have he := (((h.comp 0 hc).sub_const (C.center y)).div_const (C.step r y)).deriv
  change deriv (normalizedPrefix r C y r.k) 0 =
    deriv (r.finiteIterate r.k) (C.chart r y 0) * C.step r y / C.step r y at he
  rw [hcz, mul_div_cancel_right₀ _ hd] at he
  rw [he]
  exact (ha.hasDerivAt.sub (hasDerivAt_id _)).deriv.symm

private theorem finite_iterate_diff_at_center (r : CylinderReturn) (z : ℂ)
    (hρ : 0 < r.radius z) :
    DifferentiableAt ℂ (r.finiteIterate r.k) z := by
  have h := (iterateUnivalenceRadius_prefix_univalent r.affineMap.map r.h
    r.affineMap.degree_ge_two r.affineMap.infinity_critical
    (Nat.succ_le_of_lt (r.times.1.trans r.times.2)) z hρ r.k r.times.2.le).2
  exact h.1.2 _ (mem_ball_self hρ)

private theorem eventually_all_heights {ι : Type} {l : Filter ι} {C : ι → CylinderData}
    (hz : ∀ᶠ i in l, (0 : ℝ) ∈ (C i).heights.withEnds) {P : ι → ℝ → Prop}
    (h : ∀ y : ι → ℝ, (∀ᶠ i in l, y i ∈ (C i).heights.withEnds) → ∀ᶠ i in l, P i (y i)) :
    ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds, P i y := by
  classical
  let y (i : ι) : ℝ :=
    if hi : ∃ y ∈ (C i).heights.withEnds, ¬ P i y then hi.choose else 0
  have hy : ∀ᶠ i in l, y i ∈ (C i).heights.withEnds := hz.mono fun i hi => by
    dsimp only [y]
    split_ifs with he
    · exact he.choose_spec.1
    · exact hi
  filter_upwards [h y hy] with i hi z hz'
  by_contra hn
  have he : ∃ z ∈ (C i).heights.withEnds, ¬ P i z := ⟨z, hz', hn⟩
  exact he.choose_spec.2 (by simpa only [y, dite_eq_left he] using hi)

private theorem stopped_long_error {r : CylinderReturn} {C : CylinderData} {y : ℝ}
    (hd : C.step r y ≠ 0) (hl : CylinderStopLongReturnBound r C.τ (C.center y))
    {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 100) :
    u ∈ normalizedReturnDomain r.affineMap.map.val r.h (C.center y) (C.step r y) ∧
    dist (normalizedPrefix r C y r.h u) u ≤ C.τ := by
  obtain ⟨hf, hb⟩ := hl u hu
  refine ⟨⟨hd, hf⟩, ?_⟩
  rw [dist_eq_norm]
  have he : C.step r y * (normalizedPrefix r C y r.h u - u) =
      r.finiteIterate r.h (C.chart r y u) - C.chart r y u := by
    change C.step r y * (((r.finiteIterate r.h (C.chart r y u) - C.center y) /
      C.step r y) - u) = _
    rw [mul_sub, mul_comm (C.step r y), div_mul_cancel₀ _ hd]
    unfold CylinderData.chart
    ring
  have hh := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul] at hh
  change ‖r.finiteIterate r.h (C.chart r y u) - C.chart r y u‖ ≤ C.τ * ‖C.step r y‖ at hb
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hd : 0 < ‖C.step r y‖)).mp
    (by rw [hh, mul_comm]; exact hb)

private def HeightIsolation {ι : Type} (l : Filter ι) (r : ι → CylinderReturn)
    (C : ι → CylinderData) (δ : ℝ) : Prop :=
  ∀ᶠ i in l,
    (∀ y ∈ (C i).heights.withEnds, NoShortReturn (r i) (C i) y δ) ∧
    CylinderEarlierReturnMargin (r i) (C i) δ ∧
    ∀ y ∈ (C i).heights.withEnds,
      IsolationSpec.IsolatedUpTo (r i).affineMap.map.val (r i).h
        ((sphereFinite ∘ (C i).chart (r i) y) '' ball (0 : ℂ) (δ / 3))

private theorem propagate_stopped :
    ∃ α > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {ι : Type} {l : Filter ι}
      {r : ι → CylinderReturn} {C : ι → CylinderData},
      CylinderInput l r → Tendsto (fun i => (C i).τ) l (𝓝 0) →
      (∀ᶠ i in l, StoppedWindowBounds (r i) (C i) α) →
      HeightIsolation l r C δ := by
  obtain ⟨δ, hδ, ε, hε, hp⟩ := propagateShortReturns
  obtain ⟨K, hK, hkoebe⟩ := koebeHalfDiskQuotients
  let α := min (min ε (1 / 16)) (ε / (4 * (8 * K + 4)))
  have hα : 0 < α := lt_min (lt_min hε (by norm_num)) (by positivity)
  have hαε : α ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have hα16 : α ≤ 1 / 16 := (min_le_left ..).trans (min_le_right ..)
  have hαK : α ≤ ε / (4 * (8 * K + 4)) := min_le_right ..
  refine ⟨α, hα, δ, hδ, ?_⟩
  intro ι l r C hin ht hs
  have hτ := (tendsto_order.1 ht).2 (δ / 3) (by positivity)
  filter_upwards [hin.2, hs, hτ] with i hi hsi hτi
  obtain ⟨hτpos, hg, hwin, hstop⟩ := hsi
  have hw : FixedCylinderWindows (r i) (C i) ε := by
    refine ⟨hwin.1, ?_, ?_, hwin.2.2.2⟩
    · intro y hy v hv
      exact (hwin.2.1 y hy v hv).trans hαε
    · intro y hy v hv
      exact (hwin.2.2.1 y hy v hv).trans hαε
  have hh := hp (r i) (C i) hg hw hi (fun y hy => ?_)
  · exact ⟨hh.1, hh.2.1, hh.2.2 hτpos hτi.le (fun y hy => (hstop y hy).2.2)⟩
  have hd := (graph_scale hg hy).2
  obtain ⟨hs, hder, hl⟩ := hstop y hy
  let R : ℝ := α⁻¹
  have hR : 0 < R := inv_pos.mpr hα
  have hbig : 16 ≤ R := by
    simpa [R] using (le_mul_inv_iff₀ (a := (16 : ℝ)) hα).2
      (show (16 : ℝ) * α ≤ 1 by linarith)
  have hρ := pos_of_mul_pos_right ((norm_pos_iff.mpr hd).trans_le hs) hα.le
  have hsize : ‖(C i).step (r i) y‖ * R ≤ (r i).radius ((C i).center y) := by
    rw [mul_inv_le_iff₀ hα, mul_comm]
    exact hs
  obtain ⟨hfin, huni⟩ := prefix_univalent (r i) (C i) y (r i).k (r i).times.2.le hd hR hsize
  let G := normalizedPrefix (r i) (C i) y (r i).k
  have hG₀ : G 0 = 1 := prefix_at_zero _ _ _ hd
  have hGD : ‖deriv G 0 - 1‖ ≤ α := by
    rw [prefix_deriv_at_zero _ _ _ hd (finite_iterate_diff_at_center _ _ hρ)]
    exact hder
  refine ⟨hs.trans (mul_le_mul_of_nonneg_right hαε hρ.le), ?_⟩
  intro u hu
  have hu4 : ‖u‖ ≤ 4 := mem_closedBall_zero_iff.mp hu
  have hu' : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  refine ⟨hfin hu', ?_⟩
  change ‖G u - (u + 1)‖ ≤ ε
  by_cases h0 : u = 0
  · simp [h0, hG₀, hε.le]
  have hsec := (hkoebe G 0 R hR huni u
    (mem_closedBall_zero_iff.mpr (by linarith)) 0
    (mem_closedBall_self (by positivity))).2 h0
  rw [sub_zero] at hsec
  have hD : deriv G 0 ≠ 0 := by
    intro he
    simp [he] at hGD
    linarith
  have hD2 : ‖deriv G 0‖ ≤ 2 := by
    have h := norm_add_le (deriv G 0 - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have haux : G u - (u + 1) =
      u * (deriv G 0 * (((G u - G 0) / u) / deriv G 0 - 1) + (deriv G 0 - 1)) := by
    rw [hG₀, mul_sub, mul_comm (deriv G 0) (_ / _), div_mul_cancel₀ _ hD]
    field_simp
    ring
  have hδK : 4 * (8 * K + 4) * α ≤ ε := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * (8 * K + 4))] at hαK
    linarith only [hαK]
  have hsec' : ‖(G u - G 0) / u / deriv G 0 - 1‖ ≤ K * (4 * α) := by
    exact hsec.trans (by
      dsimp [R]
      rw [div_inv_eq_mul]
      gcongr)
  rw [haux, norm_mul]
  calc
    _ ≤ ‖u‖ * (‖deriv G 0‖ * ‖(G u - G 0) / u / deriv G 0 - 1‖ +
        ‖deriv G 0 - 1‖) := by
      gcongr
      exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 4 * (2 * (K * (4 * α)) + α) := by gcongr
    _ ≤ ε := by nlinarith only [hδK, hα]

private theorem improve_long {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData} {δ α : ℝ}
    (hδ : 0 < δ) (hiso : HeightIsolation l r C δ)
    (ht : Tendsto (fun i => (C i).τ) l (𝓝 0))
    (hs : ∀ᶠ i in l, StoppedWindowBounds (r i) (C i) α)
    (hisolate : ∀ w s : ι → ℂ,
      LocalAffineIsolation l (fun i => (r i).affineMap.map.val) (fun i => (r i).h) w s →
      AffineIsolationConclusion l (fun i => (r i).affineMap) (fun i => (r i).h) w s) :
    CylinderReturnConvergence l r C (fun i => (r i).h) id ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds,
        0 < (r i).radius ((C i).center y) ∧
        ‖(C i).step (r i) y‖ / (r i).radius ((C i).center y) < ε := by
  have hzero := hs.mono fun i hi => graph_zero hi.2.1
  have hcharts (y : ι → ℝ) (hy : ∀ᶠ i in l, y i ∈ (C i).heights.withEnds) :=
    hisolate (fun i => (C i).center (y i)) (fun i => (C i).step (r i) (y i))
      (show LocalAffineIsolation l _ _ _ _ from by
        refine ⟨100, by norm_num, δ / 3, by positivity, ⟨?_, ?_⟩, ?_⟩
        · intro L hL hsub
          filter_upwards [hy, hs] with i hyi hsi
          intro u hu
          exact (stopped_long_error (graph_scale hsi.2.1 hyi).2
            (hsi.2.2.2 _ hyi).2.2 (ball_subset_closedBall (hsub hu))).1
        · intro L hL hsub ε hε
          filter_upwards [hy, hs, (tendsto_order.1 ht).2 ε hε] with i hyi hsi hei u hu
          exact ((stopped_long_error (graph_scale hsi.2.1 hyi).2
            (hsi.2.2.2 _ hyi).2.2 (ball_subset_closedBall (hsub hu))).2).trans_lt hei
        · filter_upwards [hy, hiso] with i hyi hii
          exact hii.2.2 _ hyi)
  refine ⟨?_, ?_⟩
  · intro L hL
    refine ⟨eventually_all_heights hzero (fun y hy => (hcharts y hy).1.1 L hL (subset_univ _)),
      fun ε hε => eventually_all_heights hzero fun y hy => ?_⟩
    simpa only [dist_eq_norm] using (hcharts y hy).1.2 L hL (subset_univ _) ε hε
  · intro ε hε
    apply eventually_all_heights hzero
    intro y hy
    have he := (tendsto_atTop.1 (hcharts y hy).2) (max 1 (2 / ε))
    filter_upwards [hs, hy, he] with i hsi hyi hei
    have hh : 1 ≤ (r i).h := Nat.succ_le_of_lt ((r i).times.1.trans (r i).times.2)
    simp only [radiusInChart, dite_eq_left hh] at hei
    change max 1 (2 / ε) ≤ (r i).radius ((C i).center (y i)) / ‖(C i).step (r i) (y i)‖ at hei
    have hd := norm_pos_iff.mpr (graph_scale hsi.2.1 hyi).2
    have hρ : 0 < (r i).radius ((C i).center (y i)) :=
      by_contra fun hn => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hd.le))
        ((zero_lt_one.trans_le (le_max_left _ _)).trans_le hei)
    have hle := (le_div_iff₀ hd).mp ((le_max_right 1 (2 / ε)).trans hei)
    refine ⟨hρ, (div_lt_iff₀ hρ).mpr ?_⟩
    have hx := (div_le_iff₀ hε).mp (show
        2 * ‖(C i).step (r i) (y i)‖ / ε ≤ (r i).radius ((C i).center (y i)) by
      calc _ = (2 / ε) * ‖(C i).step (r i) (y i)‖ := by ring
           _ ≤ _ := hle)
    nlinarith


/-- The derivative and affine approximation for the short iterate on any
fixed disk, after the long-return isolation estimate. -/
private theorem expanding_short {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData} {y : ι → ℝ} {α : ℝ}
    (hy : ∀ᶠ i in l, y i ∈ (C i).heights.withEnds)
    (hs : ∀ᶠ i in l, StoppedWindowBounds (r i) (C i) α)
    (hr : ∀ ε > (0 : ℝ), ∀ᶠ i in l, 0 < (r i).radius ((C i).center (y i)) ∧
      ‖(C i).step (r i) (y i)‖ / (r i).radius ((C i).center (y i)) < ε) :
    let G i := normalizedPrefix (r i) (C i) (y i) (r i).k
    (∀ᶠ i in l, ‖deriv (G i) 0 - 1‖ ≤ α) ∧
    (∀ a : ι → ℕ, (∀ i, a i ≤ (r i).h) → ∀ R > (0 : ℝ),
      ∀ᶠ i in l, MapsTo ((r i).iterate (a i) ∘ (C i).chart (r i) (y i))
        (ball 0 R) finiteChart.source ∧ UnivalentOn (ball 0 R)
        (normalizedPrefix (r i) (C i) (y i) (a i))) ∧
    ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖G i z - (1 + deriv (G i) 0 * z)‖ < ε := by
  dsimp only
  let G i := normalizedPrefix (r i) (C i) (y i) (r i).k
  have hder : ∀ᶠ i in l, ‖deriv (G i) 0 - 1‖ ≤ α := by
    filter_upwards [hy, hs, hr 1 one_pos] with i hyi hsi hri
    rw [prefix_deriv_at_zero _ _ _ (graph_scale hsi.2.1 hyi).2
      (finite_iterate_diff_at_center _ _ hri.1)]
    exact (hsi.2.2.2 _ hyi).2.1
  have hpre (a : ι → ℕ) (ha : ∀ i, a i ≤ (r i).h) (R : ℝ) (hR : 0 < R) :
      ∀ᶠ i in l, MapsTo ((r i).iterate (a i) ∘ (C i).chart (r i) (y i))
        (ball 0 R) finiteChart.source ∧ UnivalentOn (ball 0 R)
        (normalizedPrefix (r i) (C i) (y i) (a i)) := by
    filter_upwards [hy, hs, hr R⁻¹ (inv_pos.mpr hR)] with i hyi hsi hri
    apply prefix_univalent _ _ _ _ (ha i) (graph_scale hsi.2.1 hyi).2 hR
    have he := (div_lt_iff₀ hri.1).mp hri.2
    exact ((lt_div_iff₀ hR).mp (by rwa [inv_mul_eq_div] at he)).le
  refine ⟨hder, hpre, ?_⟩
  intro R hR ε hε
  obtain ⟨K, hK, hk⟩ := koebeHalfDiskQuotients
  let T := 2 * R + 1 + R * (1 + |α|) * (K * R) / ε
  have hT0 : 0 ≤ R * (1 + |α|) * (K * R) / ε := by positivity
  have hT : 0 < T := by dsimp [T]; linarith
  have hRT : R ≤ T / 2 := by dsimp [T]; linarith
  have hTlarge : R * (1 + |α|) * (K * R) / ε < T := by dsimp [T]; linarith
  have hnum : R * (1 + |α|) * (K * R) / T < ε := by
    apply (div_lt_iff₀ hT).mpr
    have ht' := (div_lt_iff₀ hε).mp hTlarge
    nlinarith only [ht']
  filter_upwards [hy, hs, hder, hpre (fun i => (r i).k) (fun i => (r i).times.2.le) T hT]
    with i hyi hsi hDi hi z hz
  have hG₀ : G i 0 = 1 := prefix_at_zero _ _ _ (graph_scale hsi.2.1 hyi).2
  change ‖G i z - (1 + deriv (G i) 0 * z)‖ < ε
  by_cases h0 : z = 0
  · simpa [h0, hG₀] using hε
  have hD : deriv (G i) 0 ≠ 0 := univalent_deriv_ne hT hi.2 (mem_ball_self hT)
  have hzR := mem_closedBall_zero_iff.mp hz
  have hsec := (hk (G i) 0 T hT hi.2 z
    (mem_closedBall_zero_iff.mpr (hzR.trans hRT)) 0
    (mem_closedBall_self (by positivity))).2 h0
  rw [sub_zero] at hsec
  have hE : G i z - (1 + deriv (G i) 0 * z) =
      z * deriv (G i) 0 * (((G i z - G i 0) / z) / deriv (G i) 0 - 1) := by
    rw [hG₀]
    field_simp
    ring
  have hDnorm : ‖deriv (G i) 0‖ ≤ 1 + |α| := by
    have he := norm_add_le (deriv (G i) 0 - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at he
    linarith [le_abs_self α]
  rw [hE, norm_mul, norm_mul]
  calc
    _ ≤ R * (1 + |α|) * (K * (R / T)) := by
      gcongr
      exact hsec.trans (by gcongr)
    _ = R * (1 + |α|) * (K * R) / T := by ring
    _ < ε := hnum

private theorem locallyUniform_of_compacts {ι : Type} {l : Filter ι} {F : ι → ℂ → ℂ}
    {g : ℂ → ℂ}
    (h : ∀ K : Set ℂ, IsCompact K → ∀ ε > (0 : ℝ),
      ∀ᶠ i in l, ∀ z ∈ K, ‖F i z - g z‖ < ε) :
    _root_.TendstoLocallyUniformlyOn F g l univ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K _ hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  simpa [dist_eq_norm, norm_sub_rev] using h K hK ε hε

private theorem affine_from_slope {ι : Type} {l : Filter ι} {G : ι → ℂ → ℂ}
    {ell : ℂ} (hell : Tendsto (fun i => deriv (G i) 0) l (𝓝 ell))
    (hG : ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖G i z - (1 + deriv (G i) 0 * z)‖ < ε) :
    _root_.TendstoLocallyUniformlyOn G (fun z => 1 + ell * z) l univ := by
  apply locallyUniform_of_compacts
  intro L hL ε hε
  obtain ⟨R, hR, hsub⟩ := hL.isBounded.subset_ball_lt 0 (0 : ℂ)
  filter_upwards [hG R hR (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 hell (ε / (2 * R)) (by positivity)] with i hi hd z hz
  have hzR := mem_ball_zero_iff.mp (hsub hz)
  have hdiff : ‖deriv (G i) 0 - ell‖ * ‖z‖ < ε / 2 := by
    calc
      _ ≤ ‖deriv (G i) 0 - ell‖ * R := by gcongr
      _ < ε / (2 * R) * R := mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using hd) hR
      _ = ε / 2 := by field_simp
  calc
    _ = ‖(G i z - (1 + deriv (G i) 0 * z)) + (deriv (G i) 0 - ell) * z‖ := by
      congr 1
      ring
    _ ≤ ‖G i z - (1 + deriv (G i) 0 * z)‖ + ‖deriv (G i) 0 - ell‖ * ‖z‖ := by
      rw [← norm_mul]
      exact norm_add_le _ _
    _ < ε := by linarith [hi z (mem_closedBall_zero_iff.mpr hzR.le)]

private theorem locallyUniform_bound {ι : Type} {l : Filter ι} {F : ι → ℂ → ℂ}
    {g : ℂ → ℂ} (h : _root_.TendstoLocallyUniformlyOn F g l univ)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ K, ‖F i z - g z‖ < ε := by
  have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp h K (subset_univ _) hK
  simpa [dist_eq_norm, norm_sub_rev] using Metric.tendstoUniformlyOn_iff.mp hh ε hε

private theorem local_iterate_semiconj {A : ℂ → S} {f : S → S} {G : ℂ → ℂ} {z : ℂ}
    (hG : ContinuousAt G z) (hz : G z = z)
    (h : ∀ᶠ u in 𝓝 z, A (G u) = f (A u)) (j : ℕ) :
    ∀ᶠ u in 𝓝 z, A (G^[j] u) = (f^[j]) (A u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht : Tendsto G (𝓝 z) (𝓝 z) := by simpa only [hz] using hG.tendsto
    filter_upwards [ht.eventually ih, h] with u hu he
    simpa only [iterate_succ_apply, he] using hu

private theorem multiplier_bounds {a b : ℝ} {q m : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m < q) (he : a ^ q = b ^ m) :
    min 1 b ≤ a ∧ a ≤ max 1 b := by
  have hq : q ≠ 0 := by omega
  constructor
  · apply le_of_pow_le_pow_left₀ hq ha
    rw [he]
    calc
      _ ≤ (min 1 b) ^ m := pow_le_pow_of_le_one (le_min zero_le_one hb) (min_le_left ..) hm.le
      _ ≤ _ := pow_le_pow_left₀ (le_min zero_le_one hb) (min_le_right ..) _
  · apply le_of_pow_le_pow_left₀ hq (zero_le_one.trans (le_max_left ..))
    rw [he]
    calc
      _ ≤ (max 1 b) ^ m := pow_le_pow_left₀ hb (le_max_right ..) _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left ..) hm.le

private theorem local_multiplier_relation {r : CylinderReturn} {C : CylinderData} {y z : ℝ}
    {x : ℂ} (hd : C.step r y ≠ 0)
    (hF : MapsTo (r.iterate r.h ∘ C.chart r y) (ball 0 z) finiteChart.source)
    (hG : MapsTo (r.iterate r.k ∘ C.chart r y) (ball 0 z) finiteChart.source)
    (hx : x ∈ ball 0 z)
    (hFd : DifferentiableAt ℂ (normalizedPrefix r C y r.h) x)
    (hGd : DifferentiableAt ℂ (normalizedPrefix r C y r.k) x)
    (hFx : normalizedPrefix r C y r.h x = x)
    (hGx : normalizedPrefix r C y r.k x = x) :
    min 1 ‖deriv (normalizedPrefix r C y r.h) x‖ ≤
      ‖deriv (normalizedPrefix r C y r.k) x‖ ∧
    ‖deriv (normalizedPrefix r C y r.k) x‖ ≤
      max 1 ‖deriv (normalizedPrefix r C y r.h) x‖ := by
  let q := returnDenominator r.h r.k
  let m := returnNumerator r.h r.k
  let F := normalizedPrefix r C y r.h
  let G := normalizedPrefix r C y r.k
  let A := sphereFinite ∘ C.chart r y
  have hA : Injective A := by
    intro u v he
    have he' := congrArg (C.inverseChart r y ∘ finiteChart) he
    simpa only [A, comp_apply, show ∀ z : ℂ, finiteChart (sphereFinite z) = z from fun _ => rfl,
      inverseChart_chart r C y hd] using he'
  have hhF : ∀ᶠ u in 𝓝 x, A (F u) = (r.affineMap.map.val^[r.h]) (A u) :=
    mem_of_superset (isOpen_ball.mem_nhds hx) fun u hu => (prefix_sphere r C hd (hF hu)).symm
  have hhG : ∀ᶠ u in 𝓝 x, A (G u) = (r.affineMap.map.val^[r.k]) (A u) :=
    mem_of_superset (isOpen_ball.mem_nhds hx) fun u hu => (prefix_sphere r C hd (hG hu)).symm
  have he : G^[q] =ᶠ[𝓝 x] F^[m] := by
    filter_upwards [local_iterate_semiconj hFd.continuousAt hFx hhF m,
      local_iterate_semiconj hGd.continuousAt hGx hhG q] with u hfu hgu
    apply hA
    rw [hfu, hgu]
    exact congrFun (returnIterateRelation r.affineMap.map.val r.h r.k r.times) (A u)
  have hp : deriv G x ^ q = deriv F x ^ m :=
    ((hGd.hasDerivAt.iterate x hGx q).congr_of_eventuallyEq he.symm).unique
      (hFd.hasDerivAt.iterate x hFx m)
  apply multiplier_bounds (norm_nonneg _) (norm_nonneg _) (returnNumerator_lt _ _ r.times)
  simpa only [norm_pow] using congrArg (fun w : ℂ => ‖w‖) hp

/-- A simple affine fixed point persists. The derivative bound gives
uniqueness on the larger disk used to compare the commuting return maps. -/
private theorem affine_fixed_point {G : ℂ → ℂ} {p ell : ℂ}
    (hell : ell ≠ 1) (hp : 1 + ell * p = p)
    (hG : DifferentiableOn ℂ G (ball p 2))
    (hval : ∀ z ∈ closedBall p (1 / 2), ‖G z - (1 + ell * z)‖ < ‖ell - 1‖ / 16)
    (hder : ∀ z ∈ closedBall p 1, ‖deriv G z - ell‖ < ‖ell - 1‖ / 2) :
    ∃ x ∈ closedBall p (1 / 2), G x = x ∧
      ∀ z ∈ closedBall p 1, G z = z → z = x := by
  let H (z : ℂ) := G z - z
  let L (z : ℂ) := 1 + ell * z - z
  have hH : DifferentiableOn ℂ H (ball p 2) := hG.sub differentiableOn_id
  have hLp : L p = 0 := sub_eq_zero.mpr hp
  have hvan (z : ℂ) : L z = (ell - 1) * (z - p) := by
    dsimp [L] at hLp ⊢
    linear_combination hLp
  have hn : 0 < ‖ell - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hell)
  have hHp : ‖H p‖ < ‖ell - 1‖ / 16 := by
    simpa [H, hp] using hval p (mem_closedBall_self (by norm_num))
  have hboundary (z : ℂ) (hz : z ∈ sphere p (1 / 2)) :
      ‖ell - 1‖ / 4 ≤ ‖H z - H p‖ := by
    have hz' := mem_sphere_iff_norm.mp hz
    have he : ‖H z - L z‖ < ‖ell - 1‖ / 16 := by
      convert hval z (sphere_subset_closedBall hz) using 1
      congr 1
      dsimp [H, L]
      ring
    have hLz : ‖L z‖ = ‖ell - 1‖ / 2 := by rw [hvan, norm_mul, hz']; ring
    have hT := norm_add_le (L z - H z) (H z - H p)
    have hT' := norm_add_le (L z - H p) (H p)
    rw [show L z - H z + (H z - H p) = L z - H p by ring, norm_sub_rev (L z) (H z)] at hT
    rw [sub_add_cancel] at hT'
    linarith
  have hHd (z : ℂ) (hz : z ∈ closedBall p 1) :
      deriv H z = deriv G z - 1 := by
    exact (((hG z (closedBall_subset_ball (by norm_num) hz)).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz))).hasDerivAt.sub
      (hasDerivAt_id z)).deriv
  have hfreq : ∃ᶠ z in 𝓝 p, H z ≠ H p := by
    by_contra hn'
    have he : H =ᶠ[𝓝 p] fun _ => H p := by
      change ∀ᶠ z in 𝓝 p, H z = H p
      simpa [not_frequently] using hn'
    have hv := he.deriv_eq
    rw [hHd p (mem_closedBall_self (by norm_num)), deriv_const] at hv
    have hb := hder p (mem_closedBall_self (by norm_num))
    rw [sub_eq_zero.mp hv, norm_sub_rev] at hb
    linarith
  have hDC : DiffContOnCl ℂ H (ball p (1 / 2)) :=
    DiffContOnCl.mk_ball (hH.mono (ball_subset_ball (by norm_num)))
      (hH.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  obtain ⟨x, hx, hxe⟩ := hDC.ball_subset_image_closedBall (by norm_num) hboundary hfreq
    (show 0 ∈ ball (H p) (‖ell - 1‖ / 4 / 2) by
      rw [mem_ball, dist_zero_left]
      linarith)
  have hinj : InjOn H (closedBall p 1) := by
    intro u hu v hv he
    let E := H - L
    have hEd' (z : ℂ) (hz : z ∈ closedBall p 1) :
        HasDerivWithinAt E (deriv G z - ell) (closedBall p 1) z := by
      have hz' := closedBall_subset_ball (show (1 : ℝ) < 2 by norm_num) hz
      have hdz := (hG z hz').differentiableAt (isOpen_ball.mem_nhds hz')
      convert (hdz.hasDerivAt.sub ((hasDerivAt_const_mul (x := z) ell).const_add 1)).hasDerivWithinAt using 1
      ext w
      simp [E, H, L]
    have hb := (convex_closedBall p (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hEd' (fun z hz => (hder z hz).le) hv hu
    have he' : E u - E v = (ell - 1) * (v - u) := by
      change H u - L u - (H v - L v) = _
      rw [he, hvan u, hvan v]
      ring
    rw [he', norm_mul, norm_sub_rev v u] at hb
    have : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  refine ⟨x, hx, sub_eq_zero.mp hxe, fun z hz hzf => hinj hz ?_ ?_⟩
  · exact closedBall_subset_closedBall (by norm_num) hx
  · exact (sub_eq_zero.mpr hzf).trans hxe.symm

private theorem compact_contains {K : Set ℂ} (hK : IsCompact K) :
    ∃ R > 0, K ⊆ ball (0 : ℂ) R :=
  hK.isBounded.subset_ball_lt 0 0

private theorem eventual_differentiable {ι : Type} {l : Filter ι} {G : ι → ℂ → ℂ}
    (hG : ∀ R > (0 : ℝ), ∀ᶠ i in l, UnivalentOn (ball 0 R) (G i))
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in l, DifferentiableOn ℂ (G i) (ball 0 R) :=
  (hG R hR).mono fun _ hi _ hz => (hi.1.2 _ hz).differentiableWithinAt

private theorem locallyUniform_deriv_bound {ι : Type} {l : Filter ι}
    {G : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : _root_.TendstoLocallyUniformlyOn G g l univ)
    (hG : ∀ R > (0 : ℝ), ∀ᶠ i in l, UnivalentOn (ball 0 R) (G i))
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ K, ‖deriv (G i) z - deriv g z‖ < ε := by
  obtain ⟨R, hR, hsub⟩ := compact_contains hK
  have hh := (h.mono (subset_univ (ball (0 : ℂ) R))).deriv
    (eventual_differentiable hG R hR) isOpen_ball
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hh K hsub hK
  simpa [dist_eq_norm, norm_sub_rev] using Metric.tendstoUniformlyOn_iff.mp hu ε hε

private theorem common_multiplier_limit {ι : Type} {l : Filter ι} [l.NeBot]
    {r : ι → CylinderReturn} {C : ι → CylinderData} {y : ι → ℝ}
    {ell : ℂ} (hell : ell ≠ 1)
    (hd : ∀ᶠ i in l, (C i).step (r i) (y i) ≠ 0)
    (hpre : ∀ a : ι → ℕ, (∀ i, a i ≤ (r i).h) → ∀ R > (0 : ℝ),
      ∀ᶠ i in l, MapsTo ((r i).iterate (a i) ∘ (C i).chart (r i) (y i))
        (ball 0 R) finiteChart.source ∧ UnivalentOn (ball 0 R)
        (normalizedPrefix (r i) (C i) (y i) (a i)))
    (hF : _root_.TendstoLocallyUniformlyOn
      (fun i => normalizedPrefix (r i) (C i) (y i) (r i).h) id l univ)
    (hG : _root_.TendstoLocallyUniformlyOn
      (fun i => normalizedPrefix (r i) (C i) (y i) (r i).k) (fun z => 1 + ell * z) l univ) :
    ‖ell‖ = 1 := by
  let F i := normalizedPrefix (r i) (C i) (y i) (r i).h
  let G i := normalizedPrefix (r i) (C i) (y i) (r i).k
  let p : ℂ := 1 / (1 - ell)
  have hp : 1 + ell * p = p := by
    dsimp [p]
    field_simp [sub_ne_zero.mpr hell.symm]
    ring
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hell)
  obtain ⟨R, hR, hsub⟩ := compact_contains (isCompact_closedBall p 3)
  have hFp := hpre (fun i => (r i).h) (fun _ => le_rfl)
  have hGp := hpre (fun i => (r i).k) (fun i => (r i).times.2.le)
  have hFd := fun R hR => (hFp R hR).mono fun _ hi => hi.2
  have hGd := fun R hR => (hGp R hR).mono fun _ hi => hi.2
  have hder_id : ∀ z : ℂ, deriv (id : ℂ → ℂ) z = 1 := fun z => deriv_id z
  have hder_aff : ∀ z : ℂ, deriv (fun w => 1 + ell * w) z = ell := fun z =>
    ((hasDerivAt_const_mul (x := z) ell).const_add 1).deriv
  by_contra hn
  have hε : 0 < |‖ell‖ - 1| / 3 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  let ε := |‖ell‖ - 1| / 3
  have hFe := locallyUniform_bound hF (isCompact_closedBall p (1 / 2)) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hGe := locallyUniform_bound hG (isCompact_closedBall p (1 / 2))
    (show 0 < ‖ell - 1‖ / 16 by positivity)
  have hGsmall := locallyUniform_deriv_bound hG hGd (isCompact_closedBall p 1)
    (show 0 < ‖ell - 1‖ / 2 by positivity)
  have hFclose := locallyUniform_deriv_bound hF hFd (isCompact_closedBall p 1) hε
  have hGclose := locallyUniform_deriv_bound hG hGd (isCompact_closedBall p 1) hε
  obtain ⟨i, hdi, hFi, hGi, hFei, hGei, hGsi, hFci, hGci⟩ :
      ∃ i, (C i).step (r i) (y i) ≠ 0 ∧ _ := by
    exact (hd.and ((hFp R hR).and ((hGp R hR).and (hFe.and
      (hGe.and (hGsmall.and (hFclose.and hGclose))))))).exists
  have hGdiff : DifferentiableOn ℂ (G i) (ball p 2) := fun z hz =>
    (hGi.2.1.2 _ (hsub (ball_subset_closedBall (ball_subset_ball (by norm_num) hz)))).differentiableWithinAt
  obtain ⟨x, hx, hGx, huniq⟩ := affine_fixed_point hell hp hGdiff hGei
    (by simpa only [hder_aff] using hGsi)
  have hFxmem : F i x ∈ closedBall p 1 := by
    rw [mem_closedBall_iff_norm] at hx ⊢
    have he : ‖F i x - x‖ < 1 / 2 := hFei x (mem_closedBall_iff_norm.mpr hx)
    have hb := norm_add_le (F i x - x) (x - p)
    rw [sub_add_sub_cancel] at hb
    linarith
  have hx1 : x ∈ closedBall p 1 := closedBall_subset_closedBall (by norm_num) hx
  have hxR := hsub (closedBall_subset_closedBall (by norm_num) hx1)
  have hFxR := hsub (closedBall_subset_closedBall (by norm_num) hFxmem)
  let A := sphereFinite ∘ (C i).chart (r i) (y i)
  have hA : Injective A := by
    intro u v he
    simpa only [A, comp_apply, show ∀ z : ℂ, finiteChart (sphereFinite z) = z from fun _ => rfl,
      inverseChart_chart _ _ _ hdi] using
        congrArg ((C i).inverseChart (r i) (y i) ∘ finiteChart) he
  have eF : (r i).affineMap.map.val^[(r i).h] (A x) = A (F i x) :=
    prefix_sphere _ _ hdi (hFi.1 hxR)
  have eG : (r i).affineMap.map.val^[(r i).k] (A x) = A x :=
    (prefix_sphere _ _ hdi (hGi.1 hxR)).trans (congrArg A hGx)
  have eGF : (r i).affineMap.map.val^[(r i).k] (A (F i x)) = A (G i (F i x)) :=
    prefix_sphere _ _ hdi (hGi.1 hFxR)
  have hFx : F i x = x := huniq _ hFxmem (hA (by
    rw [← eGF, ← eF, ← iterate_add_apply, add_comm, iterate_add_apply, eG]))
  have hb := local_multiplier_relation hdi hFi.1 hGi.1 hxR
    (hFi.2.1.2 _ hxR) (hGi.2.1.2 _ hxR) hFx hGx
  have hferr : |‖deriv (F i) x‖ - 1| < ε := by
    have h := hFci x hx1
    rw [hder_id] at h
    simpa only [norm_one] using (abs_norm_sub_norm_le _ (1 : ℂ)).trans_lt h
  have hgerr : |‖deriv (G i) x‖ - ‖ell‖| < ε :=
    (abs_norm_sub_norm_le _ _).trans_lt (by simpa only [hder_aff] using hGci x hx1)
  rw [abs_lt] at hferr hgerr
  have hb₁ : 1 - ε < ‖deriv (G i) x‖ := lt_of_lt_of_le
    (lt_min (by linarith) (by linarith [hferr.1])) hb.1
  have hb₂ : ‖deriv (G i) x‖ < 1 + ε := lt_of_le_of_lt hb.2
    (max_lt (by linarith) (by linarith [hferr.2]))
  have hab : |‖ell‖ - 1| < 2 * ε := abs_lt.mpr ⟨by linarith [hgerr.2], by linarith [hgerr.1]⟩
  dsimp [ε] at hab
  linarith [abs_nonneg (‖ell‖ - 1)]

private theorem orbit_at_origin {ι : Type} {l : Filter ι} {A : ι → ℂ → S}
    {f : ι → S → S} {P : ι → ℂ → ℂ} {p : ℂ → ℂ}
    (h : _root_.TendstoLocallyUniformlyOn P p l univ) (hp : Continuous p)
    (hA : ∀ R > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) R,
      A i (P i z) = f i (A i z))
    (j : ℕ) :
    Tendsto (fun i => (P i)^[j] 0) l (𝓝 (p^[j] 0)) ∧
      ∀ᶠ i in l, A i ((P i)^[j] 0) = (f i)^[j] (A i 0) := by
  induction j with
  | zero => simpa using (tendsto_const_nhds (x := (0 : ℂ)))
  | succ j ih =>
    let z := p^[j] 0
    have hz : ∀ᶠ i in l, (P i)^[j] 0 ∈ ball z 1 :=
      ih.1.eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    obtain ⟨R, hR, hsub⟩ := compact_contains (isCompact_closedBall z 1)
    refine ⟨?_, ?_⟩
    · apply Metric.tendsto_nhds.2
      intro ε hε
      have he := locallyUniform_bound h (isCompact_closedBall z 1)
        (show 0 < ε / 2 by positivity)
      have hp' := Metric.tendsto_nhds.1 (hp.continuousAt.tendsto.comp ih.1) (ε / 2) (by positivity)
      filter_upwards [hz, he, hp'] with i hzi hei hpi
      rw [iterate_succ_apply', iterate_succ_apply']
      exact (dist_triangle _ (p ((P i)^[j] 0)) _).trans_lt
        (by simp only [dist_eq_norm, comp_apply] at hpi ⊢
            linarith [hei _ (ball_subset_closedBall hzi)])
    · filter_upwards [hz, hA R hR, ih.2] with i hzi hi hii
      rw [iterate_succ_apply', iterate_succ_apply', hi _ (hsub (ball_subset_closedBall hzi)), hii]

private theorem affine_rotation_return {ell : ℂ} (hell : ‖ell‖ = 1) (hn : ell ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ j : ℕ, 0 < j ∧ ‖(fun z : ℂ => 1 + ell * z)^[j] 0‖ < δ := by
  let L (z : ℂ) := 1 + ell * z
  let p : ℂ := 1 / (1 - ell)
  have hp : L p = p := by
    dsimp [L, p]
    field_simp [sub_ne_zero.mpr hn.symm]
    ring
  have hi : Isometry L := Isometry.of_dist_eq fun u v => by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(1 + ell * u) - (1 + ell * v)‖ = _
    rw [show (1 + ell * u) - (1 + ell * v) = ell * (u - v) by ring, norm_mul, hell, one_mul]
  have hiter (n : ℕ) : Isometry (L^[n]) := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => rw [iterate_succ]; exact ih.comp hi
  have hbounded : ∀ j : ℕ, L^[j] 0 ∈ closedBall p (dist 0 p) := by
    intro j
    have hfp : L^[j] p = p := (show IsFixedPt L p from hp).iterate j
    rw [mem_closedBall]
    calc
      dist (L^[j] 0) p = dist (L^[j] 0) (L^[j] p) := by rw [hfp]
      _ = dist 0 p := (hiter j).dist_eq 0 p
      _ ≤ dist 0 p := le_rfl
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall p (dist 0 p)).exists_mapClusterPt
    (f := atTop) (u := fun j => L^[j] 0) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hbounded)))
  have hnear := hx.frequently (isOpen_ball.mem_nhds (mem_ball_self (show 0 < δ / 2 by positivity)))
  obtain ⟨n, hn'⟩ := hnear.exists
  obtain ⟨m, hm, hm'⟩ := (hnear.and_eventually (eventually_ge_atTop (n + 1))).exists
  refine ⟨m - n, by omega, ?_⟩
  have hd := dist_triangle (L^[m] 0) x (L^[n] 0)
  have hnear' : dist (L^[m] 0) (L^[n] 0) < δ := by
    rw [dist_comm x] at hd
    have hmn := mem_ball.mp hm
    have hnn := mem_ball.mp hn'
    linarith
  rw [← dist_zero_right, ← (hiter n).dist_eq, ← iterate_add_apply, Nat.add_sub_of_le (by omega)]
  exact hnear'

private theorem positive_carry (r : CylinderReturn) (j : ℕ) (hj : 0 < j)
    (hq : j < returnDenominator r.h r.k) :
    ∃ e < j, ∃ a, 0 < a ∧ a < r.h ∧ a + e * r.h = j * r.k := by
  have hh : (0 : ℤ) < r.h := by exact_mod_cast r.times.1.trans r.times.2
  have hkh : (r.k : ℤ) < r.h := by exact_mod_cast r.times.2
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  let E := carryQuotient r.h r.k j
  let A := carryRemainder r.h r.k j
  have he : 0 ≤ E ∧ E < (j : ℤ) := by
    change 0 ≤ (j : ℤ) * r.k / r.h ∧ (j : ℤ) * r.k / r.h < j
    have hk : (0 : ℤ) < r.k := by exact_mod_cast r.times.1
    exact ⟨Int.ediv_nonneg (mul_nonneg hj'.le hk.le) hh.le, (Int.ediv_lt_iff_lt_mul hh).mpr
      (mul_lt_mul_of_pos_left hkh hj')⟩
  have ha := carryRemainder_bounds r.h r.k r.times (j : ℤ)
  have hn : A ≠ 0 := by
    intro hzero
    have hd := (carryRemainder_eq_zero_iff r.h r.k r.times (j : ℤ)).mp hzero
    have hdn : returnDenominator r.h r.k ∣ j := by exact_mod_cast hd
    exact (not_le_of_gt hq) (Nat.le_of_dvd hj hdn)
  have hA : 0 < A ∧ A < (r.h : ℤ) := ⟨lt_of_le_of_ne ha.1 (Ne.symm hn), ha.2⟩
  have hEcast := Int.toNat_of_nonneg he.1
  have hAcast := Int.toNat_of_nonneg ha.1
  refine ⟨E.toNat, ?_, A.toNat, ?_, ?_, ?_⟩
  · exact_mod_cast (show (E.toNat : ℤ) < j by rw [hEcast]; exact he.2)
  · exact_mod_cast (show (0 : ℤ) < A.toNat by rw [hAcast]; exact hA.1)
  · exact_mod_cast (show (A.toNat : ℤ) < r.h by rw [hAcast]; exact hA.2)
  · exact_mod_cast (show (A.toNat : ℤ) + (E.toNat : ℤ) * r.h = (j : ℤ) * r.k by
      rw [hAcast, hEcast]
      exact sub_add_cancel _ _)

private theorem exclude_rotation {ι : Type} {l : Filter ι} [l.NeBot]
    {r : ι → CylinderReturn} {C : ι → CylinderData} {y : ι → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hn : ∀ᶠ i in l, NoShortReturn (r i) (C i) (y i) δ)
    (hq : Tendsto (fun i => returnDenominator (r i).h (r i).k) l atTop)
    (hd : ∀ᶠ i in l, (C i).step (r i) (y i) ≠ 0)
    (hpre : ∀ a : ι → ℕ, (∀ i, a i ≤ (r i).h) → ∀ R > (0 : ℝ),
      ∀ᶠ i in l, MapsTo ((r i).iterate (a i) ∘ (C i).chart (r i) (y i))
        (ball 0 R) finiteChart.source ∧ UnivalentOn (ball 0 R)
        (normalizedPrefix (r i) (C i) (y i) (a i)))
    (hF : _root_.TendstoLocallyUniformlyOn
      (fun i => normalizedPrefix (r i) (C i) (y i) (r i).h) id l univ)
    {ell : ℂ}
    (hG : _root_.TendstoLocallyUniformlyOn
      (fun i => normalizedPrefix (r i) (C i) (y i) (r i).k) (fun z => 1 + ell * z) l univ) :
    ell = 1 := by
  by_contra hell
  have hmod := common_multiplier_limit hell hd hpre hF hG
  obtain ⟨j, hj, hjδ⟩ := affine_rotation_return hmod hell hδ
  let A i := sphereFinite ∘ (C i).chart (r i) (y i)
  let F i := normalizedPrefix (r i) (C i) (y i) (r i).h
  let G i := normalizedPrefix (r i) (C i) (y i) (r i).k
  have hsphere (a : ι → ℕ) (ha : ∀ i, a i ≤ (r i).h) (R : ℝ) (hR : 0 < R) :
      ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) R, A i (normalizedPrefix (r i) (C i) (y i) (a i) z) =
        (r i).affineMap.map.val^[a i] (A i z) := by
    filter_upwards [hd, hpre a ha R hR] with i hdi hi z hz
    exact (prefix_sphere _ _ hdi (hi.1 hz)).symm
  have hFpow n := orbit_at_origin hF continuous_id
    (hsphere (fun i => (r i).h) (fun _ => le_rfl)) n
  have hGpow := orbit_at_origin hG (continuous_const.add (continuous_const.mul continuous_id))
    (hsphere (fun i => (r i).k) (fun i => (r i).times.2.le)) j
  have hFb : ∀ᶠ i in l, ∀ e ∈ Finset.range j,
      (F i)^[e] 0 ∈ ball 0 δ ∧ A i ((F i)^[e] 0) =
        ((r i).affineMap.map.val^[(r i).h])^[e] (A i 0) := by
    apply (Finset.eventually_all _).mpr
    intro e _
    have hb := (hFpow e).1
    rw [iterate_id] at hb
    exact (hb.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))).and (hFpow e).2
  have hGb := hGpow.1.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hjδ))
  have hqj := (tendsto_atTop.1 hq) (j + 1)
  have hfalse : ∀ᶠ i in l, False := by
    filter_upwards [hn, hFb, hGb, hGpow.2, hqj] with i hni hFi hGi hGre hqi
    obtain ⟨e, he, a, ha, hah, hae⟩ := positive_carry (r i) j hj hqi
    obtain ⟨hEin, hEeq⟩ := hFi e (Finset.mem_range.mpr he)
    apply hni a ha hah ((F i)^[e] 0) hEin ((G i)^[j] 0) hGi
    change (r i).affineMap.map.val^[a] (A i ((F i)^[e] 0)) = A i ((G i)^[j] 0)
    rw [hEeq, hGre, ← iterate_mul, ← iterate_mul, ← iterate_add_apply,
      Nat.mul_comm (r i).h e, Nat.mul_comm (r i).k j, hae]
  exact (hfalse.exists).choose_spec

private theorem slope_converges {ι : Type} {l : Filter ι} {D : ι → ℂ} {α : ℝ}
    (hbounded : ∀ᶠ i in l, ‖D i - 1‖ ≤ α)
    (huniq : ∀ (t : Filter ι) [t.NeBot], t ≤ l → ∀ ell,
      Tendsto D t (𝓝 ell) → ell = 1) : Tendsto D l (𝓝 1) := by
  by_contra hn
  obtain ⟨ε, he⟩ := not_forall.mp (mt Metric.tendsto_nhds.mpr hn)
  obtain ⟨hε, hbad⟩ := not_imp.mp he
  let K := closedBall (1 : ℂ) α \ ball (1 : ℂ) ε
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hfreq : ∃ᶠ i in l, D i ∈ K := by
    have hb : ∃ᶠ i in l, ¬ dist (D i) 1 < ε := by simpa [not_eventually] using hbad
    exact (hb.and_eventually hbounded).mono fun i hi =>
      ⟨mem_closedBall_iff_norm.mpr hi.2, hi.1⟩
  obtain ⟨ell, helK, hc⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  let t := l ⊓ comap D (𝓝 ell)
  have ht : t.NeBot := by
    apply neBot_inf_comap_iff_map.mpr
    rw [inf_comm]
    exact hc.clusterPt
  let _ : t.NeBot := ht
  have he := huniq t inf_le_left ell (show Tendsto D t (𝓝 ell) from
    tendsto_iff_comap.mpr inf_le_right)
  exact helK.2 (he ▸ mem_ball_self hε)

private theorem improve {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData} {α δ : ℝ}
    (hδ : 0 < δ) (hiso : HeightIsolation l r C δ)
    (hin : CylinderInput l r) (ht : Tendsto (fun i => (C i).τ) l (𝓝 0))
    (hs : ∀ᶠ i in l, StoppedWindowBounds (r i) (C i) α)
    (hisolate : ∀ w s : ι → ℂ,
      LocalAffineIsolation l (fun i => (r i).affineMap.map.val) (fun i => (r i).h) w s →
      AffineIsolationConclusion l (fun i => (r i).affineMap) (fun i => (r i).h) w s) :
    CylinderImprovement l r C := by
  obtain ⟨hlong, hradius⟩ := improve_long hδ hiso ht hs hisolate
  have hzero := hs.mono fun _ hi => graph_zero hi.2.1
  have hq := returnDenominator_tendsto_atTop l (fun i => (r i).affineMap.map.val)
    (fun i => (r i).h) (fun i => (r i).k) (fun i => (r i).p)
    (Eventually.of_forall fun i => (r i).times) hin.1
  have hchoose (y : ι → ℝ) (hy : ∀ᶠ i in l, y i ∈ (C i).heights.withEnds) :
      let G i := normalizedPrefix (r i) (C i) (y i) (r i).k
      (∀ R > (0 : ℝ), ∀ᶠ i in l, ∀ u ∈ ball (0 : ℂ) R,
        u ∈ normalizedReturnDomain (r i).affineMap.map.val (r i).k
          ((C i).center (y i)) ((C i).step (r i) (y i))) ∧
      _root_.TendstoLocallyUniformlyOn G (fun u => u + 1) l univ ∧
      Tendsto (fun i => deriv (G i) 0) l (𝓝 1) := by
    dsimp only
    let G i := normalizedPrefix (r i) (C i) (y i) (r i).k
    let F i := normalizedPrefix (r i) (C i) (y i) (r i).h
    have hd : ∀ᶠ i in l, (C i).step (r i) (y i) ≠ 0 := by
      filter_upwards [hy, hs] with i hyi hsi
      exact (graph_scale hsi.2.1 hyi).2
    have hr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, 0 < (r i).radius ((C i).center (y i)) ∧
        ‖(C i).step (r i) (y i)‖ / (r i).radius ((C i).center (y i)) < ε := by
      filter_upwards [hy, hradius ε hε] with i hyi hi
      exact hi _ hyi
    obtain ⟨hbounded, hpre, happ⟩ := expanding_short hy hs hr
    have hF : _root_.TendstoLocallyUniformlyOn F id l univ := by
      apply locallyUniform_of_compacts
      intro L hL ε hε
      filter_upwards [hy, (hlong L hL).2 ε hε] with i hyi hi z hz
      exact hi _ hyi _ hz
    have hD : Tendsto (fun i => deriv (G i) 0) l (𝓝 1) := by
      apply slope_converges hbounded
      intro t _ htl ell hell
      have hG := affine_from_slope hell (fun R hR ε hε => (happ R hR ε hε).filter_mono htl)
      have hFt : _root_.TendstoLocallyUniformlyOn F id t univ :=
        locallyUniform_of_compacts fun L hL ε hε =>
          (locallyUniform_bound hF hL hε).filter_mono htl
      apply exclude_rotation hδ _ (hq.mono_left htl) (hd.filter_mono htl) _ hFt hG
      · exact (by
          filter_upwards [hy, hiso] with i hyi hii
          exact hii.1 _ hyi : ∀ᶠ i in l, NoShortReturn (r i) (C i) (y i) δ).filter_mono htl
      · exact fun a ha R hR => (hpre a ha R hR).filter_mono htl
    refine ⟨?_, ?_, hD⟩
    · intro R hR
      filter_upwards [hd, hpre (fun i => (r i).k) (fun i => (r i).times.2.le) R hR]
        with i hdi hi u hu
      exact ⟨hdi, hi.1 hu⟩
    · have he : (fun z : ℂ => 1 + (1 : ℂ) * z) = (fun z => z + 1) := by
        funext z
        rw [one_mul, add_comm]
      exact he ▸ affine_from_slope hD happ
  refine ⟨⟨δ, hδ, hiso⟩, hlong, ?_, hradius, ?_⟩
  · intro L hL
    obtain ⟨R, hR, hsub⟩ := compact_contains hL
    refine ⟨eventually_all_heights hzero (fun y hy => ((hchoose y hy).1 R hR).mono
      fun i hi u hu => hi _ (hsub hu)), fun ε hε => eventually_all_heights hzero fun y hy => ?_⟩
    exact locallyUniform_bound (hchoose y hy).2.1 hL hε
  · intro ε hε
    apply eventually_all_heights hzero
    intro y hy
    filter_upwards [hy, hs, hradius 1 one_pos, Metric.tendsto_nhds.mp (hchoose y hy).2.2 ε hε]
      with i hyi hsi hri hdi
    rw [← prefix_deriv_at_zero _ _ _ (graph_scale hsi.2.1 hyi).2
      (finite_iterate_diff_at_center _ _ (hri _ hyi).1)]
    rwa [dist_eq_norm] at hdi

theorem rtImprove_conditional (hisolate : rtAffineIsolation_type) : rtImprove_type := by
  obtain ⟨α, hα, δ, hδ, hp⟩ := propagate_stopped
  refine ⟨α, hα, ?_⟩
  intro f outer inner r C he hsetup hin ht hs
  apply improve hδ (hp hin ht hs) hin ht hs
  intro w s hw
  have he' : (fun i => (r i).affineMap) = (fun i => f i.1) := funext he
  have hmap : (fun i => (r i).affineMap.map.val) = (fun i => (f i.1).map.val) :=
    congrArg (fun F => fun i => (F i).map.val) he'
  rw [he']
  rw [hmap] at hw
  exact hisolate f outer inner (fun l n => (r (l, n)).h) w s hsetup hw

theorem rtImproveFixed_conditional (hisolate : rtAffineIsolationFixed_type) : rtImproveFixed_type := by
  obtain ⟨α, hα, δ, hδ, hp⟩ := propagate_stopped
  refine ⟨α, hα, ?_⟩
  intro f u r C he hsetup hin ht hs
  apply improve hδ (hp hin ht hs) hin ht hs
  intro w s hw
  have he' : (fun i => (r i).affineMap) = (fun _ => f) := funext he
  have hmap : (fun i => (r i).affineMap.map.val) = (fun _ => f.map.val) :=
    congrArg (fun F => fun i => (F i).map.val) he'
  rw [he']
  rw [hmap] at hw
  exact hisolate f u (fun i => (r i).h) w s hsetup hw

end YeChenII

theorem _root_.«YeChenII».«rtImprove» : _root_.«YeChenII».«RtImproveSpec».«rtImprove_type» :=
  @_root_.«YeChenII».«rtImprove_conditional» (@_root_.«YeChenII».«rtAffineIsolation»)
theorem _root_.«YeChenII».«rtImproveFixed» : _root_.«YeChenII».«RtImproveSpec».«rtImproveFixed_type» :=
  @_root_.«YeChenII».«rtImproveFixed_conditional» (@_root_.«YeChenII».«rtAffineIsolationFixed»)
