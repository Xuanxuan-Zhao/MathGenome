import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtInfinite
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtConstant
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Order.Interval.Set.Infinite

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff NNReal

namespace YeChenII

open private iterate_holomorphic iterate_nonconstant finite_iterate_holomorphic
  critical_at_iterate_of_orbit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private chart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

open RtInfiniteSpec RtCylDataSpec

private theorem return_continuous (r : CylinderReturn) (a : ℕ) :
    Continuous (RatdefsSpec.ratIterate r.affineMap.map a) := by
  have h := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp
    (iterate_holomorphic r.affineMap.map a)
  exact continuous_iff_continuousAt.mpr (fun p => (h.2 p (mem_univ p)).1)

private theorem finite_iterate_source (r : CylinderReturn) (a : ℕ) :
    IsOpen {z : ℂ | r.iterate a z ∈ finiteChart.source} :=
  D12Complex.finiteChart_homeomorph.1.preimage
    ((return_continuous r a).comp (OnePoint.continuous_coe (X := ℂ)))

private theorem finite_iterate_on_source (r : CylinderReturn) (a : ℕ) :
    HolomorphicOn {z : ℂ | r.iterate a z ∈ finiteChart.source} (r.finiteIterate a) :=
  finite_iterate_holomorphic r.affineMap.map a (finite_iterate_source r a) (fun _ hz => hz)

private theorem finite_iterate_repr (r : CylinderReturn) (a : ℕ) {z : ℂ}
    (hz : r.iterate a z ∈ finiteChart.source) :
    sphereFinite (r.finiteIterate a z) = r.iterate a z :=
  finiteChart.left_inv hz

private theorem long_iterate_critical_at_infty (r : CylinderReturn) :
    sphereInfty ∈ DegreeDefsSpec.criticalSet univ (RatdefsSpec.ratIterate r.affineMap.map r.h) := by
  apply critical_at_iterate_of_orbit r.affineMap.map (a := 0)
  · exact lt_trans r.times.1 r.times.2
  · change (r.affineMap.map.val^[0]) sphereInfty ∈ DegreeDefsSpec.criticalSet univ r.affineMap.map.val
    simpa using r.affineMap.infinity_critical

/-- The finite value of the long return cannot have linear growth at infinity. -/
private theorem long_iterate_not_comparable_at_infty (r : CylinderReturn) :
    ∀ᶠ z : ℂ in cocompact ℂ, r.iterate r.h z ∈ finiteChart.source →
      ¬ (‖z‖ / 2 ≤ ‖r.finiteIterate r.h z‖ ∧ ‖r.finiteIterate r.h z‖ ≤ 2 * ‖z‖) := by
  let F := RatdefsSpec.ratIterate r.affineMap.map r.h
  have hf : Tendsto (F ∘ sphereFinite) (cocompact ℂ) (𝓝 (F sphereInfty)) :=
    (return_continuous r r.h).continuousAt.tendsto.comp
      (OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact)
  by_cases hfin : F sphereInfty ∈ finiteChart.source
  · have hfc : ContinuousAt finiteChart (F sphereInfty) :=
      (chart_continuous (M := .sphere) .finite) hfin
    have hb := ((hfc.tendsto.comp hf).norm).eventually
      (gt_mem_nhds (show ‖finiteChart (F sphereInfty)‖ < ‖finiteChart (F sphereInfty)‖ + 1 by linarith))
    filter_upwards [hb, tendsto_norm_cocompact_atTop.eventually_ge_atTop
      (2 * (‖finiteChart (F sphereInfty)‖ + 1))] with z hz hz' _ h
    change ‖r.finiteIterate r.h z‖ < _ at hz
    linarith [h.1]
  · have hF : F sphereInfty = sphereInfty := not_ne_iff.mp hfin
    have hs : sphereInfty ∈ infinityChart.source := OnePoint.infty_ne_coe 0
    let g := GermSpec.coordinateMap (M := .sphere) (N := .sphere) .reciprocal .reciprocal F
    have hh := iterate_holomorphic r.affineMap.map r.h
    have ha : DifferentiableAt ℂ g 0 := by
      obtain ⟨U, hU, hhol⟩ := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp hh).2
        sphereInfty (mem_univ _) |>.2 .reciprocal .reciprocal hs (show F sphereInfty ∈ infinityChart.source from hF.symm ▸ hs)
      exact hhol.2 0 hU
    have hd : deriv g 0 = 0 :=
      ((Germs.derivative_order (M := .sphere) (N := .sphere)
        .reciprocal .reciprocal hh (iterate_nonconstant r.affineMap.map r.h)
          (mem_univ _) hs (show F sphereInfty ∈ infinityChart.source from hF.symm ▸ hs)).2).mp (long_iterate_critical_at_infty r)
    have hzero : g 0 = 0 := by
      change infinityChart (F (infinityChart.symm 0)) = 0
      rw [show infinityChart.symm 0 = sphereInfty by change D12Complex.infinityParametrization 0 = _; simp [D12Complex.infinityParametrization]]
      rw [hF]
      rfl
    have hsmall : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖⁻¹ * ‖g u‖ < (1 / 2 : ℝ) := by
      have hd₀ := ha.hasDerivAt
      rw [hd] at hd₀
      have ht := hasDerivAt_iff_tendsto.mp hd₀
      simp only [sub_zero, hzero, smul_zero] at ht
      exact ht.eventually (gt_mem_nhds (by norm_num))
    have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) :=
      by rw [← cobounded_eq_cocompact]; exact Filter.tendsto_inv₀_cobounded
    filter_upwards [hi.eventually hsmall, tendsto_norm_cocompact_atTop.eventually_ge_atTop 1]
      with z hz hz' hfz hh'
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz'
    have hf0 : 0 < ‖r.finiteIterate r.h z‖ := by linarith [hh'.1]
    have hre : g z⁻¹ = (r.finiteIterate r.h z)⁻¹ := by
      change infinityChart (F (infinityChart.symm z⁻¹)) = _
      have hinv : infinityChart.symm z⁻¹ = sphereFinite z := by
        exact infinityChart.left_inv (show sphereFinite z ∈ infinityChart.source from
          fun h => hz0 (OnePoint.coe_injective h))
      rw [hinv]
      change infinityChart (r.iterate r.h z) = _
      rw [← finite_iterate_repr r r.h hfz]
      rfl
    rw [hre, norm_inv, inv_inv, norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hf0] at hz
    linarith [hh'.2]

private theorem bounded_centers (r : CylinderReturn) (C : CylinderData)
    (hs : windowClosureStopBounds r C) :
    ∃ M ≥ (1 : ℝ), ∀ y ∈ C.heights.withEnds, ‖C.center y‖ ≤ M := by
  obtain ⟨hτ, ht, α, hα, hα', hstop⟩ := hs
  obtain ⟨c, hc⟩ := exists_finite_critical r.affineMap.map r.affineMap.degree_ge_two
  have hr : ∀ w, r.radius w ≤ dist w c := fun w =>
    iterateUnivalenceRadius_le_dist_critical r.affineMap.map r.h r.affineMap.degree_ge_two
      r.affineMap.infinity_critical (lt_trans r.times.1 r.times.2) w c hc
  have he := long_iterate_not_comparable_at_infty r
  rw [← cobounded_eq_cocompact] at he
  obtain ⟨B, _, hB⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp he
  refine ⟨max 1 (max B ‖c‖), le_max_left .., fun y hy => le_of_not_gt fun hm => ?_⟩
  have hBc : B ≤ ‖C.center y‖ := le_trans (le_max_of_le_right (le_max_left _ _)) hm.le
  have hcc : ‖c‖ ≤ ‖C.center y‖ := le_trans (le_max_of_le_right (le_max_right _ _)) hm.le
  obtain ⟨hne, hd, hF⟩ := hstop y hy
  have hρ : ‖C.step r y‖ ≤ 2 * ‖C.center y‖ := by
    calc
      ‖C.step r y‖ ≤ α * r.radius (C.center y) := hd
      _ ≤ α * dist (C.center y) c := mul_le_mul_of_nonneg_left (hr _) hα.le
      _ ≤ dist (C.center y) c := mul_le_of_le_one_left dist_nonneg hα'
      _ ≤ ‖C.center y‖ + ‖c‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * ‖C.center y‖ := by linarith
  obtain ⟨hfin, hclose⟩ := hF 0 (by simp)
  simp only [mul_zero, add_zero] at hfin hclose
  have hclose' : ‖r.finiteIterate r.h (C.center y) - C.center y‖ ≤ ‖C.center y‖ / 2 := by
    refine hclose.trans ((mul_le_mul_of_nonneg_left hρ hτ.le).trans ?_)
    nlinarith [norm_nonneg (C.center y)]
  exact hB hBc hfin ⟨by linarith [norm_le_insert (r.finiteIterate r.h (C.center y)) (C.center y)],
    by linarith [norm_le_insert' (r.finiteIterate r.h (C.center y)) (C.center y), norm_nonneg (C.center y)]⟩


private theorem chart_ball_coordinates (r : CylinderReturn) (C : CylinderData)
    (y : ℝ) (hd : C.step r y ≠ 0) {z : ℂ}
    (hz : dist z (C.center y) ≤ 100 * ‖C.step r y‖) :
    ∃ u ∈ closedBall (0 : ℂ) 100, z = C.center y + C.step r y * u := by
  use (z - C.center y) / C.step r y
  constructor
  · rw [mem_closedBall, dist_zero_right, norm_div, div_le_iff₀ (norm_pos_iff.mpr hd)]
    simpa [dist_eq_norm] using hz
  · field_simp
    ring

private theorem finite_iterate_estimate (r : CylinderReturn) (C : CylinderData)
    (y : ℝ) (hd : C.step r y ≠ 0)
    (hs : CylinderStopLongReturnBound r C.τ (C.center y))
    {z : ℂ} (hz : dist z (C.center y) ≤ 5 * ‖C.step r y‖) :
    r.iterate r.h z ∈ finiteChart.source ∧
      ‖r.finiteIterate r.h z - z‖ ≤ C.τ * ‖C.step r y‖ ∧
      ‖deriv (r.finiteIterate r.h) z - 1‖ ≤ C.τ := by
  let d := C.step r y
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hb : ∀ v ∈ closedBall z ‖d‖, r.iterate r.h v ∈ finiteChart.source ∧
      ‖r.finiteIterate r.h v - v‖ ≤ C.τ * ‖d‖ := by
    intro v hv
    obtain ⟨u, hu, he⟩ := chart_ball_coordinates r C y hd
      (show dist v (C.center y) ≤ 100 * ‖d‖ from
        (dist_triangle v z _).trans (by
          have hh := mem_closedBall.mp hv
          nlinarith))
    rw [he]
    exact hs u hu
  have hf := finite_iterate_on_source r r.h
  have hsub : DifferentiableOn ℂ (fun v => r.finiteIterate r.h v - v) (closedBall z ‖d‖) :=
    (fun v hv => (hf.2 v (hb v hv).1).differentiableWithinAt.sub
      differentiableWithinAt_id)
  have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hdpos
    (hsub.diffContOnCl_ball Subset.rfl) (fun v hv => (hb v (sphere_subset_closedBall hv)).2)
  have hzfin := hb z (mem_closedBall_self hdpos.le)
  refine ⟨hzfin.1, hzfin.2, ?_⟩
  change ‖deriv (r.finiteIterate r.h - id) z‖ ≤ _ at hca
  rwa [deriv_sub (hf.2 z hzfin.1) differentiableAt_id, deriv_id,
    mul_div_cancel_right₀ _ hdpos.ne'] at hca

theorem cylinderWindowClosure : cylinderWindowClosure_type := by
  intro r C hs hw
  obtain ⟨M, hM, hb⟩ := bounded_centers r C hs
  obtain ⟨c, hc⟩ := exists_finite_critical r.affineMap.map r.affineMap.degree_ge_two
  rcases hs with ⟨hτ, ht, α, hα, hα', hstop⟩
  let D := M + ‖c‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hstep : ∀ y ∈ C.heights.withEnds, ‖C.step r y‖ ≤ D := by
    intro y hy
    calc
      ‖C.step r y‖ ≤ α * r.radius (C.center y) := (hstop y hy).2.1
      _ ≤ α * dist (C.center y) c := mul_le_mul_of_nonneg_left
        (iterateUnivalenceRadius_le_dist_critical r.affineMap.map r.h
          r.affineMap.degree_ge_two r.affineMap.infinity_critical
          (lt_trans r.times.1 r.times.2) _ c hc) hα.le
      _ ≤ dist (C.center y) c := mul_le_of_le_one_left dist_nonneg hα'
      _ ≤ ‖C.center y‖ + ‖c‖ := dist_le_norm_add_norm _ _
      _ ≤ D := add_le_add_left (hb y hy) _
  let V : Set ℂ := ⋃ y ∈ C.heights.withEnds, C.W '' closedBall (C.graph y) 4
  have hv : ∀ z ∈ V, ‖z‖ ≤ M + 5 * D ∧
      r.iterate r.h z ∈ finiteChart.source ∧ ‖r.finiteIterate r.h z‖ ≤ M + (5 + C.τ) * D ∧
      ‖deriv (r.finiteIterate r.h) z - 1‖ ≤ C.τ := by
    intro z hz
    simp only [V, mem_iUnion, mem_image] at hz
    obtain ⟨y, hy, u, hu, rfl⟩ := hz
    have hne := (hstop y hy).1
    let v := u - C.graph y
    have h4 : ‖v‖ ≤ 4 := by simpa [v, dist_eq_norm] using hu
    have h8 : v ∈ closedBall (0 : ℂ) 8 := by simp [h4.trans (by norm_num : (4 : ℝ) ≤ 8)]
    have hv' : C.graph y + v = u := by dsimp [v]; abel
    have herr := hw y hy v h8
    rw [hv'] at herr
    have hnorm : ‖C.inverseChart r y (C.W u)‖ ≤ 5 := by
      linarith [norm_le_insert' (C.inverseChart r y (C.W u)) v]
    have hdist : dist (C.W u) (C.center y) ≤ 5 * ‖C.step r y‖ := by
      rwa [RtCylDataSpec.CylinderData.inverseChart, norm_div,
        div_le_iff₀ (norm_pos_iff.mpr hne), ← dist_eq_norm] at hnorm
    obtain ⟨hf, hdiff, hderiv⟩ := finite_iterate_estimate r C y hne (hstop y hy).2.2 hdist
    have hn : ‖C.W u‖ ≤ M + 5 * D := by
      have h := (hdist.trans (mul_le_mul_of_nonneg_left (hstep y hy) (by norm_num)))
      rw [dist_eq_norm] at h
      linarith [hb y hy, norm_le_insert' (C.W u) (C.center y)]
    exact ⟨hn, hf, by
      have h := hdiff.trans (mul_le_mul_of_nonneg_left (hstep y hy) hτ.le)
      linarith [norm_le_insert' (r.finiteIterate r.h (C.W u)) (C.W u)], hderiv⟩
  change IsCompact (closure V) ∧ _
  have hk : IsCompact (closure V) := by
    apply (isCompact_closedBall (0 : ℂ) (M + 5 * D)).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun z hz => mem_closedBall_zero_iff.mpr (hv z hz).1) isClosed_closedBall
  let B := sphereFinite '' closedBall (0 : ℂ) (M + (5 + C.τ) * D)
  have hB : IsClosed B :=
    ((isCompact_closedBall _ _).image (OnePoint.continuous_coe (X := ℂ))).isClosed
  have hfin : ∀ z ∈ closure V, r.iterate r.h z ∈ finiteChart.source := by
    have he : closure V ⊆ (fun z => r.iterate r.h z) ⁻¹' B := by
      apply closure_minimal _ (hB.preimage
        ((return_continuous r r.h).comp (OnePoint.continuous_coe (X := ℂ))))
      intro z hz
      obtain ⟨_, hf, hb', _⟩ := hv z hz
      exact ⟨r.finiteIterate r.h z, mem_closedBall_zero_iff.mpr hb', finite_iterate_repr r r.h hf⟩
    intro z hz
    obtain ⟨v, _, hv⟩ := he hz
    change sphereFinite v = r.iterate r.h z at hv
    rw [← hv]
    exact OnePoint.coe_ne_infty v
  let U := {z : ℂ | r.iterate r.h z ∈ finiteChart.source}
  have hcont : ContinuousOn (fun z => ‖deriv (r.finiteIterate r.h) z - 1‖) U :=
    (((show DifferentiableOn ℂ (r.finiteIterate r.h) U from
        fun z hz => ((finite_iterate_on_source r r.h).2 z hz).differentiableWithinAt).deriv
      (finite_iterate_source r r.h)).continuousOn.sub continuousOn_const).norm
  have hderiv : ∀ z ∈ closure V, ‖deriv (r.finiteIterate r.h) z - 1‖ ≤ C.τ := by
    intro z hz
    have : NeBot (𝓝[V] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact le_of_tendsto
      ((hcont z (hfin z hz)).mono_left (nhdsWithin_mono _ (fun v hv' => hfin v (subset_closure hv'))))
      (Filter.mem_of_superset self_mem_nhdsWithin (fun v hv' => (hv v hv').2.2.2))
  refine ⟨hk, fun z hz => ⟨hfin z hz, (hderiv z hz).trans_lt (by linarith)⟩, ?_⟩
  intro a ha
  refine ⟨{z | r.iterate a z ∈ finiteChart.source}, ?_, finite_iterate_on_source r a,
    fun z hz => (finite_iterate_repr r a hz).symm⟩
  intro z hz
  by_contra hn
  have hi : r.iterate a z = sphereInfty := by
    exact not_ne_iff.mp hn
  have hc' := critical_at_iterate_of_orbit r.affineMap.map (p := sphereFinite z) ha
    (show r.iterate a z ∈ DegreeDefsSpec.criticalSet univ r.affineMap.map.val from
      hi ▸ r.affineMap.infinity_critical)
  have hzero : deriv (r.finiteIterate r.h) z = 0 :=
    ((Germs.derivative_order (M := .sphere) (N := .sphere) .finite .finite
      (iterate_holomorphic r.affineMap.map r.h) (iterate_nonconstant r.affineMap.map r.h)
      (mem_univ _) (OnePoint.coe_ne_infty z) (hfin z hz)).2).mp hc'
  have hh := hderiv z hz
  rw [hzero, zero_sub, norm_neg, norm_one] at hh
  linarith


private theorem cylinder_heights_convex (J : CylinderInterval) :
    Convex ℝ J.withEnds := by
  apply (show OrdConnected J.withEnds from ?_).convex
  constructor
  intro x hx y hy t ht
  exact ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr ht.1),
    (EReal.coe_le_coe_iff.mpr ht.2).trans hy.2⟩

private theorem cylinder_graph_lipschitz (r : CylinderReturn) (C : CylinderData)
    (hg : CylinderGraph r C)
    (hd : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ 1 / 10) :
    LipschitzOnWith (1 / 10 : ℝ≥0) C.x₀ C.heights.withEnds := by
  have hs : ContDiffOn ℝ ∞ C.x₀ C.heights.withEnds := hg.2.2.2.1
  refine (cylinder_heights_convex C.heights).lipschitzOnWith_of_nnnorm_derivWithin_le
    (hs.differentiableOn (by simp)) (fun y hy => ?_)
  exact_mod_cast (show ‖derivWithin C.x₀ C.heights.withEnds y‖ ≤ 1 / 10 from
    (Real.norm_eq_abs _).symm ▸ hd y hy)

private theorem graph_distance (C : CylinderData) (z : ℂ) :
    dist z (C.graph z.im) = |z.re - C.x₀ z.im| := by
  have he : z - C.graph z.im = ((z.re - C.x₀ z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [RtCylDataSpec.CylinderData.graph]
  rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]

private theorem window_maps_to_closure (C : CylinderData) {y : ℝ} {z : ℂ}
    (hy : y ∈ C.heights.withEnds) (hz : z ∈ closedBall (C.graph y) 4) :
    C.W z ∈ windowClosure C :=
  subset_closure (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, mem_image_of_mem _ hz⟩⟩)

private theorem cylinder_two_infinite_ends_impossible (r : CylinderReturn) (C : CylinderData)
    (hs : windowClosureStopBounds r C)
    (hg : CylinderGraph r C)
    (hw : CylinderWindowsOn C 8)
    (hv : CylinderWindowValueBound r C 8 (1 / 2))
    (hd : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ 1 / 10)
    (hL : CylinderLiftOnStrip C) (heq : CylinderLiftEquations r C)
    (hl : C.heights.lower = ⊥) (hu : C.heights.upper = ⊤) : False := by
  have hi : C.heights.withEnds = univ := by ext; simp [CylinderInterval.withEnds, hl, hu]
  have hstrip : C.heights.strip 4 = univ := by
    ext z
    simp only [CylinderInterval.strip, mem_ofPred_eq, hl, hu, mem_univ, iff_true]
    exact ⟨EReal.bot_lt_coe (z.im + 4), EReal.coe_lt_top (z.im - 4)⟩
  have hLip := cylinder_graph_lipschitz r C hg hd
  rw [hi, lipschitzOnWith_univ] at hLip
  have hdiff : Differentiable ℂ C.Δ := by
    intro z
    have h := hL.1.2 z (hstrip.symm ▸ mem_univ z)
    have he : C.lift - id = C.Δ := by
      funext w
      change w + C.Δ w - w = C.Δ w
      abel
    rw [← he]
    exact h.sub differentiableAt_id
  have hbound : ∀ z, ‖C.Δ z‖ ≤ 2 * C.τ := fun z => hL.2.2 z (hstrip.symm ▸ mem_univ z)
  have hconst : ∀ z, C.Δ z = C.Δ 0 :=
    fun z => hdiff.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
      ⟨2 * C.τ, fun _ ⟨v, hv⟩ => hv ▸ hbound v⟩) z 0
  obtain ⟨hK, _, hprefix⟩ := cylinderWindowClosure r C hs hv
  have hprefix' : ∀ a < r.h, ∃ U g, windowClosure C ⊆ U ∧ HolomorphicOn U g ∧
      ∀ z ∈ U, (r.affineMap.map.val^[a]) (sphereFinite z) = sphereFinite (g z) := by
    intro a ha
    obtain ⟨U, hU, hh, hre⟩ := hprefix a ha
    exact ⟨U, r.finiteIterate a, hU, hh, hre⟩
  have hopen : IsOpen (graphStrip C.x₀ 3) := by
    exact isOpen_lt ((Complex.continuous_re.sub
      (hLip.continuous.comp Complex.continuous_im)).abs) continuous_const
  have hball : ∀ {R : ℝ} {z : ℂ}, z ∈ graphStrip C.x₀ R → z ∈ ball (C.graph z.im) R := by
    intro R z hz
    rwa [mem_ball, graph_distance]
  have hY : ∀ y, y ∈ C.heights.withEnds := fun y => hi.symm ▸ mem_univ y
  obtain ⟨c, hc⟩ := constantDisplacementReturn r.affineMap r.h r.k r.times
    (windowClosure C) hK hprefix' C.x₀ hLip (C.Δ 0) C.τ (hbound 0) hs.2.1 C.W
    ⟨hopen, fun z hz => hw.1.2 z ((hw.2 _ (hY z.im)).1
      (ball_subset_closedBall (ball_subset_ball (by norm_num) (hball hz))))⟩
    (fun z hz => window_maps_to_closure C (hY z.im)
      (ball_subset_closedBall (ball_subset_ball (by norm_num) (hball hz)))) (by
      intro z hz
      have hb4 : z ∈ ball (C.graph z.im) 4 := ball_subset_ball (by norm_num) (hball hz)
      exact ⟨(heq.1 z.im (hY z.im) z hb4).2.2,
        by simpa only [RtCylDataSpec.CylinderData.lift, RtCylDataSpec.CylinderReturn.iterate, hconst z] using
          (heq.2 z.im (hY z.im) z hb4).2.2.2.1⟩)
  have h0 : (0 : ℂ) ∈ graphStrip C.x₀ 3 := by
    change |(0 : ℂ).re - C.x₀ (0 : ℂ).im| < 3
    simp [hg.2.2.1]
  have h1 : (1 : ℂ) ∈ graphStrip C.x₀ 3 := by
    change |(1 : ℂ).re - C.x₀ (1 : ℂ).im| < 3
    simp [hg.2.2.1]
  have hgraph : C.graph 0 = 0 := by simp [RtCylDataSpec.CylinderData.graph, hg.2.2.1]
  have h := (hw.2 0 (hY 0)).2
    (show (0 : ℂ) ∈ closedBall (C.graph 0) 8 by simp [hgraph])
    (show (1 : ℂ) ∈ closedBall (C.graph 0) 8 by simp [hgraph])
    ((hc h0).trans (hc h1).symm)
  norm_num at h


private def endFilter : CylinderEnd → Filter ℝ
  | .lower => atBot
  | .upper => atTop

private theorem eventually_shift_interior (J : CylinderInterval) (s : CylinderEnd)
    (h0 : 0 ∈ J.interior) (hs : J.infinite s) (t : ℝ) :
    ∀ᶠ y in endFilter s, y + t ∈ J.interior := by
  cases s with
  | upper =>
    have htop : J.upper = ⊤ := hs
    have ht := EReal.tendsto_coe_atTop.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
    filter_upwards [ht.eventually (lt_mem_nhds (h0.1.trans (EReal.coe_lt_top 0)))] with y hy
    exact ⟨hy, htop.symm ▸ EReal.coe_lt_top _⟩
  | lower =>
    have hbot : J.lower = ⊥ := hs
    have ht := EReal.tendsto_coe_atBot.comp (tendsto_atBot_add_const_right atBot t tendsto_id)
    filter_upwards [ht.eventually (gt_mem_nhds ((EReal.bot_lt_coe 0).trans h0.2))] with y hy
    exact ⟨hbot.symm ▸ EReal.bot_lt_coe _, hy⟩

private theorem atInfiniteEnd_eq (J : CylinderInterval) (s : CylinderEnd)
    (h0 : 0 ∈ J.interior) (hs : J.infinite s) :
    J.atInfiniteEnd s = endFilter s := by
  apply inf_eq_left.mpr
  rw [le_principal_iff]
  cases s <;> simpa [endFilter] using eventually_shift_interior J _ h0 hs 0

private theorem interior_subset_withEnds (J : CylinderInterval) :
    J.interior ⊆ J.withEnds := fun _ hy => ⟨hy.1.le, hy.2.le⟩

private theorem lift_displacement_holomorphic (C : CylinderData) (hL : CylinderLiftOnStrip C) :
    DifferentiableOn ℂ C.Δ (C.heights.strip 4) := by
  intro z hz
  have he : C.lift - id = C.Δ := by
    funext w
    change w + C.Δ w - w = C.Δ w
    abel
  rw [← he]
  exact ((hL.1.2 z hz).sub differentiableAt_id).differentiableWithinAt

private theorem displacement_end_limit (C : CylinderData) (s : CylinderEnd)
    (h0 : 0 ∈ C.heights.interior) (hs : C.heights.infinite s)
    (hL : CylinderLiftOnStrip C) :
    ∃ A : ℂ, ‖A‖ ≤ 2 * C.τ ∧
      ∀ z : ℂ, Tendsto (fun y => C.Δ (C.graph y + z)) (endFilter s) (𝓝 A) := by
  let upper : Bool := match s with | .lower => false | .upper => true
  let U := RtEndChartSpec.strip upper 0 none
  have hsub : U ⊆ C.heights.strip 4 := by
    intro z hz
    cases s with
    | upper =>
      have hi : 0 < z.im := hz.1
      exact ⟨h0.1.trans (EReal.coe_lt_coe_iff.mpr (by linarith)),
        (show C.heights.upper = ⊤ from hs).symm ▸ EReal.coe_lt_top _⟩
    | lower =>
      have hi : 0 < -z.im := hz.1
      exact ⟨(show C.heights.lower = ⊥ from hs).symm ▸ EReal.bot_lt_coe _,
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans h0.2⟩
  obtain ⟨g, _, _, hlim, _⟩ := periodicEndRemovable upper 0 C.Δ
    ((lift_displacement_holomorphic C hL).mono hsub) (fun z hz => hL.2.1 z (hsub hz))
    ⟨2 * C.τ, fun z hz => hL.2.2 z (hsub hz)⟩
  have ht : ∀ z : ℂ, Tendsto (fun y => RtEndChartSpec.height upper (C.graph y + z))
      (endFilter s) atTop := by
    intro z
    cases s with
    | upper =>
      simpa [upper, RtEndChartSpec.height, endFilter, RtCylDataSpec.CylinderData.graph]
        using tendsto_atTop_add_const_right atTop z.im tendsto_id
    | lower =>
      have he : (fun y => RtEndChartSpec.height upper (C.graph y + z)) =
          fun y => -(y + z.im) := by
        funext y
        simp [upper, RtEndChartSpec.height, RtCylDataSpec.CylinderData.graph]
      rw [he]
      exact tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot z.im tendsto_id)
  have hg : ∀ z : ℂ, Tendsto (fun y => C.Δ (C.graph y + z)) (endFilter s) (𝓝 (g 0)) :=
    fun z => hlim.comp (tendsto_comap_iff.mpr (ht z))
  have he : ∀ᶠ y in endFilter s, ‖C.Δ (C.graph y + 0)‖ ≤ 2 * C.τ := by
    filter_upwards [(ht 0).eventually_gt_atTop 0] with y hy
    exact hL.2.2 _ (hsub ⟨hy, by simp⟩)
  have : NeBot (endFilter s) := by cases s <;> dsimp [endFilter] <;> infer_instance
  exact ⟨g 0, le_of_tendsto (hg 0).norm he, hg⟩

private theorem compact_ultralimit {X Y : Type*} [TopologicalSpace Y]
    (u : Ultrafilter X) {f : X → Y} {K : Set Y} (hK : IsCompact K)
    (hf : ∀ᶠ x in (u : Filter X), f x ∈ K) :
    ∃ c ∈ K, Tendsto f (u : Filter X) (𝓝 c) :=
  hK.ultrafilter_le_nhds' (u.map f) (by exact hf)

private theorem translated_graph_limit (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (hs : C.heights.infinite s)
    (hLip : LipschitzOnWith (1 / 10 : ℝ≥0) C.x₀ C.heights.withEnds)
    (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ endFilter s) :
    ∃ X : ℝ → ℝ, X 0 = 0 ∧ LipschitzWith (1 / 10 : ℝ≥0) X ∧
      ∀ t, Tendsto (fun y => C.x₀ (y + t) - C.x₀ y) (u : Filter ℝ) (𝓝 (X t)) := by
  have hY : ∀ t, ∀ᶠ y in (u : Filter ℝ), y + t ∈ C.heights.withEnds :=
    fun t => ((eventually_shift_interior C.heights s hg.2.1 hs t).mono
      (fun _ hy => interior_subset_withEnds C.heights hy)).filter_mono hu
  have hY₀ : ∀ᶠ y in (u : Filter ℝ), y ∈ C.heights.withEnds := by simpa using hY 0
  have hex : ∀ t : ℝ, ∃ c : ℝ, Tendsto (fun y => C.x₀ (y + t) - C.x₀ y) (u : Filter ℝ) (𝓝 c) := by
    intro t
    have h : ∀ᶠ y in (u : Filter ℝ), C.x₀ (y + t) - C.x₀ y ∈ closedBall 0 (|t| / 10) := by
      filter_upwards [hY t, hY₀] with y hy hy₀
      have hh := hLip.dist_le_mul _ hy _ hy₀
      simpa [dist_eq_norm, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hh
    obtain ⟨c, _, hc⟩ := compact_ultralimit u (isCompact_closedBall _ _) h
    exact ⟨c, hc⟩
  choose X hX using hex
  refine ⟨X, tendsto_nhds_unique (hX 0) (by simp), ?_, hX⟩
  apply LipschitzWith.of_dist_le_mul
  intro t v
  have h := (hX t).dist (hX v)
  apply le_of_tendsto h
  filter_upwards [hY t, hY v] with y ht hv
  simpa [dist_eq_norm] using hLip.dist_le_mul _ ht _ hv


private theorem locally_uniform_of_local_lipschitz {ι : Type*} {l : Filter ι} [NeBot l]
    {U : Set ℂ} {F : ι → ℂ → ℂ} {V : ℂ → ℂ}
    (hV : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (V z)))
    (hF : ∀ z ∈ U, ∃ R > 0, ∃ B : ℝ≥0, ∀ᶠ i in l, LipschitzOnWith B (F i) (ball z R)) :
    TendstoLocallyUniformlyOn F V l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨R, hR, B, hB⟩ := hF z hz
  let δ := min R (ε / (3 * ((B : ℝ) + 1)))
  have hδ : 0 < δ := lt_min hR (by positivity)
  refine ⟨ball z δ ∩ U, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds z hδ)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hB, (Metric.tendsto_nhds.mp (hV z hz)) (ε / 3) (by positivity)] with i hi hzi w hw
  have hwR : w ∈ ball z R := ball_subset_ball (min_le_left _ _) hw.1
  have hzR : z ∈ ball z R := mem_ball_self hR
  have hWV : dist (V w) (V z) ≤ (B : ℝ) * dist w z := by
    apply le_of_tendsto ((hV w hw.2).dist (hV z hz))
    filter_upwards [hB] with j hj using hj.dist_le_mul _ hwR _ hzR
  have hsmall : (B : ℝ) * dist w z < ε / 3 := by
    have hh := (mem_ball.mp hw.1).trans_le (min_le_right R _)
    have hh' := (lt_div_iff₀ (show 0 < 3 * ((B : ℝ) + 1) by positivity)).mp hh
    nlinarith [dist_nonneg (x := w) (y := z)]
  have h1 := (hi.dist_le_mul _ hwR _ hzR).trans_lt hsmall
  have h2 := hWV.trans_lt hsmall
  calc
    dist (V w) (F i w) ≤ dist (V w) (V z) + (dist (F i z) (V z) + dist (F i w) (F i z)) := by
      rw [dist_comm (F i z) (V z), dist_comm (F i w) (F i z)]
      exact (dist_triangle _ (V z) _).trans (add_le_add_right (dist_triangle _ (F i z) _) _)
    _ < ε := by linarith

private theorem tendsto_locally_uniform_eval {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {F : ι → ℂ → ℂ} {V : ℂ → ℂ} (hV : TendstoLocallyUniformlyOn F V l U)
    (hC : ContinuousOn V U) {v : ι → ℂ} {z : ℂ} (hz : z ∈ U)
    (ht : Tendsto v l (𝓝[U] z)) : Tendsto (fun i => F i (v i)) l (𝓝 (V z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS, he⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hV) (ε / 2)
    (by positivity) z hz
  filter_upwards [ht.eventually hS, he, (Metric.tendsto_nhds.mp ((hC z hz).tendsto.comp ht))
    (ε / 2) (by positivity)] with i hi hs hc
  change dist (V (v i)) (V z) < ε / 2 at hc
  have hh := hs (v i) hi
  have := dist_triangle (F i (v i)) (V (v i)) (V z)
  rw [dist_comm (V (v i)) (F i (v i))] at hh
  linarith

private theorem translated_graph_distance (C : CylinderData) (y : ℝ) (z : ℂ) :
    dist (C.graph y + z) (C.graph (y + z.im)) =
      |z.re - (C.x₀ (y + z.im) - C.x₀ y)| := by
  have he : C.graph y + z - C.graph (y + z.im) =
      ((z.re - (C.x₀ (y + z.im) - C.x₀ y) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [RtCylDataSpec.CylinderData.graph]
      ring
    · simp [RtCylDataSpec.CylinderData.graph]
  rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]

private theorem shifted_strip_point {X : ℝ → ℝ} (hX : LipschitzWith (1 / 10 : ℝ≥0) X)
    {z : ℂ} (hz : z ∈ graphStrip X (3 / 2)) {A : ℂ} (hA : ‖A‖ < 1 / 50) :
    z + 1 ∈ graphStrip X 3 ∧ z + A ∈ graphStrip X 3 := by
  change |z.re - X z.im| < _ at hz
  constructor
  · change |(z + 1).re - X (z + 1).im| < _
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    rw [show z.re + 1 - X z.im = (z.re - X z.im) + 1 by ring]
    linarith [abs_add_le (z.re - X z.im) 1, abs_one (α := ℝ)]
  · change |(z + A).re - X (z + A).im| < _
    simp only [Complex.add_re, Complex.add_im]
    have hh := hX.dist_le_mul (z.im + A.im) z.im
    simp only [Real.dist_eq, add_sub_cancel_left] at hh
    have hre := Complex.abs_re_le_norm A
    have him := Complex.abs_im_le_norm A
    rw [show z.re + A.re - X (z.im + A.im) =
      (z.re - X z.im) + A.re - (X (z.im + A.im) - X z.im) by ring]
    have h1 := abs_add_le (z.re - X z.im) A.re
    have h2 := abs_sub ((z.re - X z.im) + A.re) (X (z.im + A.im) - X z.im)
    norm_num at hh
    linarith


/-- Restrict the holomorphic-limit argument to balls that eventually lie in a single window. -/
private theorem translated_windows_limit (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (h0 : 0 ∈ C.heights.interior) (hs : C.heights.infinite s)
    (hstop : windowClosureStopBounds r C)
    (hw : CylinderWindowsOn C 8)
    (hval : CylinderWindowValueBound r C 8 (1 / 2))
    (hder : CylinderWindowDerivativeBound r C 8 (1 / 2))
    (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ endFilter s)
    (X : ℝ → ℝ) (hX : LipschitzWith (1 / 10 : ℝ≥0) X)
    (hconv : ∀ t, Tendsto (fun y => C.x₀ (y + t) - C.x₀ y) (u : Filter ℝ) (𝓝 (X t))) :
    ∃ V : ℂ → ℂ, HolomorphicOn (graphStrip X 3) V ∧ MapsTo V (graphStrip X 3) (windowClosure C) ∧
      TendstoLocallyUniformlyOn (fun y z => C.W (C.graph y + z)) V (u : Filter ℝ) (graphStrip X 3) ∧
      ∀ R : ℝ, ∀ z ∈ graphStrip X R, ∀ᶠ y in (u : Filter ℝ),
        y + z.im ∈ C.heights.withEnds ∧ C.graph y + z ∈ ball (C.graph (y + z.im)) R := by
  obtain ⟨hK, _, _⟩ := cylinderWindowClosure r C hstop hval
  let U := graphStrip X 3
  have hU : IsOpen U := isOpen_lt ((Complex.continuous_re.sub
    (hX.continuous.comp Complex.continuous_im)).abs) continuous_const
  let F := fun y z => C.W (C.graph y + z)
  have hlocal : ∀ R : ℝ, ∀ z ∈ graphStrip X R, ∀ᶠ y in (u : Filter ℝ),
      y + z.im ∈ C.heights.withEnds ∧ C.graph y + z ∈ ball (C.graph (y + z.im)) R := by
    intro R z hz
    have ht : Tendsto (fun y => |z.re - (C.x₀ (y + z.im) - C.x₀ y)|) (u : Filter ℝ)
        (𝓝 |z.re - X z.im|) := (tendsto_const_nhds.sub (hconv z.im)).abs
    filter_upwards [((eventually_shift_interior C.heights s h0 hs z.im).filter_mono hu),
      ht.eventually (gt_mem_nhds hz)] with y hy hdist
    exact ⟨interior_subset_withEnds C.heights hy, mem_ball.mpr (by rwa [translated_graph_distance])⟩
  have hex : ∀ z : ℂ, ∃ v : ℂ, z ∈ U →
      v ∈ windowClosure C ∧ Tendsto (fun y => F y z) (u : Filter ℝ) (𝓝 v) := by
    intro z
    by_cases hz : z ∈ U
    · have hmem : ∀ᶠ y in (u : Filter ℝ), F y z ∈ windowClosure C := by
        filter_upwards [hlocal 3 z hz] with y hy
        exact window_maps_to_closure C hy.1 (ball_subset_closedBall (ball_subset_ball (by norm_num) hy.2))
      obtain ⟨v, hv, hl⟩ := compact_ultralimit u hK hmem
      exact ⟨v, fun _ => ⟨hv, hl⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose V hV using hex
  have hd' : ∀ z ∈ U, ∀ᶠ y in (u : Filter ℝ),
      DifferentiableOn ℂ (F y) (ball z 1) := by
    intro z hz
    filter_upwards [hlocal 3 z hz] with y hy
    intro v hv
    have hv' : C.graph y + v ∈ closedBall (C.graph (y + z.im)) 8 := by
      apply mem_closedBall.mpr
      have ht := dist_triangle (C.graph y + v) (C.graph y + z) (C.graph (y + z.im))
      rw [dist_add_left] at ht
      have h₁ := mem_ball.mp hv
      have h₂ := mem_ball.mp hy.2
      linarith
    exact ((hw.1.2 _ ((hw.2 _ hy.1).1 hv')).comp v
      (((hasDerivAt_id v).const_add (C.graph y)).differentiableAt)).differentiableWithinAt
  obtain ⟨M, hM, hcenters⟩ := bounded_centers r C hstop
  obtain ⟨c, hc⟩ := exists_finite_critical r.affineMap.map r.affineMap.degree_ge_two
  have hstep : ∀ y ∈ C.heights.withEnds, ‖C.step r y‖ ≤ M + ‖c‖ := by
    obtain ⟨_, _, α, hα, hα', hstop'⟩ := hstop
    intro y hy
    have h := iterateUnivalenceRadius_le_dist_critical r.affineMap.map r.h
          r.affineMap.degree_ge_two r.affineMap.infinity_critical
          (lt_trans r.times.1 r.times.2) (C.center y) c hc
    calc
      ‖C.step r y‖ ≤ α * r.radius (C.center y) := (hstop' y hy).2.1
      _ ≤ α * dist (C.center y) c := mul_le_mul_of_nonneg_left h hα.le
      _ ≤ dist (C.center y) c := mul_le_of_le_one_left dist_nonneg hα'
      _ ≤ ‖C.center y‖ + ‖c‖ := dist_le_norm_add_norm _ _
      _ ≤ M + ‖c‖ := add_le_add_left (hcenters y hy) _
  let B : ℝ≥0 := ⟨2 * (M + ‖c‖), by positivity⟩
  have hlip : ∀ z ∈ U, ∀ᶠ y in (u : Filter ℝ), LipschitzOnWith B (F y) (ball z 1) := by
    intro z hz
    filter_upwards [hlocal 3 z hz, hd' z hz] with y hy hdy
    refine (convex_ball z 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun v hv => hdy.differentiableAt (isOpen_ball.mem_nhds hv)) (fun v hv => ?_)
    let p := C.graph y + v
    let t := y + z.im
    let a := p - C.graph t
    have hadd : C.graph t + a = p := by dsimp [a]; abel
    have ha : a ∈ closedBall (0 : ℂ) 8 := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      have ht := dist_triangle p (C.graph y + z) (C.graph t)
      rw [dist_add_left] at ht
      linarith [mem_ball.mp hv, mem_ball.mp hy.2]
    have hdiff := hw.1.2 p ((hw.2 t hy.1).1 (by simpa [a, dist_eq_norm] using ha))
    have hchain : deriv (F y) v = deriv C.W p := by
      simpa [F, p, Function.comp_def] using (hdiff.hasDerivAt.comp v
        ((hasDerivAt_id v).const_add (C.graph y))).deriv
    have hb := hder t hy.1 a ha
    rw [hadd] at hb
    have hrat : ‖deriv C.W p / C.step r t‖ ≤ 2 := by
      linarith [norm_le_insert' (deriv C.W p / C.step r t) 1, norm_one (α := ℂ)]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr ((hstop.2.2.choose_spec.2.2 t hy.1).1))] at hrat
    change ‖deriv (F y) v‖ ≤ 2 * (M + ‖c‖)
    rw [hchain]
    exact hrat.trans (mul_le_mul_of_nonneg_left (hstep t hy.1) (by norm_num))
  have hlu := locally_uniform_of_local_lipschitz (fun z hz => (hV z hz).2)
    (fun z hz => ⟨1, one_pos, B, hlip z hz⟩)
  have hhol : HolomorphicOn U V := by
    refine ⟨hU, fun z hz => ?_⟩
    let N := U ∩ ball z 1
    have hN : IsOpen N := hU.inter isOpen_ball
    have hzN : z ∈ N := ⟨hz, mem_ball_self one_pos⟩
    have h := (hlu.mono (inter_subset_left : N ⊆ U)).differentiableOn
      ((hd' z hz).mono (fun _ hy => hy.mono inter_subset_right)) hN
    exact h.differentiableAt (hN.mem_nhds hzN)
  exact ⟨V, hhol, fun z hz => (hV z hz).1, hlu, hlocal⟩


private theorem cylinder_step_tendsto_zero (r : CylinderReturn) (C : CylinderData)
    (hstop : windowClosureStopBounds r C)
    (hg : CylinderGraph r C)
    (hw : CylinderWindowsOn C 8)
    (hval : CylinderWindowValueBound r C 8 (1 / 2))
    (hder : CylinderWindowDerivativeBound r C 8 (1 / 2))
    (hLip : LipschitzOnWith (1 / 10 : ℝ≥0) C.x₀ C.heights.withEnds)
    (hL : CylinderLiftOnStrip C) (heq : CylinderLiftEquations r C)
    (s : CylinderEnd) (hs : C.heights.infinite s) :
    Tendsto (C.step r) (endFilter s) (𝓝 0) := by
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε, hε, hf⟩ := hn
  have hfreq : ∃ᶠ y in endFilter s, y ∈ {y | ε ≤ ‖C.step r y‖} := by
    simpa [dist_zero_right] using hf
  have := frequently_mem_iff_neBot.mp hfreq
  obtain ⟨u, hu⟩ := (endFilter s ⊓ 𝓟 {y | ε ≤ ‖C.step r y‖}).exists_ultrafilter_le
  have hu' : (u : Filter ℝ) ≤ endFilter s := hu.trans inf_le_left
  have hεu : ∀ᶠ y in (u : Filter ℝ), ε ≤ ‖C.step r y‖ :=
    le_principal_iff.mp (hu.trans inf_le_right)
  obtain ⟨X, hX₀, hX, hXconv⟩ := translated_graph_limit r C s hg hs hLip u hu'
  obtain ⟨V, hV, hm, ht, hlocal⟩ :=
    translated_windows_limit r C s hg.2.1 hs hstop hw hval hder u hu' X hX hXconv
  obtain ⟨A, hA, hAconv⟩ := displacement_end_limit C s hg.2.1 hs hL
  obtain ⟨hK, _, hprefix⟩ := cylinderWindowClosure r C hstop hval
  have hprefix' : ∀ a < r.h, ∃ U g, windowClosure C ⊆ U ∧ HolomorphicOn U g ∧
      ∀ z ∈ U, (r.affineMap.map.val^[a]) (sphereFinite z) = sphereFinite (g z) := by
    intro a ha
    obtain ⟨U, hU, hh, hre⟩ := hprefix a ha
    exact ⟨U, r.finiteIterate a, hU, hh, hre⟩
  obtain ⟨b, hb⟩ := constantDisplacementReturn r.affineMap r.h r.k r.times
    (windowClosure C) hK hprefix' X hX A C.τ hA hstop.2.1 V hV hm (by
      intro z hz
      have hz' : z ∈ graphStrip X 3 :=
        (show |z.re - X z.im| < 3 / 2 from hz).trans (by norm_num)
      obtain ⟨h1, h2⟩ := shifted_strip_point hX hz (hA.trans_lt hstop.2.1)
      have hsource : ∀ a : ℕ, Tendsto
          (fun y => r.iterate a (C.W (C.graph y + z))) (u : Filter ℝ)
          (𝓝 ((r.affineMap.map.val^[a]) (sphereFinite (V z)))) := fun a =>
        ((return_continuous r a).continuousAt.tendsto.comp
          (OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto).comp (ht.tendsto_at hz')
      have hl := hlocal (3 / 2) z hz
      constructor
      · apply tendsto_nhds_unique_of_eventuallyEq (hsource r.k)
          ((OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto.comp (ht.tendsto_at h1))
        filter_upwards [hl] with y hy
        have h := (heq.1 _ hy.1 _ (ball_subset_ball (by norm_num) hy.2)).2.2
        change r.iterate r.k (C.W (C.graph y + z)) = sphereFinite (C.W (C.graph y + (z + 1)))
        simpa only [add_assoc] using h
      · let v := fun y => z + C.Δ (C.graph y + z)
        have hvt : Tendsto v (u : Filter ℝ) (𝓝[graphStrip X 3] (z + A)) := by
          have hv : Tendsto v (u : Filter ℝ) (𝓝 (z + A)) :=
            tendsto_const_nhds.add ((hAconv z).mono_left hu')
          exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv
            (hv.eventually (hV.1.mem_nhds h2))
        have hv := tendsto_locally_uniform_eval ht
          (fun w hw' => (hV.2 w hw').continuousAt.continuousWithinAt) h2 hvt
        apply tendsto_nhds_unique_of_eventuallyEq (hsource r.h)
          ((OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto.comp hv)
        filter_upwards [hl] with y hy
        have h := (heq.2 _ hy.1 _ (ball_subset_ball (by norm_num) hy.2)).2.2.2.1
        change r.iterate r.h (C.W (C.graph y + z)) = sphereFinite (C.W (C.graph y + v y))
        simpa only [v, RtCylDataSpec.CylinderData.lift, add_assoc] using h)
  have hz : (0 : ℂ) ∈ graphStrip X 3 := by change |(0 : ℂ).re - X (0 : ℂ).im| < _; simp [hX₀]
  have h2 : (2 : ℂ) ∈ graphStrip X 3 := by change |(2 : ℂ).re - X (2 : ℂ).im| < _; norm_num [hX₀]
  have hdist := (ht.tendsto_at h2).dist (ht.tendsto_at hz)
  have hcent := ((eventually_shift_interior C.heights s hg.2.1 hs 0).filter_mono hu')
  have hb' : ε ≤ dist (V 2) (V 0) := by
    apply ge_of_tendsto hdist
    filter_upwards [hcent, hεu] with y hy hεy
    have hy' := interior_subset_withEnds C.heights (by simpa using hy : y ∈ C.heights.interior)
    have h := hval y hy' 2 (by norm_num [mem_closedBall])
    have hne := (hstop.2.2.choose_spec.2.2 y hy').1
    change ‖(C.W (C.graph y + 2) - C.W (C.graph y)) / C.step r y - 2‖ ≤ 1 / 2 at h
    have hh := norm_le_insert ( (C.W (C.graph y + 2) - C.W (C.graph y)) / C.step r y) (2 : ℂ)
    rw [norm_div, Complex.norm_ofNat] at hh
    have hbound : 1 ≤ ‖C.W (C.graph y + 2) - C.W (C.graph y)‖ / ‖C.step r y‖ := by linarith
    rw [le_div_iff₀ (norm_pos_iff.mpr hne), one_mul] at hbound
    simpa [dist_eq_norm] using hεy.trans hbound
  rw [hb h2, hb hz, dist_self] at hb'
  exact hε.not_ge hb'


open private rat_identity from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps

private theorem finite_long_return_fixed (r : CylinderReturn) :
    {z : ℂ | r.iterate r.h z = sphereFinite z}.Finite := by
  obtain ⟨g, hg⟩ := rat_iterate r.affineMap.map r.h
  obtain ⟨e, he⟩ := rat_identity
  have hne : g.val ≠ id := by
    intro h
    have hdeg := rat_degree_unique g e (h.trans he.symm)
    have hb := one_lt_pow₀ (show 1 < r.affineMap.degree from r.affineMap.degree_ge_two)
      (Nat.ne_of_gt (lt_trans r.times.1 r.times.2))
    exact hb.ne' hdeg
  have hs : {z : ℂ | r.iterate r.h z = sphereFinite z} = sphereFinite ⁻¹' {p | g.val p = p} := by
    ext z
    change r.iterate r.h z = sphereFinite z ↔ g.val (sphereFinite z) = sphereFinite z
    rw [hg]
    rfl
  rw [hs]
  exact (rat_fixedPoints_finite g hne).preimage OnePoint.coe_injective.injOn

private def endTail (s : CylinderEnd) (a : ℝ) : Set ℝ :=
  match s with
  | .lower => Iic a
  | .upper => Ici a

private theorem endTail_basis (s : CylinderEnd) :
    (endFilter s).HasBasis (fun _ : ℝ => True) (endTail s) := by
  cases s
  · exact atBot_basis
  · exact atTop_basis

private theorem endTail_convex (s : CylinderEnd) (a : ℝ) : Convex ℝ (endTail s a) := by
  cases s
  · exact convex_Iic _
  · exact convex_Ici _

private theorem tendsto_of_finite_end_cluster_set {w : ℝ → ℂ} {K P : Set ℂ} {J : Set ℝ}
    (s : CylinderEnd) (hK : IsCompact K) (hP : P.Finite)
    (hcont : ContinuousOn w J) (hJmem : J ∈ endFilter s)
    (hmem : ∀ᶠ y in endFilter s, w y ∈ K)
    (hcl : ∀ p ∈ K, MapClusterPt p (endFilter s) w → p ∈ P) :
    ∃ p ∈ P, Tendsto w (endFilter s) (𝓝 p) := by
  have : NeBot (endFilter s) := by cases s <;> dsimp [endFilter] <;> infer_instance
  obtain ⟨u, hu⟩ := (endFilter s).exists_ultrafilter_le
  obtain ⟨p, hpK, hp⟩ := compact_ultralimit u hK (hmem.filter_mono hu)
  have hpcl := mapClusterPt_iff_ultrafilter.mpr ⟨u, hu, hp⟩
  refine ⟨p, hcl p hpK hpcl, hK.tendsto_nhds_of_unique_mapClusterPt hmem (fun q hqK hqcl => ?_)⟩
  by_contra hne
  have hd : 0 < dist q p := dist_pos.mpr hne
  -- A sphere avoiding the finite cluster set separates two hypothetical limits.
  let distances := (fun v : ℂ => dist v p) '' P
  have hfin : distances.Finite := hP.image _
  have hsub : ¬ Ioo 0 (dist q p) ⊆ distances := fun hh => (Ioo_infinite hd) (hfin.subset hh)
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hsub
  let U : Set ℂ := (fun v : ℂ => dist v p) ⁻¹' ({b}ᶜ : Set ℝ)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage (continuous_id.dist continuous_const)
  have hPU : P ⊆ U := fun v hv he => hb' ⟨v, hv, he⟩
  have hx : ∀ᶠ y in endFilter s, w y ∈ U :=
    (hK.tendsto_nhdsSet_of_mapClusterPt hmem hcl).eventually (hU.mem_nhdsSet.mpr hPU)
  obtain ⟨a, _, ha⟩ := (endTail_basis s).eventually_iff.mp (hx.and hJmem)
  let T := endTail s a
  have hT : T ∈ endFilter s := (endTail_basis s).mem_iff.mpr ⟨a, trivial, Subset.rfl⟩
  have hTJ : T ⊆ J := fun _ hz => (ha hz).2
  obtain ⟨v, hv, hvlt⟩ := ((mapClusterPt_iff_frequently.mp hpcl _
      (ball_mem_nhds p hb.1)).and_eventually hT).exists
  have hqU : {z : ℂ | b < dist z p} ∈ 𝓝 q :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hb.2
  obtain ⟨z, hz, hzt⟩ := ((mapClusterPt_iff_frequently.mp hqcl _ hqU).and_eventually hT).exists
  have hCD : ContinuousOn (fun y => dist (w y) p) T :=
    fun y hy => ((hcont y (hTJ hy)).mono hTJ).dist continuousWithinAt_const
  obtain ⟨y, hy, he⟩ := (endTail_convex s a).isPreconnected.intermediate_value₂ hvlt hzt
    hCD (g := fun _ => b) continuousOn_const (mem_ball.mp hv).le (show b < dist (w z) p from hz).le
  exact (ha hy).1 he

private theorem common_fixed_at_cluster (r : CylinderReturn) (C : CylinderData)
    (s : CylinderEnd) (hs : C.heights.infinite s) (h0 : 0 ∈ C.heights.interior)
    (hstop : windowClosureStopBounds r C)
    (hd : Tendsto (C.step r) (endFilter s) (𝓝 0))
    {p : ℂ} (hp : MapClusterPt p (endFilter s) C.center) :
    r.iterate r.h p = sphereFinite p ∧ r.iterate r.k p = sphereFinite p := by
  obtain ⟨u, hu, hpu⟩ := mapClusterPt_iff_ultrafilter.mp hp
  have hy : ∀ᶠ y in (u : Filter ℝ), y ∈ C.heights.withEnds := by
    simpa using ((eventually_shift_interior C.heights s h0 hs 0).mono
      (fun _ hy => interior_subset_withEnds C.heights hy)).filter_mono hu
  obtain ⟨hτ, ht, α, hα, hα', hstop'⟩ := hstop
  have hf : ∀ᶠ y in (u : Filter ℝ), r.iterate r.h (C.center y) ∈ finiteChart.source ∧
      ‖r.finiteIterate r.h (C.center y) - C.center y‖ ≤ C.τ * ‖C.step r y‖ := by
    filter_upwards [hy] with y hy'
    simpa [RtCylDataSpec.CylinderData.step] using (hstop' y hy').2.2 0 (by simp)
  have hFzero : Tendsto (fun y => r.finiteIterate r.h (C.center y) - C.center y)
      (u : Filter ℝ) (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [hf] with y hy' using hy'.2
    · simpa using tendsto_const_nhds.mul ((hd.mono_left hu).norm)
  have hF : Tendsto (fun y => r.finiteIterate r.h (C.center y)) (u : Filter ℝ) (𝓝 p) := by
    simpa only [sub_add_cancel, zero_add] using hFzero.add hpu
  have hG : Tendsto (fun y => r.finiteIterate r.k (C.center y)) (u : Filter ℝ) (𝓝 p) := by
    have hh := (hd.mono_left hu).add hpu
    change Tendsto (fun y => r.finiteIterate r.k (C.center y) - C.center y + C.center y) _ _ at hh
    simpa only [sub_add_cancel, zero_add] using hh
  constructor
  · apply tendsto_nhds_unique_of_eventuallyEq
      (((return_continuous r r.h).comp (OnePoint.continuous_coe (X := ℂ))).continuousAt.tendsto.comp hpu)
      ((OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto.comp hF)
    filter_upwards [hf] with y hy' using (finite_iterate_repr r r.h hy'.1).symm
  · apply tendsto_nhds_unique_of_eventuallyEq
      (((return_continuous r r.k).comp (OnePoint.continuous_coe (X := ℂ))).continuousAt.tendsto.comp hpu)
      ((OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto.comp hG)
    filter_upwards [hy] with y hy'
    exact (finite_iterate_repr r r.k (by
      have hρ : 0 < r.radius (C.center y) := by
        have hh := (hstop' y hy').2.1
        exact pos_of_mul_pos_right ((norm_pos_iff.mpr (hstop' y hy').1).trans_le hh) hα.le
      exact (iterateUnivalenceRadius_prefix_univalent r.affineMap.map r.h r.affineMap.degree_ge_two
        r.affineMap.infinity_critical (lt_trans r.times.1 r.times.2) (C.center y) hρ r.k
        r.times.2.le).1 (Metric.mem_ball_self hρ))).symm

theorem cylinderInfiniteEndLimits : cylinderInfiniteEndLimits_type := by
  intro r C hs hg hw hv hd hx hL heq
  have hLip := cylinder_graph_lipschitz r C hg hx
  refine ⟨?_, fun s hsi => ?_⟩
  · have hn := cylinder_two_infinite_ends_impossible r C hs hg hw hv hx hL heq
    have h0 := hg.2.1
    rcases EReal.rec (motive := fun x => x = ⊥ ∨ x = ⊤ ∨ ∃ y : ℝ, x = (y : EReal))
      (.inl rfl) (fun y => .inr (.inr ⟨y, rfl⟩)) (.inr (.inl rfl)) C.heights.lower with hl | hl | ⟨y, hy⟩
    · rcases EReal.rec (motive := fun x => x = ⊥ ∨ x = ⊤ ∨ ∃ y : ℝ, x = (y : EReal))
        (.inl rfl) (fun y => .inr (.inr ⟨y, rfl⟩)) (.inr (.inl rfl)) C.heights.upper with hu | hu | ⟨y, hy⟩
      · exact (not_lt_of_ge bot_le (hu ▸ h0.2)).elim
      · exact (hn hl hu).elim
      · exact ⟨.upper, y, hy⟩
    · exact (not_lt_of_ge le_top (hl ▸ h0.1)).elim
    · exact ⟨.lower, y, hy⟩
  · rw [atInfiniteEnd_eq C.heights s hg.2.1 hsi]
    have hd' := cylinder_step_tendsto_zero r C hs hg hw hv hd hLip hL heq s hsi
    refine ⟨hd', ?_⟩
    obtain ⟨hK, _, _⟩ := cylinderWindowClosure r C hs hv
    have hJ : C.heights.withEnds ∈ endFilter s := by
      simpa using (eventually_shift_interior C.heights s hg.2.1 hsi 0).mono
        (fun _ hy => interior_subset_withEnds C.heights hy)
    have hmem : ∀ᶠ y in endFilter s, C.center y ∈ windowClosure C :=
      (show ∀ᶠ y in endFilter s, y ∈ C.heights.withEnds from hJ).mono (fun y hy => window_maps_to_closure C hy (mem_closedBall_self (by norm_num)))
    have hcont : ContinuousOn C.center C.heights.withEnds := by
      have hcg : ContinuousOn C.graph C.heights.withEnds :=
        ((Complex.continuous_ofReal.comp_continuousOn hLip.continuousOn).add
          ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const).continuousOn)
      have hcw : ContinuousOn C.W C.windowDomain :=
        fun z hz => (hw.1.2 z hz).continuousAt.continuousWithinAt
      exact hcw.comp hcg (fun y hy => (hw.2 y hy).1 (mem_closedBall_self (by norm_num)))
    have hcl : ∀ p ∈ windowClosure C, MapClusterPt p (endFilter s) C.center →
        p ∈ {z : ℂ | r.iterate r.h z = sphereFinite z ∧ r.iterate r.k z = sphereFinite z} :=
      fun p _ hp => common_fixed_at_cluster r C s hsi hg.2.1 hs hd' hp
    obtain ⟨p, hp, hp'⟩ := tendsto_of_finite_end_cluster_set s hK
      ((finite_long_return_fixed r).subset (fun _ hp => hp.1))
      hcont hJ hmem hcl
    exact ⟨p, hp', hp.1, hp.2⟩

end YeChenII
