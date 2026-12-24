import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Winding
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PlanarRegionComponents
import MathGenome.Internal.ODEDynamics.D13Unified.Ch21.IndexJump
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

open Set Filter unitInterval
open scoped Topology
open P202Specs.PlanarRegionTopology

namespace YeChenII

open RegularJordanSpec (JordanSides)

abbrev jordanComplexCoordinates : RegularJordanSpec.jordanComplexCoordinates_type :=
  RegularJordanSpec.jordanComplexCoordinates

abbrev regularJordanLoop : RegularJordanSpec.regularJordanLoop_type :=
  RegularJordanSpec.regularJordanLoop

private theorem sides_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K A B : Set Y} (h : JordanSides K A B) :
    JordanSides (e ⁻¹' K) (e ⁻¹' A) (e ⁻¹' B) := by
  obtain ⟨hAo, hBo, hAc, hBc, hd, hu, hfA, hfB⟩ := h
  refine ⟨hAo.preimage e.continuous, hBo.preimage e.continuous,
    e.isConnected_preimage.mpr hAc, e.isConnected_preimage.mpr hBc, hd.preimage _, ?_, ?_, ?_⟩
  · rw [← preimage_union, hu, preimage_compl]
  · rw [← e.preimage_frontier, hfA]
  · rw [← e.preimage_frontier, hfB]

private theorem sides_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K A B : Set X} (h : JordanSides K A B) :
    JordanSides (e '' K) (e '' A) (e '' B) := by
  simpa only [e.image_eq_preimage_symm] using sides_preimage e.symm h

theorem regularJordanSeparation : RegularJordanSpec.regularJordanSeparation_type := by
  intro c
  obtain ⟨A, B, hAo, hBo, hAc, hBc, hbA, hbB, hd, hu, hfA, hfB⟩ :=
    P202.PlanarRegionComponents.planarJordanSeparation c
  let e := jordanComplexCoordinates
  refine ⟨e '' A, e '' B, sides_image e.toHomeomorph ⟨hAo, hBo, hAc, hBc, hd, hu, hfA, hfB⟩,
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hbA, ?_⟩
  intro hb
  apply hbB
  have hb' : Bornology.IsBounded (e.symm '' (e '' B)) :=
    e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  have heq : e.symm '' (e '' B) = B := e.toEquiv.symm.image_symm_image B
  exact heq ▸ hb'

open D13Unified.Ch21.IndexProperties (index)
open D13Unified.Ch21.IndexJump (index_constant_on_preconnected local_index_difference_limit
  index_eq_of_scaled_displacement)

private def toIndexLoop (γ : Loop ℂ) : D13Unified.Ch21.IndexProperties.Loop :=
  ⟨γ.val, γ.property.symm⟩

private theorem index_eq_winding (γ : Loop ℂ) (p : ℂ) (hp : WindingSpec.Avoids γ p) :
    index (toIndexLoop γ) p = WindingSpec.windingNumber γ p hp := by
  obtain ⟨L, hL⟩ := D13Unified.Ch21.IndexProperties.log_lift_exists (toIndexLoop γ) p hp
  symm
  apply (D13Unified.Ch21.IndexProperties.index_characterization (toIndexLoop γ) p hp _).mp
  refine ⟨L, hL, ?_⟩
  simpa [D13Unified.Ch21.IndexProperties.period, Specs.D13Unified.Ch21.IndexProperties.period,
    WindingSpec.period] using windingNumber_lift γ p hp L hL

theorem regularJordanLoop_range (c : RegularJordanCurve) :
    range (regularJordanLoop c).val = jordanComplexCoordinates '' c.trace := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨((t : ℝ) : ParameterCircle), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    have h : t ∈ ((↑) : ℝ → ParameterCircle) '' Icc (0 : ℝ) 1 := by
      have hsurj := AddCircle.coe_image_Icc_eq (1 : ℝ) (0 : ℝ)
      rw [zero_add] at hsurj
      rw [hsurj]
      trivial
    obtain ⟨s, hs, rfl⟩ := h
    exact ⟨⟨s, hs⟩, rfl⟩

private theorem jordan_smooth_parameter (c : RegularJordanCurve) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (t : ParameterCircle) ∉ c.joins := by
  by_contra! h
  have hinj : InjOn ((↑) : ℝ → ParameterCircle) (Ioo 0 1) := by
    intro x hx y hy he
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa using Ioo_subset_Ico_self hx) (by simpa using Ioo_subset_Ico_self hy)).mp he
  exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1))
    ((c.joins.finite_toSet.subset (image_subset_iff.mpr h)).of_finite_image hinj)

private theorem coe_eq_interior {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : (x : ParameterCircle) = y) : x = y := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa using (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1, hlt⟩))
      (by simpa using Ioo_subset_Ico_self hy)).mp hxy
  · rw [AddCircle.coe_period, ← AddCircle.coe_zero] at hxy
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simp) (by simpa using Ioo_subset_Ico_self hy)).mp hxy
    exact (hy.1.ne' he.symm).elim

private theorem crossing_of_positive_derivative {f : ℝ → ℝ} {t d : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hf : HasDerivAt f d t) (hd : 0 < d) (hz : f t = 0) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < t ∧ t < r ∧ r ≤ 1 ∧
      f l < 0 ∧ 0 < f r ∧ ∀ s ∈ Icc l r, f s = 0 → s = t := by
  have hpos := hf.tendsto_slope.eventually (Ioi_mem_nhds hd)
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhdsWithin_iff.mp hpos
  let a := min (ε / 2) (min (t / 2) ((1 - t) / 2))
  have ha : 0 < a := lt_min (half_pos hε)
    (lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2)))
  have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hat : a ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ha1 : a ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hslope (s : ℝ) (hs : s ∈ Icc (t - a) (t + a)) (hne : s ≠ t) :
      0 < (f s - f t) / (s - t) := by
    have hb : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [slope_def_field] using (show 0 < slope f t s from hεball ⟨hb, hne⟩)
  refine ⟨t - a, t + a, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h := hslope (t - a) ⟨le_rfl, by linarith⟩ (by linarith)
    rw [hz, sub_zero] at h
    rcases div_pos_iff.mp h with h | h
    · linarith [h.2]
    · exact h.1
  · have h := hslope (t + a) ⟨by linarith, le_rfl⟩ (by linarith)
    rw [hz, sub_zero] at h
    rcases div_pos_iff.mp h with h | h
    · exact h.1
    · linarith [h.2]
  · intro s hs hfzero
    by_contra hne
    simpa [hz, hfzero] using hslope s hs hne

private theorem coordinates_quarterTurn (v : Plane) :
    jordanComplexCoordinates (quarterTurn v) = Complex.I * jordanComplexCoordinates v := by
  apply Complex.ext
  · change -(v 1) = (Complex.I * (Complex.mk (v 0) (v 1))).re
    simp [Complex.mul_re]
  · change v 0 = (Complex.I * (Complex.mk (v 0) (v 1))).im
    simp [Complex.mul_im]

/-- Winding increases by one from the short negative normal ray to the
positive normal ray. The calculation involves only one regular arc. -/
private theorem jordan_normal_index_jump (c : RegularJordanCurve) (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (htj : (t : ParameterCircle) ∉ c.joins)
    (P M : Set ℂ) (hp : IsPreconnected P) (hm : IsPreconnected M)
    (hpK : P ⊆ (range (toIndexLoop (regularJordanLoop c)))ᶜ)
    (hmK : M ⊆ (range (toIndexLoop (regularJordanLoop c)))ᶜ)
    (a b : ℂ) (ha : a ∈ P) (hb : b ∈ M)
    (ε : ℝ) (hε : 0 < ε)
    (hrays : ∀ r : ℝ, 0 < r → r < ε →
      jordanComplexCoordinates (realLift c.parametrization t +
        r • quarterTurn (deriv (realLift c.parametrization) t)) ∈ P ∧
      jordanComplexCoordinates (realLift c.parametrization t +
        (-r) • quarterTurn (deriv (realLift c.parametrization) t)) ∈ M) :
    index (toIndexLoop (regularJordanLoop c)) a -
      index (toIndexLoop (regularJordanLoop c)) b = 1 := by
  let β := toIndexLoop (regularJordanLoop c)
  let e := jordanComplexCoordinates
  let u : ℝ → Plane := realLift c.parametrization
  let d := e (deriv u t)
  let w := e (quarterTurn (deriv u t))
  let center := e (u t)
  let C := d⁻¹
  let g : ℝ → ℂ := fun s => C * (e (u s) - center)
  have hd : d ≠ 0 := fun h => P202.PlanarRegionComponents.SmoothNormal.realLift_deriv_ne_zero
    c t htj (e.injective (h.trans e.map_zero.symm))
  have hC : C ≠ 0 := inv_ne_zero hd
  have hCd : C * d = 1 := inv_mul_cancel₀ hd
  have hCw : C * w = Complex.I := by
    change C * e (quarterTurn (deriv u t)) = Complex.I
    rw [coordinates_quarterTurn]
    change C * (Complex.I * d) = Complex.I
    rw [mul_left_comm, hCd, mul_one]
  have hdu : HasDerivAt u (deriv u t) t :=
    ((c.smooth_off_joins t htj).differentiableAt (by simp)).hasDerivAt
  have heg : HasDerivAt (fun s => e (u s)) d t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdu
  have hg : HasDerivAt g 1 t := by
    simpa only [hCd] using (heg.sub_const center).const_mul C
  have hgf : HasDerivAt (fun s => (g s).re) 1 t := by
    change HasDerivAt (Complex.reCLM ∘ g) (Complex.reCLM 1) t
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hgt : g t = 0 := by simp [g, center]
  obtain ⟨l, r, hl0, hlt, htr, hr1, hl, hr, haxis⟩ :=
    crossing_of_positive_derivative ht hgf zero_lt_one (by simp [hgt])
  let lI : I := ⟨l, hl0, by linarith [ht.2]⟩
  let tI : I := ⟨t, ht.1.le, ht.2.le⟩
  let rI : I := ⟨r, by linarith [ht.1], hr1⟩
  let α : D13Unified.Ch21.IndexProperties.Loop :=
    ⟨⟨fun s => C * (β s - center), continuous_const.mul (β.map.continuous.sub continuous_const)⟩,
      by change C * (β 0 - center) = C * (β 1 - center)
         rw [β.closed]⟩
  have hα (s : I) : α s = g s := rfl
  have hunique (s : I) (hs : α s = 0) : s = tI := by
    have hes := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hC)
    have hquot := c.injective (e.injective hes)
    exact Subtype.ext (coe_eq_interior s.property ht hquot)
  have hjump := local_index_difference_limit α lI tI rI
    (show lI < tI from hlt) (show tI < rI from htr) (hα tI |>.trans hgt) hunique
    (fun s hs hz => Subtype.ext (haxis s ⟨hs.1, hs.2⟩ hz)) hl hr
  let period := D13Unified.Ch21.IndexProperties.period
  let k := index β a - index β b
  have hevent :
      (fun r : ℝ => ((index α ((r : ℂ) * Complex.I) -
        index α (-((r : ℂ) * Complex.I)) : ℤ) : ℂ) * period) =ᶠ[𝓝[>] 0]
      (fun _ => (k : ℂ) * period) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (show ∀ᶠ r : ℝ in 𝓝 0, r < ε from Iio_mem_nhds hε).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with r hpos hsmall
    change 0 < r at hpos
    change r < ε at hsmall
    obtain ⟨hp', hm'⟩ := hrays r hpos hsmall
    let x := center + r • w
    let y := center + (-r) • w
    have hx : x ∈ P := by simpa only [map_add, map_smul, x, center, w] using hp'
    have hy : y ∈ M := by simpa only [map_add, map_smul, y, center, w] using hm'
    have hxp : D13Unified.Ch21.IndexProperties.Avoids β x :=
      fun s hs => hpK hx ⟨s, hs⟩
    have hyp : D13Unified.Ch21.IndexProperties.Avoids β y :=
      fun s hs => hmK hy ⟨s, hs⟩
    have hplus : index α ((r : ℂ) * Complex.I) = index β x := by
      apply index_eq_of_scaled_displacement α β _ _ C hC hxp
      intro s
      change C * (β s - center) - (r : ℂ) * Complex.I =
        C * (β s - (center + r • w))
      rw [Complex.real_smul, ← hCw]
      ring
    have hminus : index α (-((r : ℂ) * Complex.I)) = index β y := by
      apply index_eq_of_scaled_displacement α β _ _ C hC hyp
      intro s
      change C * (β s - center) - -((r : ℂ) * Complex.I) =
        C * (β s - (center + (-r) • w))
      rw [Complex.real_smul, Complex.ofReal_neg, ← hCw]
      ring
    rw [hplus, hminus, index_constant_on_preconnected β P hp hpK x hx a ha,
      index_constant_on_preconnected β M hm hmK y hy b hb]
  have hlim : Tendsto (fun _ : ℝ => (k : ℂ) * period) (𝓝[>] 0) (𝓝 period) :=
    hjump.congr' hevent
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  have hk : (k : ℂ) = 1 := mul_right_cancel₀
    D13Unified.Ch21.IndexProperties.period_ne_zero (by simpa using heq)
  exact_mod_cast hk

theorem regularJordanWinding : RegularJordanSpec.regularJordanWinding_type := by
  intro c A B h _hAb hBb
  let β := toIndexLoop (regularJordanLoop c)
  let e := jordanComplexCoordinates
  obtain ⟨hAo, hBo, hAc, hBc, hd, hu, hfA, hfB⟩ := h
  have hAK : A ⊆ (range β)ᶜ := by rw [show range β = _ from regularJordanLoop_range c, ← hu]; exact subset_union_left
  have hBK : B ⊆ (range β)ᶜ := by rw [show range β = _ from regularJordanLoop_range c, ← hu]; exact subset_union_right
  obtain ⟨R, hR, hfar⟩ := D13Unified.Ch21.IndexProperties.index_zero_outside_ball β
  obtain ⟨b, hb, hbR⟩ : ∃ b ∈ B, R < ‖b‖ := by
    by_contra! hh
    apply hBb
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hh x hx)
  have hb0 := (hfar b hbR).2
  obtain ⟨a, ha⟩ := hAc.nonempty
  have hpre := sides_preimage e.toHomeomorph
    (show JordanSides (e '' c.trace) A B from ⟨hAo, hBo, hAc, hBc, hd, hu, hfA, hfB⟩)
  change JordanSides (e ⁻¹' (e '' c.trace)) (e ⁻¹' A) (e ⁻¹' B) at hpre
  rw [preimage_image_eq _ e.injective] at hpre
  obtain ⟨hA'o, hB'o, _, _, hd', hu', hfA', hfB'⟩ := hpre
  obtain ⟨t, ht, htj⟩ := jordan_smooth_parameter c
  obtain ⟨ε, hε, hrays⟩ := P202.PlanarRegionComponents.SmoothNormal.normalRayDichotomy c
    (e ⁻¹' A) (e ⁻¹' B) hA'o hB'o hd' hu' hfA' hfB' t htj
  refine ⟨index β a, ?_, ?_, ?_⟩
  · rcases hrays with hrays | hrays
    · have hj := jordan_normal_index_jump c t ht htj A B hAc.isPreconnected
        hBc.isPreconnected hAK hBK a b ha hb ε hε hrays
      change index β a - index β b = 1 at hj
      exact Or.inl (by omega)
    · have hj := jordan_normal_index_jump c t ht htj B A hBc.isPreconnected
        hAc.isPreconnected hBK hAK b a hb ha ε hε hrays
      change index β b - index β a = 1 at hj
      exact Or.inr (by omega)
  · intro x hx hx'
    rw [← index_eq_winding _ _ hx']
    exact index_constant_on_preconnected β A hAc.isPreconnected hAK x hx a ha
  · intro x hx hx'
    rw [← index_eq_winding _ _ hx']
    exact (index_constant_on_preconnected β B hBc.isPreconnected hBK x hx b hb).trans hb0

/-- Every choice of projection point admits a Möbius inverse chart that
sends infinity to that point. -/
theorem jordanProjectionChart (p : DiskSpec.S) :
    ∃ (e : DiskSpec.S ≃ₜ DiskSpec.S) (M : D12Complex.Mobius.Coefficients),
      D12Complex.Mobius.Regular M ∧
        (e : DiskSpec.S → DiskSpec.S) = D12Complex.Mobius.mobiusMap M ∧
        e DiskSpec.sphereInfty = p := by
  open D12Complex.Mobius in
  have hM : ∃ M : Coefficients, Regular M ∧ mobiusMap M DiskSpec.sphereInfty = p := by
    rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨a, rfl⟩
    · exact ⟨1, by simp [Regular], congrFun mobiusMap_one _⟩
    · let M : Coefficients := !![a, 1; 1, 0]
      refine ⟨M, by simp [Regular, M, Matrix.det_fin_two], ?_⟩
      simpa [M] using (mobiusMap_infty M).1 (by simp [M])
  obtain ⟨M, hregular, hp⟩ := hM
  let f := Equiv.ofBijective (D12Complex.Mobius.mobiusMap M)
    (D12Complex.Mobius.mobiusMap_bijective M hregular)
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x =>
    ((D12Complex.Mobius.mobiusMap_holomorphic M hregular).2 x (mem_univ x)).1)
  exact ⟨hf.homeoOfEquivCompactToT2, M, hregular, rfl, hp⟩

theorem regularJordanSphericalSeparation :
    RegularJordanSpec.regularJordanSphericalSeparation_type := by
  intro γ p e c he hγ
  let L := jordanComplexCoordinates
  let F : OnePoint Plane ≃ₜ DiskSpec.S := L.toHomeomorph.onePointCongr.trans e
  obtain ⟨J⟩ := P202.PlanarRegionComponents.sphericalJordanSides c
  have hJ : JordanSides (sphericalTrace c) J.boundedSide J.unboundedSide :=
    ⟨J.bounded_open, J.unbounded_open, J.bounded_connected, J.unbounded_connected,
      J.disjoint, J.union_eq, J.bounded_frontier, J.unbounded_frontier⟩
  have htrace : F '' sphericalTrace c = range γ := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, hγ t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, (hγ t).symm⟩
  have hplanar : JordanSides c.trace (planarPart J.boundedSide) (planarPart J.unboundedSide) := by
    refine ⟨J.bounded_open.preimage OnePoint.continuous_coe,
      J.unbounded_open.preimage OnePoint.continuous_coe,
      P202.PlanarRegionComponents.planarPart_connected J.bounded_open J.bounded_connected,
      P202.PlanarRegionComponents.planarPart_connected J.unbounded_open J.unbounded_connected,
      J.disjoint.preimage _, ?_,
      P202.PlanarRegionComponents.planar_frontier_side J.bounded_frontier,
      P202.PlanarRegionComponents.planar_frontier_side J.unbounded_frontier⟩
    change _ ⁻¹' J.boundedSide ∪ _ ⁻¹' J.unboundedSide = _
    rw [← preimage_union, J.union_eq, preimage_compl]
    exact congrArg compl (preimage_image_eq _ OnePoint.coe_injective)
  have hbound := P202.PlanarRegionComponents.spherical_side_bounded J
  have hunbound := P202.PlanarRegionComponents.planarPart_unbounded_of_infty
    J.unbounded_open J.infinity_unbounded
  let A := L '' planarPart J.boundedSide
  let B := L '' planarPart J.unboundedSide
  have hA : Bornology.IsBounded A := L.toContinuousLinearMap.lipschitzWith.isBounded_image hbound
  have hB : ¬Bornology.IsBounded B := by
    intro hb
    apply hunbound
    have hb' : Bornology.IsBounded (L.symm '' (L '' planarPart J.unboundedSide)) :=
      L.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb
    have heq : L.symm '' (L '' planarPart J.unboundedSide) = planarPart J.unboundedSide :=
      L.toEquiv.symm.image_symm_image _
    exact heq ▸ hb'
  obtain ⟨k, hk, hka, hkb⟩ :=
    regularJordanWinding c A B (sides_image L.toHomeomorph hplanar) hA hB
  have hs := sides_image F hJ
  rw [htrace] at hs
  have hfinite (a : ℂ) : F (↑(L.symm a) : OnePoint Plane) = e (DiskSpec.sphereFinite a) := by
    change e (DiskSpec.sphereFinite (L (L.symm a))) = _
    rw [L.apply_symm_apply]
  refine ⟨F '' J.boundedSide, F '' J.unboundedSide, hs,
    ⟨OnePoint.infty, J.infinity_unbounded, he⟩, k, hk, ?_, ?_⟩
  · intro a ha havoids
    obtain ⟨z, hz, hza⟩ := ha
    have hfin := F.injective (hza.trans (hfinite a).symm) ▸ hz
    exact hka a ⟨L.symm a, hfin, L.apply_symm_apply a⟩ havoids
  · intro a ha havoids
    obtain ⟨z, hz, hza⟩ := ha
    have hfin := F.injective (hza.trans (hfinite a).symm) ▸ hz
    exact hkb a ⟨L.symm a, hfin, L.apply_symm_apply a⟩ havoids

end YeChenII
