import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JordanSides
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Winding
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PlanarRegionComponents
import MathGenome.Internal.ODEDynamics.D13Unified.Ch21.IndexJump
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.ComplementPeriods
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology
open scoped ContDiff unitInterval
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides IsPolygon)
open D12Complex (IsDomain sphereFinite sphereInfty)

namespace YeChenExp

private abbrev planeCoordinates := Complex.orthonormalBasisOneI.repr
private abbrev planeHomeomorph := planeCoordinates.toContinuousLinearEquiv.toHomeomorph

open P202Specs.PlanarRegionTopology (RegularJordanCurve realLift quarterTurn)

private def planeCurve (c : RegularJordanLoop) : RegularJordanCurve where
  parametrization := ⟨planeCoordinates ∘ c.curve, planeCoordinates.continuous.comp c.curve.continuous⟩
  injective := planeCoordinates.injective.comp c.injective
  joins := c.joins
  smooth_off_joins t ht :=
    planeCoordinates.toContinuousLinearEquiv.contDiff.contDiffAt.comp t (c.smooth_off_joins t ht)
  regular_joins t := by
    obtain ⟨δ, l, r, hδ, hl, hr, hel, her, hdl, hdr, hn⟩ := c.regular_joins t
    have ht : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    let e := planeCoordinates.toContinuousLinearEquiv
    have deriv_map (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Ioo (t - δ) (t + δ))) :
        deriv (e ∘ f) t = e (deriv f t) :=
      (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt).deriv
    refine ⟨δ, e ∘ l, e ∘ r, hδ, e.contDiff.contDiffOn.comp hl (mapsTo_univ _ _),
      e.contDiff.contDiffOn.comp hr (mapsTo_univ _ _),
      fun x hx => congrArg e (hel hx), fun x hx => congrArg e (her hx), ?_, ?_, ?_⟩
    · rw [deriv_map l hl]
      exact fun h => hdl (e.injective (h.trans e.map_zero.symm))
    · rw [deriv_map r hr]
      exact fun h => hdr (e.injective (h.trans e.map_zero.symm))
    · rw [deriv_map l hl, deriv_map r hr]
      intro h
      apply hn
      apply planeCoordinates.injective
      simpa [e, NormedSpace.normalize, ← map_smul, ← map_neg] using h

private theorem preimage_planeTrace (c : RegularJordanLoop) :
    planeHomeomorph ⁻¹' (planeCurve c).trace = c.trace := by
  ext z
  change (∃ t, planeCoordinates (c.curve t) = planeCoordinates z) ↔ ∃ t, c.curve t = z
  exact ⟨fun ⟨t, h⟩ => ⟨t, planeCoordinates.injective h⟩,
    fun ⟨t, h⟩ => ⟨t, congrArg planeCoordinates h⟩⟩

private theorem IsJordanSides.inside_subset (h : IsJordanSides c A B) : A ⊆ c.traceᶜ :=
  fun _ ha => h.union_eq ▸ Or.inl ha

private theorem IsJordanSides.outside_subset (h : IsJordanSides c A B) : B ⊆ c.traceᶜ :=
  fun _ hb => h.union_eq ▸ Or.inr hb

private theorem IsJordanSides.closure_inside (h : IsJordanSides c A B) :
    closure A = A ∪ c.trace := by rw [← h.frontier_inside, closure_eq_self_union_frontier]

private theorem IsJordanSides.closure_outside (h : IsJordanSides c A B) :
    closure B = B ∪ c.trace := by rw [← h.frontier_outside, closure_eq_self_union_frontier]

private theorem IsJordanSides.compl_inside (h : IsJordanSides c A B) :
    Aᶜ = closure B := by
  rw [IsJordanSides.closure_outside h]
  ext z
  constructor
  · intro hz
    by_cases ht : z ∈ c.trace
    · exact Or.inr ht
    · have hu : z ∈ A ∪ B := h.union_eq.symm ▸ ht
      exact Or.inl (hu.resolve_left hz)
  · rintro (hb | ht) ha
    · exact disjoint_left.mp h.disjoint ha hb
    · exact IsJordanSides.inside_subset h ha ht

private theorem spherical_complement_connected (h : IsJordanSides c A B) :
    IsConnected (sphereFinite '' A)ᶜ := by
  let E : Set Sphere := sphereFinite '' B
  have hE : IsConnected E := h.connected_outside.image _ OnePoint.continuous_coe.continuousOn
  have hi : sphereInfty ∈ closure E := by
    rw [mem_closure_iff]
    intro O hO hiO
    have hK := (OnePoint.isOpen_iff_of_mem' hiO).mp hO |>.1
    by_contra hn
    apply h.unbounded_outside (hK.isBounded.subset ?_)
    intro z hz
    exact fun hzO => hn ⟨sphereFinite z, hzO, ⟨z, hz, rfl⟩⟩
  have hcl : closure E = (sphereFinite '' A)ᶜ := by
    apply Subset.antisymm
    · apply closure_minimal _ ((OnePoint.isOpenMap_coe _ h.open_inside).isClosed_compl)
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      exact disjoint_left.mp h.disjoint (OnePoint.coe_injective he ▸ hw) hz
    · intro z hz
      induction z using OnePoint.rec with
      | infty => exact hi
      | coe z =>
        have hz' : z ∈ closure B :=
          IsJordanSides.compl_inside h ▸ (fun ha => hz ⟨z, ha, rfl⟩)
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image B] at hz'
        exact hz'
  exact hcl ▸ hE.closure

theorem regularJordanSeparation :
    Specs.YeChenExp.JordanSides.regularJordanSeparation_type := by
  intro c
  obtain ⟨P, Q, hP, hQ, hcP, hcQ, hbP, hbQ, hd, hu, hfp, hfq⟩ :=
    P202.PlanarRegionComponents.planarJordanSeparation (planeCurve c)
  let A := planeHomeomorph ⁻¹' P
  let B := planeHomeomorph ⁻¹' Q
  have h : IsJordanSides c A B := by
    refine ⟨hP.preimage planeHomeomorph.continuous, hQ.preimage planeHomeomorph.continuous,
      planeHomeomorph.isConnected_preimage.mpr hcP, planeHomeomorph.isConnected_preimage.mpr hcQ,
      ?_, ?_, hd.preimage _, ?_, ?_, ?_⟩
    · exact planeCoordinates.symm.isometry.lipschitzWith.isBounded_image hbP |>.subset
        (fun z hz => ⟨planeCoordinates z, hz, planeCoordinates.symm_apply_apply z⟩)
    · intro hb
      apply hbQ
      exact (planeCoordinates.isometry.lipschitzWith.isBounded_image hb).subset
        (fun z hz => ⟨planeCoordinates.symm z, by
          change planeCoordinates (planeCoordinates.symm z) ∈ Q
          rwa [planeCoordinates.apply_symm_apply],
          planeCoordinates.apply_symm_apply z⟩)
    · rw [← preimage_union, hu, preimage_compl, preimage_planeTrace]
    · rw [← planeHomeomorph.preimage_frontier, hfp, preimage_planeTrace]
    · rw [← planeHomeomorph.preimage_frontier, hfq, preimage_planeTrace]
  exact ⟨A, B, h, (simplyConnected_iff_sphericalComplement_connected A
    ⟨h.connected_inside.nonempty, h.open_inside, h.connected_inside.isPreconnected⟩).mpr
      (spherical_complement_connected h)⟩


private theorem subset_one_side (h : IsJordanSides c A B) (hK : IsPreconnected K)
    (hKt : K ⊆ c.traceᶜ) : K ⊆ A ∨ K ⊆ B :=
  IsPreconnected.subset_or_subset h.open_inside h.open_outside h.disjoint
    (h.union_eq.symm ▸ hKt) hK

private theorem trace_connected (c : RegularJordanLoop) : IsConnected c.trace :=
  isConnected_range c.curve.continuous

private theorem closure_inside_of_trace_inside (hc : IsJordanSides c A B)
    (hd : IsJordanSides d U V) (h : d.trace ⊆ A) : closure U ⊆ A := by
  have hsub : closure B ⊆ V := by
    have hcomp : closure B ⊆ d.traceᶜ := by
      intro z hz ht
      exact (show z ∈ Aᶜ from IsJordanSides.compl_inside hc ▸ hz) (h ht)
    rcases subset_one_side hd hc.connected_outside.closure.isPreconnected hcomp with hU | hV
    · exact False.elim (hc.unbounded_outside
        (hd.bounded_inside.subset (subset_closure.trans hU)))
    · exact hV
  intro z hz
  rw [← compl_compl A, IsJordanSides.compl_inside hc]
  intro hB
  have hV := hsub hB
  rw [IsJordanSides.closure_inside hd] at hz
  rcases hz with hU | ht
  · exact disjoint_left.mp hd.disjoint hU hV
  · exact IsJordanSides.outside_subset hd hV ht

theorem jordanNesting : Specs.YeChenExp.JordanSides.jordanNesting_type := by
  intro c d A B U V hc hd hdis
  have h₁ : d.trace ⊆ A ↔ closure U ⊆ A :=
    ⟨closure_inside_of_trace_inside hc hd, fun h z hz =>
      h (IsJordanSides.closure_inside hd ▸ Or.inr hz)⟩
  have h₂ : c.trace ⊆ U ↔ closure A ⊆ U :=
    ⟨closure_inside_of_trace_inside hd hc, fun h z hz =>
      h (IsJordanSides.closure_inside hc ▸ Or.inr hz)⟩
  refine ⟨h₁, h₂, ?_⟩
  rcases subset_one_side hc (trace_connected d).isPreconnected
    (fun _ hz ht => disjoint_left.mp hdis ht hz) with hDA | hDB
  · exact Or.inl (h₁.mp hDA)
  rcases subset_one_side hd (trace_connected c).isPreconnected
    (fun _ hz ht => disjoint_left.mp hdis hz ht) with hCU | hCV
  · exact Or.inr (Or.inl (h₂.mp hCU))
  · refine Or.inr (Or.inr (disjoint_left.mpr ?_))
    have hAV : A ⊆ V := by
      rcases subset_one_side hd hc.connected_inside.isPreconnected
        (fun _ ha ht => disjoint_left.mp hc.disjoint ha (hDB ht)) with hAU | hAV
      · obtain ⟨z, hz⟩ := (trace_connected c).nonempty
        have hzA : z ∈ closure A := IsJordanSides.closure_inside hc ▸ Or.inr hz
        have hzU : z ∈ closure U := closure_mono hAU hzA
        have hn : z ∉ closure U :=
          by
            have hV := hCV hz
            rw [IsJordanSides.closure_inside hd]
            rintro (hu | ht)
            · exact disjoint_left.mp hd.disjoint hu hV
            · exact IsJordanSides.outside_subset hd hV ht
        exact False.elim (hn hzU)
      · exact hAV
    intro z hzA hzU
    have hzV : z ∈ closure V := closure_mono hAV hzA
    rw [IsJordanSides.closure_inside hd] at hzU
    rcases hzU with hu | ht
    · exact (show z ∈ Uᶜ from IsJordanSides.compl_inside hd ▸ hzV) hu
    · exact (disjoint_left.mp hc.disjoint (by
      rw [IsJordanSides.closure_inside hc] at hzA
      exact hzA.resolve_right (fun ht' => disjoint_left.mp hdis ht' ht)) (hDB ht))


open D13Unified.Ch21.IndexProperties (Loop Avoids circleLoop index period)
open D13Unified.Ch21.IndexJump (index_constant_on_preconnected local_index_difference_limit
  index_eq_of_scaled_displacement)
open Specs.YeChenExp.JordanSides (lift ParameterCircle)

private theorem trace_traversal (c : RegularJordanLoop) :
    range (circleLoop c.curve) = c.trace :=
  D13Unified.Ch21.IndexProperties.circle_trace _

private theorem winding_eq_index (c : RegularJordanLoop) (z : ℂ) :
    winding c.traversal z = index (circleLoop c.curve) z := rfl

private theorem normal_sides (h : IsJordanSides c A B) (t : ℝ)
    (ht : (t : ParameterCircle) ∉ c.joins) :
    ∃ ε > (0 : ℝ),
      let plus (r : ℝ) := lift c.curve t + r • (Complex.I * deriv (lift c.curve) t)
      let minus (r : ℝ) := lift c.curve t - r • (Complex.I * deriv (lift c.curve) t)
      (∀ r ∈ Ioo (0 : ℝ) ε, plus r ∈ A ∧ minus r ∈ B) ∨
      (∀ r ∈ Ioo (0 : ℝ) ε, plus r ∈ B ∧ minus r ∈ A) := by
  let P := planeHomeomorph.symm ⁻¹' A
  let Q := planeHomeomorph.symm ⁻¹' B
  have hu : P ∪ Q = (planeCurve c).traceᶜ := by
    have he : planeHomeomorph.symm ⁻¹' c.trace = (planeCurve c).trace := by
      rw [← preimage_planeTrace c, preimage_preimage]
      ext x
      change planeHomeomorph (planeHomeomorph.symm x) ∈ (planeCurve c).trace ↔ x ∈ (planeCurve c).trace
      rw [planeHomeomorph.apply_symm_apply]
    rw [← preimage_union, h.union_eq, preimage_compl, he]
  have hf (D : Set ℂ) (hD : frontier D = c.trace) :
      frontier (planeHomeomorph.symm ⁻¹' D) = (planeCurve c).trace := by
    rw [← planeHomeomorph.symm.preimage_frontier, hD, ← preimage_planeTrace c,
      preimage_preimage]
    ext x
    change planeHomeomorph (planeHomeomorph.symm x) ∈ (planeCurve c).trace ↔ x ∈ (planeCurve c).trace
    rw [planeHomeomorph.apply_symm_apply]
  have hd : Disjoint P Q := h.disjoint.preimage _
  have hnorm := P202.PlanarRegionComponents.SmoothNormal.normalRayDichotomy (planeCurve c) P Q
    (h.open_inside.preimage planeHomeomorph.symm.continuous)
    (h.open_outside.preimage planeHomeomorph.symm.continuous) hd hu
    (hf A h.frontier_inside) (hf B h.frontier_outside) t ht
  have hder : deriv (realLift (planeCurve c).parametrization) t =
      planeCoordinates (deriv (lift c.curve) t) :=
    (planeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((c.smooth_off_joins t ht).differentiableAt (by simp)).hasDerivAt).deriv
  have hrot (z : ℂ) : quarterTurn (planeCoordinates z) = planeCoordinates (Complex.I * z) := by
    ext i
    fin_cases i <;> simp [quarterTurn, Complex.orthonormalBasisOneI_repr_apply, Complex.mul_re,
      Complex.mul_im]
  obtain ⟨ε, he, hcases⟩ := hnorm
  refine ⟨ε, he, ?_⟩
  have htranslate (D : Set ℂ) (r : ℝ) :
      (realLift (planeCurve c).parametrization t +
        r • quarterTurn (deriv (realLift (planeCurve c).parametrization) t)
        ∈ planeHomeomorph.symm ⁻¹' D) ↔
        lift c.curve t + r • (Complex.I * deriv (lift c.curve) t) ∈ D := by
    rw [hder, hrot]
    change planeCoordinates.symm (planeCoordinates (lift c.curve t) +
      r • planeCoordinates (Complex.I * deriv (lift c.curve) t)) ∈ D ↔ _
    rw [← map_smul, ← map_add, planeCoordinates.symm_apply_apply]
  rcases hcases with hp | hm
  · left
    intro r hr
    obtain ⟨ha, hb⟩ := hp r hr.1 hr.2
    exact ⟨(htranslate A r).mp ha, by simpa [sub_eq_add_neg] using (htranslate B (-r)).mp hb⟩
  · right
    intro r hr
    obtain ⟨ha, hb⟩ := hm r hr.1 hr.2
    exact ⟨(htranslate B r).mp ha, by simpa [sub_eq_add_neg] using (htranslate A (-r)).mp hb⟩

private theorem crossing_near_midpoint {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a (1 / 2)) (ha : 0 < a) (hz : f (1 / 2) = 0) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < 1 / 2 ∧ 1 / 2 < r ∧ r ≤ 1 ∧
      f l < 0 ∧ 0 < f r ∧ ∀ t ∈ Icc l r, f t = 0 → t = 1 / 2 := by
  have hp := hf.tendsto_slope (Ioi_mem_nhds ha)
  obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨ε, he, hball⟩ := Metric.mem_nhds_iff.mp hO
  let d := min (ε / 2) (1 / 4)
  have hd : 0 < d := lt_min (half_pos he) (by norm_num)
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hd₄ : d ≤ 1 / 4 := min_le_right _ _
  have hsign (x : ℝ) (hx : x ∈ Icc (1 / 2 - d) (1 / 2 + d)) (hn : x ≠ 1 / 2) :
      0 < f x / (x - 1 / 2) := by
    have hb : x ∈ Metric.ball (1 / 2 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs := hsub (show x ∈ O ∩ ({1 / 2} : Set ℝ)ᶜ from ⟨hball hb, hn⟩)
    change 0 < slope f (1 / 2) x at hs
    rwa [slope_def_field, hz, sub_zero] at hs
  refine ⟨1 / 2 - d, 1 / 2 + d, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rcases div_pos_iff.mp (hsign _ ⟨le_rfl, by linarith⟩ (by linarith)) with h | h
    · linarith [h.2]
    · exact h.1
  · rcases div_pos_iff.mp (hsign _ ⟨by linarith, le_rfl⟩ (by linarith)) with h | h
    · exact h.1
    · linarith [h.2]
  · intro x hx heq
    by_contra hn
    simpa [heq] using hsign x hx hn

/-- Shift the chosen smooth point to the middle of the parameter interval.
Complex multiplication sends its tangent to 1 and its positive normal to I. -/
private theorem normal_jump_limit (c : RegularJordanLoop) (t : ℝ)
    (ht : (t : ParameterCircle) ∉ c.joins)
    (hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (lift c.curve t + r • (Complex.I * deriv (lift c.curve) t)) ∉ c.trace ∧
      (lift c.curve t - r • (Complex.I * deriv (lift c.curve) t)) ∉ c.trace) :
    Tendsto (fun r : ℝ =>
      let v := Complex.I * deriv (lift c.curve) t
      let z := lift c.curve t
      ((index (circleLoop c.curve) (z + r • v) -
        index (circleLoop c.curve) (z - r • v) : ℤ) : ℂ) * period) (𝓝[>] 0) (𝓝 period) := by
  let a : ℝ := 1 / 2
  let m : I := ⟨a, by constructor <;> norm_num [a]⟩
  let shift := t - a
  let z := lift c.curve t
  let d := deriv (lift c.curve) t
  let v := Complex.I * d
  let C := d⁻¹
  have hdiff := ((c.smooth_off_joins t ht).differentiableAt (by simp)).hasDerivAt
  have hdpl := P202.PlanarRegionComponents.SmoothNormal.realLift_deriv_ne_zero (planeCurve c) t ht
  have hd : d ≠ 0 := by
    intro hz
    apply hdpl
    have he := (planeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hdiff).deriv
    change deriv (realLift (planeCurve c).parametrization) t = planeCoordinates d at he
    rw [he, hz, map_zero]
  have hC : C ≠ 0 := inv_ne_zero hd
  have hCd : C * d = 1 := inv_mul_cancel₀ hd
  have hCv : C * v = Complex.I := by
    calc
      C * v = Complex.I * (C * d) := by dsimp [v]; ring
      _ = _ := by rw [hCd, mul_one]
  have hper (x : ℝ) : lift c.curve (x + 1) = lift c.curve x := by
    unfold lift
    rw [AddCircle.coe_add_period]
  have hccont : Continuous (lift c.curve) :=
    c.curve.continuous.comp (AddCircle.continuous_mk' _)
  let β : Loop := ⟨⟨fun x => lift c.curve ((x : ℝ) + shift), by fun_prop⟩, by
    change lift c.curve (0 + shift) = lift c.curve (1 + shift)
    rw [zero_add, add_comm (1 : ℝ), hper]⟩
  let g (x : ℝ) := C * (lift c.curve (x + shift) - z)
  let α : Loop := ⟨⟨fun x => C * (β x - z),
    continuous_const.mul (β.map.continuous.sub continuous_const)⟩,
    congrArg (fun y => C * (y - z)) β.closed⟩
  have halign : a + shift = t := by dsimp [shift]; ring
  have hzero : α m = 0 := by change g a = 0; simp [g, halign, z]
  have hunique (x : I) (hx : α x = 0) : x = m := by
    have hx' : lift c.curve ((x : ℝ) + shift) = lift c.curve t := by
      change C * (lift c.curve ((x : ℝ) + shift) - z) = 0 at hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hC)
    have he := c.injective hx'
    obtain ⟨k, hk⟩ := (D13Unified.Ch21.IndexProperties.circle_parameter_eq
      ((x : ℝ) + shift) t).mp he
    have hk' : (x : ℝ) = a + (k : ℝ) := by linarith
    have hlo : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by
        have hx0 := unitInterval.nonneg x
        dsimp [a] at hk'
        linarith)
    have hhi : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by
        have hx1 := unitInterval.le_one x
        dsimp [a] at hk'
        linarith)
    have hk0 : k = 0 := by omega
    exact Subtype.ext (by simpa [m, hk0] using hk')
  have hshift : HasDerivAt (fun x : ℝ => lift c.curve (x + shift)) d a := by
    have h := hdiff.scomp_of_eq a ((hasDerivAt_id a).add_const shift) halign.symm
    rw [one_smul] at h
    exact h
  have hgd : HasDerivAt g 1 a := by
    simpa only [hCd] using (hshift.sub_const z).const_mul C
  have hfd : HasDerivAt (fun x => (g x).re) 1 (1 / 2) := by
    simpa [Function.comp_def, a] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hgd
  obtain ⟨l, r, hl, hlm, hmr, hr, hLeft, hRight, haxis⟩ :=
    crossing_near_midpoint hfd (by norm_num) (by simp [g, halign, z, ← show a = 1 / 2 from rfl])
  let lI : I := ⟨l, hl, by linarith⟩
  let rI : I := ⟨r, by linarith, hr⟩
  have hlim := local_index_difference_limit α lI m rI hlm hmr hzero hunique
    (fun x hx he => Subtype.ext (haxis x ⟨hx.1, hx.2⟩ he)) hLeft hRight
  have hshiftIndex (p : ℂ) (hp : p ∉ c.trace) : index β p = index (circleLoop c.curve) p := by
    let H : C(I × I, ℂ) := ⟨fun st => lift c.curve ((st.2 : ℝ) + (st.1 : ℝ) * shift),
      by fun_prop⟩
    symm
    apply D13Unified.Ch21.IndexProperties.homotopy_invariant (circleLoop c.curve) β p H
    · intro x
      change lift c.curve ((x : ℝ) + 0 * shift) = lift c.curve x
      rw [zero_mul, add_zero]
    · intro x
      change lift c.curve ((x : ℝ) + 1 * shift) = lift c.curve ((x : ℝ) + shift)
      rw [one_mul]
    · intro s
      change lift c.curve (0 + (s : ℝ) * shift) = lift c.curve (1 + (s : ℝ) * shift)
      rw [zero_add, add_comm (1 : ℝ), hper]
    · exact fun s x he => hp ⟨_, he⟩
  have htrace : range β = c.trace := by
    let γ : C(ParameterCircle, ℂ) := ⟨fun x => c.curve (x + (shift : ParameterCircle)),
      c.curve.continuous.comp (continuous_id.add continuous_const)⟩
    have hb : (β : I → ℂ) = circleLoop γ := by
      funext x
      change c.curve (((x : ℝ) + shift : ℝ) : ParameterCircle) =
        c.curve (((x : ℝ) : ParameterCircle) + (shift : ParameterCircle))
      rw [AddCircle.coe_add]
    change range (β : I → ℂ) = _
    rw [hb, D13Unified.Ch21.IndexProperties.circle_trace]
    change range (c.curve ∘ fun x : ParameterCircle => x + (shift : ParameterCircle)) =
      range c.curve
    rw [range_comp, (add_right_surjective (shift : ParameterCircle)).range_eq, image_univ]
  apply hlim.congr'
  filter_upwards [hev] with ε hε
  have hp : index α ((ε : ℂ) * Complex.I) = index β (z + ε • v) := by
    apply index_eq_of_scaled_displacement α β _ _ C hC (fun x he => hε.1 (htrace ▸ (show _ ∈ range β from ⟨x, he⟩)))
    intro x
    change C * (β x - z) - (ε : ℂ) * Complex.I = C * (β x - (z + ε • v))
    rw [Complex.real_smul, ← hCv]
    ring
  have hm : index α (-((ε : ℂ) * Complex.I)) = index β (z - ε • v) := by
    apply index_eq_of_scaled_displacement α β _ _ C hC (fun x he => hε.2 (htrace ▸ (show _ ∈ range β from ⟨x, he⟩)))
    intro x
    change C * (β x - z) - -((ε : ℂ) * Complex.I) = C * (β x - (z - ε • v))
    rw [Complex.real_smul, ← hCv]
    ring
  rw [hp, hm, hshiftIndex _ hε.1, hshiftIndex _ hε.2]


private theorem winding_on_sides (h : IsJordanSides c A B) :
    ∃ k : ℤ, (∀ z ∈ A, index (circleLoop c.curve) z = k) ∧
      (∀ z ∈ B, index (circleLoop c.curve) z = 0) := by
  let α := circleLoop c.curve
  have hA : A ⊆ (range α)ᶜ := by rw [trace_traversal c]; exact IsJordanSides.inside_subset h
  have hB : B ⊆ (range α)ᶜ := by rw [trace_traversal c]; exact IsJordanSides.outside_subset h
  obtain ⟨p, hp⟩ := h.connected_inside.nonempty
  obtain ⟨R, hR, hzero⟩ := D13Unified.Ch21.IndexProperties.index_zero_outside_ball α
  have hfar : ∃ q ∈ B, R < ‖q‖ := by
    by_contra! hn
    exact h.unbounded_outside ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (fun q hq => by simpa [Metric.mem_closedBall, dist_zero_right] using hn q hq))
  obtain ⟨q, hq, hqr⟩ := hfar
  exact ⟨index α p, fun z hz => index_constant_on_preconnected α A
    h.connected_inside.isPreconnected hA z hz p hp,
    fun z hz => (index_constant_on_preconnected α B
      h.connected_outside.isPreconnected hB z hz q hq).trans (hzero q hqr).2⟩

private theorem winding_sign_at (h : IsJordanSides c A B) (k : ℤ)
    (hA : ∀ z ∈ A, index (circleLoop c.curve) z = k)
    (hB : ∀ z ∈ B, index (circleLoop c.curve) z = 0)
    (t : ℝ) (ht : (t : ParameterCircle) ∉ c.joins) :
    ∃ ε > (0 : ℝ), let v := Complex.I * deriv (lift c.curve) t
      let z := lift c.curve t
      ((k = 1 ∧ ∀ r ∈ Ioo 0 ε, z + r • v ∈ A ∧ z - r • v ∈ B) ∨
       (k = -1 ∧ ∀ r ∈ Ioo 0 ε, z + r • v ∈ B ∧ z - r • v ∈ A)) := by
  obtain ⟨ε, he, hs⟩ := normal_sides h t ht
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) ε :=
    (show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < ε from Iio_mem_nhds he).filter_mono
        nhdsWithin_le_nhds)
  have hav : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (lift c.curve t + r • (Complex.I * deriv (lift c.curve) t)) ∉ c.trace ∧
      (lift c.curve t - r • (Complex.I * deriv (lift c.curve) t)) ∉ c.trace := hpos.mono (fun r hr => by
    rcases hs with ha | hb
    · exact ⟨IsJordanSides.inside_subset h (ha r hr).1,
        IsJordanSides.outside_subset h (ha r hr).2⟩
    · exact ⟨IsJordanSides.outside_subset h (hb r hr).1,
        IsJordanSides.inside_subset h (hb r hr).2⟩)
  have hj := normal_jump_limit c t ht hav
  have cancel (j : ℤ) (hj : Tendsto (fun _ : ℝ => (j : ℂ) * period)
      (𝓝[>] (0 : ℝ)) (𝓝 period)) : j = 1 := by
    have heq := tendsto_nhds_unique tendsto_const_nhds hj
    have h' : (j : ℂ) = 1 := mul_right_cancel₀
      D13Unified.Ch21.IndexProperties.period_ne_zero (by simpa using heq)
    exact_mod_cast h'
  refine ⟨ε, he, ?_⟩
  rcases hs with ha | hb
  · left
    refine ⟨cancel k (hj.congr' ?_), ha⟩
    filter_upwards [hpos] with r hr
    dsimp only
    rw [hA _ (ha r hr).1, hB _ (ha r hr).2, sub_zero]
  · right
    refine ⟨?_, hb⟩
    have hn : -k = 1 := cancel (-k) (hj.congr' ?_)
    · omega
    filter_upwards [hpos] with r hr
    dsimp only
    rw [hB _ (hb r hr).1, hA _ (hb r hr).2, zero_sub]

theorem regularJordanWinding : Specs.YeChenExp.JordanSides.regularJordanWinding_type := by
  intro c A B h
  obtain ⟨k, hA, hB⟩ := winding_on_sides h
  obtain ⟨t, ht⟩ := P202.PlanarRegionComponents.exists_parameter_not_join (planeCurve c)
  obtain ⟨ε, he, hs⟩ := winding_sign_at h k hA hB t ht
  refine ⟨hB, k, hs.imp And.left And.left, hA, ?_⟩
  intro t ht
  obtain ⟨δ, hδ, hs⟩ := winding_sign_at h k hA hB t ht
  refine ⟨δ, hδ, ?_⟩
  rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
  · simpa using hpos
  · simpa using hneg

theorem jordanInsideTest : Specs.YeChenExp.JordanSides.jordanInsideTest_type := by
  intro c A B h z hz
  obtain ⟨hB, k, hk, hA, _⟩ := regularJordanWinding c A B h
  have hz' : z ∈ A ∪ B := h.union_eq.symm ▸ hz
  refine ⟨fun ha => by rw [hA z ha]; rcases hk with rfl | rfl <;> decide, ?_⟩
  exact fun hn => hz'.resolve_right (fun hb => hn (hB z hb))

theorem simplyConnected_fillsJordan (U : Set ℂ) (hU : IsDomain U)
    (hs : SimplyConnectedSpace U) (c : RegularJordanLoop) (hc : c.trace ⊆ U)
    (h : IsJordanSides c A B) : A ⊆ U := by
  intro z hz
  by_contra hn
  let f : ℂ → ℂ := fun w => w - z
  obtain ⟨L, hL, hExp⟩ := exists_holomorphicLog U hU hs f
    ⟨hU.2.1, fun _ _ => (differentiableAt_id.sub_const z)⟩
    (fun w hw he => hn (sub_eq_zero.mp he ▸ hw))
  let α := circleLoop c.curve
  have hα (t : I) : α t ∈ U := hc ⟨_, rfl⟩
  have hLc : ContinuousOn L U := fun w hw => (hL.2 w hw).continuousAt.continuousWithinAt
  let logLift : C(I, ℂ) := ⟨fun t => L (α t), hLc.comp_continuous α.map.continuous hα⟩
  have hzero : index α z = 0 := by
    symm
    apply (D13Unified.Ch21.IndexProperties.index_characterization α z
      (fun t he => hn (he ▸ hα t)) 0).mp
    refine ⟨logLift, fun t => hExp (α t) (hα t), ?_⟩
    change L (α 1) - L (α 0) = (0 : ℤ) * period
    rw [α.closed]
    simp
  exact (jordanInsideTest c A B h z (IsJordanSides.inside_subset h hz)).mp hz hzero


open D12Complex (segmentIntegral IntegralCycle)
open D12Complex.PolygonRepresentation
open D12Complex.PolygonRepresentation.Grid

/-- A compact part of the disconnected spherical complement has a finite grid
neighborhood whose surviving directed edges lie in the domain. Their total
period at a point of that omitted part is nonzero, even on a grid line. -/
private theorem grid_boundary_with_nonzero_period (U : Set ℂ) (hU : IsOpen U)
    (hdisc : ¬ IsConnected (sphereFinite '' U)ᶜ) :
    ∃ (a : ℂ) (h : ℝ) (S : Finset Vertex), a ∉ U ∧ 0 < h ∧
      let E := (edges h S).filter (fun e => e.swap ∉ edges h S)
      (⋃ e : E, segment ℝ e.val.1 e.val.2) ⊆ U ∧
      (∑ e ∈ E, segmentIntegral (fun z => 1 / (z - a)) e.1 e.2) ≠ 0 := by
  classical
  obtain ⟨A, B, hA, hB, hAn, _, hd, hcover, hiB⟩ :=
    D12Complex.ComplementPeriods.complement_compact_partition U hU hdisc
  let K := sphereFinite ⁻¹' A
  let W := (sphereFinite ⁻¹' B)ᶜ
  have hiA : sphereInfty ∉ A := fun ha => disjoint_left.mp hd ha hiB
  have hK : IsCompact K := (OnePoint.isClosed_iff_of_notMem hiA).mp hA |>.2
  have hW : IsOpen W := (hB.preimage OnePoint.continuous_coe).isOpen_compl
  have hKW : K ⊆ W := fun _ hz hb => disjoint_left.mp hd hz hb
  obtain ⟨p, hp⟩ := hAn
  have hpne : p ≠ sphereInfty := fun he => hiA (he ▸ hp)
  obtain ⟨a, ha₀⟩ := OnePoint.ne_infty_iff_exists.mp hpne
  subst p
  have ha : a ∈ K := hp
  have haU : a ∉ U := by
    intro hz
    have hcomp : sphereFinite a ∈ A ∪ B := Or.inl hp
    rw [hcover] at hcomp
    exact hcomp ⟨a, hz, rfl⟩
  obtain ⟨h, S, V, hh, hV, hKV, hS, hSW⟩ :=
    exists_finite_grid_neighborhood K W hK hW hKW
  let E₀ := edges h S
  let E := E₀.filter (fun e => e.swap ∉ E₀)
  let T := ⋃ e : E, segment ℝ e.val.1 e.val.2
  have hVT : Disjoint V T := boundary_avoids h hh.le S V (fun p hp => (hS p).mp hp)
  have hTU : T ⊆ U := by
    intro z hz
    by_contra hn
    have hcompl : sphereFinite z ∈ A ∪ B := by
      rw [hcover]
      rintro ⟨w, hw, he⟩
      exact hn (OnePoint.coe_injective he ▸ hw)
    rcases hcompl with hza | hzb
    · exact disjoint_left.mp hVT (hKV hza) hz
    · exact hSW (boundary_subset_cells hh.le S hz) hzb
  refine ⟨a, h, S, haU, hh, hTU, ?_⟩
  change (∑ e ∈ E, segmentIntegral (fun z => 1 / (z - a)) e.1 e.2) ≠ 0
  obtain ⟨Γ, _, hΓT, hint⟩ := exists_polygonal_cycle_of_balanced_edges E
    (balanced_edges_cancel_reverse E₀ (edges_balanced hh.ne' S))
  have hΓV : Disjoint V Γ.trace := hVT.mono_right hΓT
  have hoff (q : ℂ) (hq : q ∈ offGrid h ∩ V) : Γ.index q = 1 := by
    have hraw : q ∉ ⋃ e : E₀, segment ℝ e.val.1 e.val.2 := by
      intro ht
      obtain ⟨e, he⟩ := mem_iUnion.mp ht
      obtain ⟨⟨p,i⟩, _, heq⟩ := Finset.mem_image.mp e.property
      exact (side_on_grid hh.le p i (by simpa only [heq] using he)).elim hq.1.1 hq.1.2
    have hTraw : T ⊆ ⋃ e : E₀, segment ℝ e.val.1 e.val.2 := by
      intro z hz
      obtain ⟨e, he⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨⟨e.val, (Finset.mem_filter.mp e.property).1⟩, he⟩
    have hcont : ContinuousOn (fun w : ℂ => 1 / (w - q))
        (⋃ e : E₀, segment ℝ e.val.1 e.val.2) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun z hz => sub_ne_zero.mpr (fun he => hraw (he ▸ hz)))
    rw [IntegralCycle.index_eq_integral Γ q (fun ht => hraw (hTraw (hΓT ht))),
      hint _ (hcont.mono hTraw), Finset.sum_coe_sort E
        (fun e : ℂ × ℂ => segmentIntegral (fun w => 1 / (w - q)) e.1 e.2)]
    rw [edge_sum_cancel_reverse E₀ _ (fun e he _ => D12Complex.segmentIntegral_reverse _ _ _
      (hcont.mono (fun z hz => mem_iUnion.mpr ⟨⟨e,he⟩, hz⟩))),
      sum_edges hh.ne' S, Finset.mul_sum]
    simp_rw [cell_kernel hh _ q hq.1, mem_cell_iff_containingCell hh hq.1]
    rw [Finset.sum_ite_eq']
    have hs : containingCell h q ∈ S := (hS _).mp ⟨q, mem_containingCell hh q, hq.2⟩
    simp [hs]
  have hindex := index_eq_of_dense Γ V (offGrid h) 1 hΓV
    (off_grid_dense_on_open h V hV) hoff a (hKV ha)
  have hcont : ContinuousOn (fun w : ℂ => 1 / (w - a)) T :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun he => haU (he ▸ hTU hz)))
  rw [IntegralCycle.index_eq_integral Γ a (disjoint_left.mp hΓV (hKV ha)),
    hint _ hcont, Finset.sum_coe_sort E
      (fun e : ℂ × ℂ => segmentIntegral (fun w => 1 / (w - a)) e.1 e.2)] at hindex
  intro he
  rw [he, mul_zero] at hindex
  exact zero_ne_one hindex

private def WalkPeriod (E : Finset (ℂ × ℂ)) (g : ℂ × ℂ → ℂ) (n : ℕ) (w : ℕ → ℂ) : Prop :=
  w n = w 0 ∧ (∀ i < n, (w i, w (i + 1)) ∈ E) ∧
    (∑ i ∈ Finset.range n, g (w i, w (i + 1))) ≠ 0

private theorem exists_walkPeriod (E : Finset (ℂ × ℂ)) (g : ℂ × ℂ → ℂ)
    (hb : ∀ z : ℂ, (E.filter (fun e => e.1 = z)).card =
      (E.filter (fun e => e.2 = z)).card) (hg : (∑ e ∈ E, g e) ≠ 0) :
    ∃ n w, WalkPeriod E g n w := by
  classical
  obtain ⟨B, instB, n, v, hv, hsum⟩ := exists_edge_walks E hb
  have hex : ∃ b, (∑ i : Fin (n b), g (v b i).val) ≠ 0 := by
    by_contra! he
    apply hg
    rw [← Finset.sum_coe_sort, ← hsum (fun e => g e.val)]
    exact Finset.sum_eq_zero (fun b _ => he b)
  obtain ⟨b, hb⟩ := hex
  let w : ℕ → ℂ := fun i => (v b i).val.1
  have hstep (i : ℕ) : (w i, w (i + 1)) = (v b i).val := by
    exact Prod.ext rfl ((hv b).2.2 i)
  refine ⟨n b, w, congrArg (fun e : E => e.val.1) (hv b).2.1,
    fun i _ => hstep i ▸ (v b i).property, ?_⟩
  rwa [← Fin.sum_univ_eq_sum_range, show (fun i : Fin (n b) => g (w i, w (i + 1))) =
    (fun i : Fin (n b) => g (v b i).val) from funext fun i => congrArg g (hstep i)]

/-- Cutting a walk at two equal vertices splits its period into two periods
of shorter walks. Minimize length among the walks with nonzero period. -/
private theorem exists_simple_walkPeriod (E : Finset (ℂ × ℂ)) (g : ℂ × ℂ → ℂ)
    (hex : ∃ n w, WalkPeriod E g n w) :
    ∃ n w, 0 < n ∧ WalkPeriod E g n w ∧ Set.InjOn w (Iio n) := by
  classical
  let n := Nat.find hex
  obtain ⟨w, hw₀, hwE, hwg⟩ := Nat.find_spec hex
  change w n = w 0 at hw₀
  change ∀ i < n, (w i, w (i + 1)) ∈ E at hwE
  change (∑ i ∈ Finset.range n, g (w i, w (i + 1))) ≠ 0 at hwg
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    simp [hn0] at hwg
  refine ⟨n, w, hn, ⟨hw₀, hwE, hwg⟩, ?_⟩
  have distinct (i j : ℕ) (hij : i < j) (hjn : j < n) (he : w i = w j) : False := by
    let p := j - i
    let q := n - j
    have hp : 0 < p := by dsimp [p]; omega
    have hq : 0 < q := by dsimp [q]; omega
    have hj : i + p = j := by dsimp [p]; omega
    have hn' : j + q = n := by dsimp [q]; omega
    let left (k : ℕ) := w (i + k)
    let right (k : ℕ) := if k < i then w k else w (j + (k - i))
    have hleft : ∀ k < p, (left k, left (k + 1)) = (w (i + k), w (i + k + 1)) := by
      intro k hk
      simp only [left, Nat.add_assoc]
    have hright₀ (k : ℕ) (hk : k < i) :
        (right k, right (k + 1)) = (w k, w (k + 1)) := by
      simp only [right, ite_eq_left hk]
      split_ifs with hki
      · rfl
      · have hk' : k + 1 = i := by omega
        rw [hk', Nat.sub_self, add_zero, he]
    have hright₁ (k : ℕ) :
        (right (i + k), right (i + k + 1)) = (w (j + k), w (j + k + 1)) := by
      simp [right, show ¬ i + k < i by omega, Nat.add_assoc]
    have hl : (∑ k ∈ Finset.range p, g (w (i + k), w (i + k + 1))) = 0 := by
      by_contra h
      apply Nat.not_lt_of_ge (Nat.find_min' hex (m := p) ⟨left, ?_⟩) (by omega)
      refine ⟨by simp [left, hj, he], ?_, ?_⟩
      · intro k hk
        rw [hleft k hk]
        exact hwE _ (by omega)
      · exact h
    have hr : (∑ k ∈ Finset.range (i + q), g (right k, right (k + 1))) = 0 := by
      by_contra h
      apply Nat.not_lt_of_ge (Nat.find_min' hex (m := i + q) ⟨right, ?_⟩) (by omega)
      refine ⟨?_, ?_, h⟩
      · have hiq : ¬ i + q < i := by omega
        simp only [right, ite_eq_right hiq, Nat.add_sub_cancel_left, hn', hw₀, Nat.zero_sub]
        split_ifs with hi
        · rfl
        · have hi' : i = 0 := by omega
          rw [add_zero, ← he, hi']
      · intro k hk
        by_cases hki : k < i
        · rw [hright₀ k hki]
          exact hwE _ (by omega)
        · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hki)
          rw [hright₁]
          exact hwE _ (by omega)
    apply hwg
    rw [← hn', Finset.sum_range_add, ← hj, Finset.sum_range_add, hj]
    rw [hl, add_zero]
    rwa [Finset.sum_range_add, Finset.sum_congr rfl (fun k hk =>
      congrArg g (hright₀ k (Finset.mem_range.mp hk))), Finset.sum_congr rfl
      (fun k _ => congrArg g (hright₁ k))] at hr
  intro i hi j hj he
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (distinct i j hlt hj he)
  · rfl
  · exact False.elim (distinct j i hgt hi he.symm)


private def unitGridEdge (h : ℝ) (p : Vertex) (vertical : Bool) : ℂ × ℂ :=
  (point h p, point h (if vertical then (p.1, p.2 + 1) else (p.1 + 1, p.2)))

private theorem grid_edge_form (he : e ∈ edges h S) :
    ∃ p b, e = unitGridEdge h p b ∨ e = (unitGridEdge h p b).swap := by
  classical
  obtain ⟨⟨p, i⟩, _, rfl⟩ := Finset.mem_image.mp he
  fin_cases i
  · exact ⟨p, false, Or.inl rfl⟩
  · exact ⟨(p.1 + 1, p.2), true, Or.inl rfl⟩
  · exact ⟨(p.1, p.2 + 1), false, Or.inr rfl⟩
  · exact ⟨p, true, Or.inr rfl⟩

private theorem grid_edge_norm (hh : 0 < h) (he : e ∈ edges h S) :
    ‖e.2 - e.1‖ = h := by
  obtain ⟨p, b, he | he⟩ := grid_edge_form he <;>
    rcases b with _ | _ <;> rw [he] <;>
    simp [unitGridEdge, point, Complex.norm_def, Complex.normSq] <;>
    ring_nf <;> simp [Real.sqrt_sq, hh.le]

private theorem grid_edge_source (he : e ∈ edges h S) : ∃ p, e.1 = point h p := by
  obtain ⟨p, b, he | he⟩ := grid_edge_form he
  · exact ⟨p, congrArg Prod.fst he⟩
  · exact ⟨_, congrArg Prod.fst he⟩

private theorem grid_affine_coords (hh : 0 < h) (p : Vertex) (b : Bool) (u : ℝ) :
    let e := unitGridEdge h p b
    let z := AffineMap.lineMap e.1 e.2 u
    z.re / h = (p.1 : ℝ) + (if b then 0 else u) ∧
    z.im / h = (p.2 : ℝ) + (if b then u else 0) := by
  cases b <;> dsimp [unitGridEdge, point] <;>
    simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Int.cast_add, Int.cast_one] <;>
    constructor <;> apply (div_eq_iff hh.ne').mpr <;> ring

private theorem grid_affine_not_vertex (hh : 0 < h) (he : e ∈ edges h S) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (p : Vertex) :
    AffineMap.lineMap e.1 e.2 u ≠ point h p := by
  have not_int (x y : ℤ) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      (x : ℝ) + v ≠ y := by
    intro he
    have hf := Int.floor_eq_on_Ico x _ (show (x : ℝ) + v ∈ Ico (x : ℝ) (x + 1) from
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    rw [he, Int.floor_intCast] at hf
    rw [hf] at he
    linarith [hv.1]
  have auxiliary (q : Vertex) (b : Bool) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      AffineMap.lineMap (unitGridEdge h q b).1 (unitGridEdge h q b).2 v ≠ point h p := by
    have hc := grid_affine_coords hh q b v
    intro he
    dsimp only at hc
    rw [he] at hc
    have hx : (point h p).re / h = p.1 := by
      apply (div_eq_iff hh.ne').mpr
      simp only [point]
      ring
    have hy : (point h p).im / h = p.2 := by
      apply (div_eq_iff hh.ne').mpr
      simp only [point]
      ring
    cases b
    · exact not_int q.1 p.1 v hv (hc.1.symm.trans hx)
    · exact not_int q.2 p.2 v hv (hc.2.symm.trans hy)
  obtain ⟨q, b, hq | hq⟩ := grid_edge_form he
  · rw [hq]
    exact auxiliary q b u hu
  · rw [hq]
    change AffineMap.lineMap (unitGridEdge h q b).2 (unitGridEdge h q b).1 u ≠ _
    rw [← AffineMap.lineMap_apply_one_sub]
    exact auxiliary q b (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- On the interior of a grid edge the floors of the scaled coordinates
recover the lower endpoint, and the noninteger coordinate determines the axis.
Excluding reverse pairs then identifies the directed edge. -/
private theorem grid_affine_same_edge (hh : 0 < h) {E : Finset (ℂ × ℂ)}
    (hE : E ⊆ edges h S) (hrev : ∀ e ∈ E, e.swap ∉ E)
    (he : e ∈ E) (hf : f ∈ E) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (heq : AffineMap.lineMap e.1 e.2 u = AffineMap.lineMap f.1 f.2 v) : e = f := by
  have find_unit (e : ℂ × ℂ) (he : e ∈ E) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      ∃ (p : Vertex) (b : Bool) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧
        (e = unitGridEdge h p b ∨ e = (unitGridEdge h p b).swap) ∧
        AffineMap.lineMap e.1 e.2 u =
          AffineMap.lineMap (unitGridEdge h p b).1 (unitGridEdge h p b).2 r := by
    obtain ⟨p, b, hp | hp⟩ := grid_edge_form (hE he)
    · exact ⟨p, b, u, hu, Or.inl hp, by rw [hp]⟩
    · refine ⟨p, b, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, Or.inr hp, ?_⟩
      rw [hp, AffineMap.lineMap_apply_one_sub]
      rfl
  obtain ⟨p, b, r, hr, hep, hpe⟩ := find_unit e he u hu
  obtain ⟨q, d, s, hs, hfp, hqe⟩ := find_unit f hf v hv
  let z := AffineMap.lineMap e.1 e.2 u
  have h1 := grid_affine_coords hh p b r
  have h2 := grid_affine_coords hh q d s
  dsimp only at h1 h2
  rw [← hpe] at h1
  rw [← hqe, ← heq] at h2
  have floor_add (x : ℤ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y < 1) :
      ⌊(x : ℝ) + y⌋ = x :=
    Int.floor_eq_on_Ico x _ ⟨by linarith [hy.1], by linarith⟩
  have hf₀ (x : ℤ) : ⌊(x : ℝ) + 0⌋ = x := by simp
  have hpq : p = q := by
    apply Prod.ext
    · have h := congrArg Int.floor (h1.1.symm.trans h2.1)
      cases b <;> cases d <;>
        simpa only [Bool.false_eq_true, ite_false, ite_true,
          floor_add _ r ⟨hr.1.le, hr.2.le⟩ hr.2,
          floor_add _ s ⟨hs.1.le, hs.2.le⟩ hs.2, hf₀] using h
    · have h := congrArg Int.floor (h1.2.symm.trans h2.2)
      cases b <;> cases d <;>
        simpa only [Bool.false_eq_true, ite_false, ite_true,
          floor_add _ r ⟨hr.1.le, hr.2.le⟩ hr.2,
          floor_add _ s ⟨hs.1.le, hs.2.le⟩ hs.2, hf₀] using h
  subst q
  have hbd : b = d := by
    have hx := h1.1.symm.trans h2.1
    cases b <;> cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx ⊢
    · linarith [hr.1]
    · linarith [hs.1]
  subst d
  rcases hep with he' | he' <;> rcases hfp with hf' | hf'
  · exact he'.trans hf'.symm
  · exact False.elim (hrev e he (by rwa [he', ← hf']))
  · exact False.elim (hrev f hf (by rwa [hf', ← he']))
  · exact he'.trans hf'.symm


open private polygonMap polygonMap_zero polygonMap_last polygonMap_piece polygonMap_continuous
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.PolygonRepresentation

private def polygonParam (w : ℕ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  polygonMap w n ((n : ℝ) * x)

private def polygonLoop (w : ℕ → ℂ) (n : ℕ) (hw : w n = w 0) : C(ParameterCircle, ℂ) := by
  let F := polygonParam w n
  have he : F 0 = F 1 := by
    simpa [F, polygonParam, polygonMap_zero, polygonMap_last] using hw.symm
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) := by
    apply (polygonMap_continuous w n).comp
      (continuous_const.mul continuous_id).continuousOn
    intro x hx
    exact ⟨mul_nonneg (Nat.cast_nonneg n) hx.1, by
      simpa using mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)⟩
  exact ⟨AddCircle.liftIco 1 0 F, AddCircle.liftIco_zero_continuous he hc⟩

private theorem polygonLoop_apply (hw : w n = w 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lift (polygonLoop w n hw) x = polygonParam w n x := by
  by_cases h : x < 1
  · exact AddCircle.liftIco_zero_coe_apply (f := polygonParam w n) ⟨hx.1, h⟩
  · have hx₁ : x = 1 := le_antisymm hx.2 (le_of_not_gt h)
    subst x
    have heq : ((1 : ℝ) : ParameterCircle) = ((0 : ℝ) : ParameterCircle) := by
      rw [AddCircle.coe_period, AddCircle.coe_zero]
    have he : lift (polygonLoop w n hw) 1 = polygonParam w n 0 := by
      change polygonLoop w n hw ((1 : ℝ) : ParameterCircle) = _
      rw [heq]
      exact AddCircle.liftIco_zero_coe_apply (f := polygonParam w n)
        (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
    rw [he]
    simpa [polygonParam, polygonMap_zero, polygonMap_last] using hw.symm

private def polygonEdgeParam (w : ℕ → ℂ) (n i : ℕ) (x : ℝ) : ℂ :=
  AffineMap.lineMap (w i) (w (i + 1)) ((n : ℝ) * x - i)

private theorem polygonLoop_on_edge {n i : ℕ} (hw : w n = w 0) (hi : i < n)
    (hx : (n : ℝ) * x ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    lift (polygonLoop w n hw) x = polygonEdgeParam w n i x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [polygonLoop_apply hw ⟨?_, ?_⟩]
  · exact polygonMap_piece w n i hi hx
  · exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg i).trans hx.1) hn
  · have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact (mul_le_mul_iff_right₀ hn).mp ((hx.2.trans hin).trans_eq (mul_one _).symm)

private theorem polygonParameterCell {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ i < n, (n : ℝ) * x ∈ Ico (i : ℝ) ((i : ℝ) + 1) := by
  let y := (n : ℝ) * x
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hx.1
  have hyn : y < n := by
    simpa [y] using mul_lt_mul_of_pos_left hx.2 (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  let i := ⌊y⌋₊
  have hlow : (i : ℝ) ≤ y := Nat.floor_le hy
  have hhigh : y < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨i, by exact_mod_cast (hlow.trans_lt hyn), hlow, hhigh⟩

private theorem gridPolygon_injective {E : Finset (ℂ × ℂ)} (hh : 0 < h)
    (hE : E ⊆ edges h S) (hrev : ∀ e ∈ E, e.swap ∉ E) (hn : 0 < n) (hw : w n = w 0)
    (hstep : ∀ i < n, (w i, w (i + 1)) ∈ E) (hinj : InjOn w (Iio n)) :
    Function.Injective (polygonLoop w n hw) := by
  intro x y hxy
  obtain ⟨r, hr, hx⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨s, hs, hy⟩ := AddCircle.eq_coe_Ico y
  rw [← hx, ← hy] at hxy ⊢
  obtain ⟨i, hi, hir⟩ := polygonParameterCell hn hr
  obtain ⟨j, hj, hjs⟩ := polygonParameterCell hn hs
  change lift (polygonLoop w n hw) r = lift (polygonLoop w n hw) s at hxy
  rw [polygonLoop_on_edge hw hi ⟨hir.1, hir.2.le⟩,
    polygonLoop_on_edge hw hj ⟨hjs.1, hjs.2.le⟩] at hxy
  let u : ℝ := (n : ℝ) * r - i
  let v : ℝ := (n : ℝ) * s - j
  have hu : u ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hir.1, by linarith [hir.2]⟩
  have hv : v ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hjs.1, by linarith [hjs.2]⟩
  change AffineMap.lineMap (w i) (w (i + 1)) u =
    AffineMap.lineMap (w j) (w (j + 1)) v at hxy
  have he (i : ℕ) (hi : i < n) : w i ≠ w (i + 1) := by
    intro he
    have hn := grid_edge_norm hh (hE (hstep i hi))
    change ‖w (i + 1) - w i‖ = h at hn
    rw [he, sub_self, norm_zero] at hn
    exact hh.ne' hn.symm
  have hindices : i = j := by
    rcases hu.1.eq_or_lt with hzu | hpu <;> rcases hv.1.eq_or_lt with hzv | hpv
    · apply hinj hi hj
      simpa only [← hzu, ← hzv, AffineMap.lineMap_apply_zero] using hxy
    · obtain ⟨p, hp⟩ := grid_edge_source (hE (hstep i hi))
      have hh := grid_affine_not_vertex hh (hE (hstep j hj)) ⟨hpv, hv.2⟩ p
      exact False.elim (hh ((by simpa only [← hzu, AffineMap.lineMap_apply_zero] using hxy.symm : _ = w i).trans hp))
    · obtain ⟨p, hp⟩ := grid_edge_source (hE (hstep j hj))
      have hh := grid_affine_not_vertex hh (hE (hstep i hi)) ⟨hpu, hu.2⟩ p
      exact False.elim (hh ((by simpa only [← hzv, AffineMap.lineMap_apply_zero] using hxy : _ = w j).trans hp))
    · exact hinj hi hj (congrArg Prod.fst
        (grid_affine_same_edge hh hE hrev (hstep i hi) (hstep j hj)
          ⟨hpu, hu.2⟩ ⟨hpv, hv.2⟩ hxy))
  subst j
  have huv : u = v := AffineMap.lineMap_injective ℝ (he i hi) hxy
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrs : r = s := mul_left_cancel₀ hnreal (sub_left_injective huv)
  rw [hrs]


private def polygonJoins (n : ℕ) : Finset ParameterCircle :=
  (Finset.range n).image (fun i : ℕ => (((i : ℝ) / (n : ℝ) : ℝ) : ParameterCircle))

private theorem polygonEdgeParam_deriv (n i : ℕ) (w : ℕ → ℂ) (b t : ℝ) :
    HasDerivAt (fun x => polygonEdgeParam w n i (x + b))
      ((n : ℝ) • (w (i + 1) - w i)) t := by
  have ha := (((hasDerivAt_id t).add_const b).const_mul (n : ℝ)).sub_const (i : ℝ)
  simpa [polygonEdgeParam, AffineMap.lineMap_apply_module'] using
    (ha.smul_const (w (i + 1) - w i)).add_const (w i)

private theorem polygonEdgeParam_smooth (n i : ℕ) (w : ℕ → ℂ) (b : ℝ) :
    ContDiff ℝ ∞ (fun x => polygonEdgeParam w n i (x + b)) := by
  simp only [polygonEdgeParam, AffineMap.lineMap_apply_module']
  fun_prop

private theorem polygon_shift (hw : w n = w 0) (t r : ℝ)
    (he : (r : ParameterCircle) = (t : ParameterCircle)) (x : ℝ) (j : ℤ) :
    lift (polygonLoop w n hw) x = lift (polygonLoop w n hw) (x + (r - t + (j : ℝ))) := by
  unfold lift
  congr 1
  rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_sub, he, sub_self, zero_add]
  have hj : ((j : ℝ) : ParameterCircle) = 0 := by
    change D13Unified.Ch15.CircleLift.quotientMap (j : ℝ) =
      D13Unified.Ch15.CircleLift.quotientMap 0
    exact (D13Unified.Ch21.IndexProperties.circle_parameter_eq _ _).mpr ⟨j, by simp⟩
  rw [hj, add_zero]

private theorem polygon_smooth_at {n : ℕ} (hn : 0 < n) (hw : w n = w 0) (t : ℝ)
    (ht : (t : ParameterCircle) ∉ polygonJoins n) :
    ContDiffAt ℝ ∞ (lift (polygonLoop w n hw)) t := by
  obtain ⟨r, hr, he⟩ := AddCircle.eq_coe_Ico (t : ParameterCircle)
  obtain ⟨i, hi, hir⟩ := polygonParameterCell hn hr
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hir' : (i : ℝ) < (n : ℝ) * r := by
    refine hir.1.lt_of_ne (fun heq => ht ?_)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    have hr' : (i : ℝ) / n = r := (div_eq_iff hnR.ne').mpr
      (heq.trans (mul_comm _ _))
    rw [hr', he]
  let b := r - t
  have ha : Continuous (fun x : ℝ => (n : ℝ) * (x + b)) := by fun_prop
  have hnh : ∀ᶠ x : ℝ in 𝓝 t, (n : ℝ) * (x + b) ∈ Ioo (i : ℝ) ((i : ℝ) + 1) :=
    ha.continuousAt (isOpen_Ioo.mem_nhds (show (n : ℝ) * (t + b) ∈ Ioo (i : ℝ) ((i : ℝ) + 1) by
      simpa [b, show t + (r - t) = r by ring] using And.intro hir' hir.2))
  refine (polygonEdgeParam_smooth n i w b).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hnh] with x hx
  calc
    lift (polygonLoop w n hw) x = lift (polygonLoop w n hw) (x + b) := by
      simpa [b] using polygon_shift hw t r he x 0
    _ = polygonEdgeParam w n i (x + b) := polygonLoop_on_edge hw hi ⟨hx.1.le, hx.2.le⟩

private theorem grid_slopes_nonopposite {w : ℕ → ℂ} {n : ℕ} (hn : 0 < n) (hh : 0 < h)
    (hE : E ⊆ edges h S) (hrev : ∀ e ∈ E, e.swap ∉ E)
    (hstep : ∀ i < n, (w i, w (i + 1)) ∈ E)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (hjoin : i = j ∨ w (i + 1) = w j) :
    let d := (n : ℝ) • (w (i + 1) - w i)
    let e := (n : ℝ) • (w (j + 1) - w j)
    d ≠ 0 ∧ e ≠ 0 ∧ NormedSpace.normalize d ≠ -NormedSpace.normalize e := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm (k : ℕ) (hk : k < n) : ‖w (k + 1) - w k‖ = h :=
    grid_edge_norm hh (hE (hstep k hk))
  have hnz (k : ℕ) (hk : k < n) : w (k + 1) - w k ≠ 0 := by
    intro he
    exact hh.ne' (by simpa [he] using (hnorm k hk).symm)
  refine ⟨smul_ne_zero hnR.ne' (hnz i hi), smul_ne_zero hnR.ne' (hnz j hj), ?_⟩
  rw [NormedSpace.normalize_smul_of_pos hnR, NormedSpace.normalize_smul_of_pos hnR]
  intro he
  have he' := congrArg (fun z : ℂ => h • z) he
  simp only [smul_neg] at he'
  rw [← hnorm i hi, NormedSpace.norm_smul_normalize, hnorm i hi, ← hnorm j hj,
    NormedSpace.norm_smul_normalize] at he'
  rcases hjoin with rfl | hjoin
  · exact hnz i hi (by linear_combination (1 / 2 : ℂ) * he')
  · have hback : w i = w (j + 1) := by linear_combination -he' + hjoin
    have hmem : ((w i, w (i + 1)) : ℂ × ℂ).swap ∈ E := by
      change (w (i + 1), w i) ∈ E
      rw [hjoin, hback]
      exact hstep j hj
    exact hrev _ (hstep i hi) hmem

private def HasRegularJoin (c : C(ParameterCircle, ℂ)) (t : ℝ) : Prop :=
  ∃ (δ : ℝ) (l r : ℝ → ℂ), 0 < δ ∧
      ContDiffOn ℝ ∞ l (Ioo (t - δ) (t + δ)) ∧
      ContDiffOn ℝ ∞ r (Ioo (t - δ) (t + δ)) ∧
      EqOn l (lift c) (Icc (t - δ) t) ∧
      EqOn r (lift c) (Icc t (t + δ)) ∧
      deriv l t ≠ 0 ∧ deriv r t ≠ 0 ∧
      NormedSpace.normalize (deriv l t) ≠ -NormedSpace.normalize (deriv r t)

/-- At a subdivision node the adjacent affine pieces give the two smooth
extensions. At the initial node the left extension uses the final edge. -/
private theorem gridPolygon_regular {n : ℕ} (hn : 0 < n)
    (hw : w n = w 0) (hh : 0 < h) (hE : E ⊆ edges h S)
    (hrev : ∀ e ∈ E, e.swap ∉ E)
    (hstep : ∀ i < n, (w i, w (i + 1)) ∈ E) (t : ℝ) :
    HasRegularJoin (polygonLoop w n hw) t := by
  obtain ⟨r, hr, he⟩ := AddCircle.eq_coe_Ico (t : ParameterCircle)
  obtain ⟨i, hi, hir⟩ := polygonParameterCell hn hr
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let b := r - t
  have localEdge (j : ℕ) (hj : j < n) (k : ℤ) (x : ℝ)
      (hx : (n : ℝ) * (x + (b + (k : ℝ))) ∈ Icc (j : ℝ) ((j : ℝ) + 1)) :
      polygonEdgeParam w n j (x + (b + (k : ℝ))) = lift (polygonLoop w n hw) x :=
    (polygonLoop_on_edge hw hj hx).symm.trans (polygon_shift hw t r he x k).symm
  have build (il ir : ℕ) (hil : il < n) (hir : ir < n)
      (hj : il = ir ∨ w (il + 1) = w ir) (δ : ℝ) (hδ : 0 < δ) (k : ℤ)
      (hl : ∀ x ∈ Icc (t - δ) t,
        (n : ℝ) * (x + (b + (k : ℝ))) ∈ Icc (il : ℝ) ((il : ℝ) + 1))
      (hr : ∀ x ∈ Icc t (t + δ),
        (n : ℝ) * (x + b) ∈ Icc (ir : ℝ) ((ir : ℝ) + 1)) : HasRegularJoin (polygonLoop w n hw) t := by
    have hnorm := grid_slopes_nonopposite hn hh hE hrev hstep hil hir hj
    refine ⟨δ, (fun x => polygonEdgeParam w n il (x + (b + (k : ℝ)))),
      (fun x => polygonEdgeParam w n ir (x + b)), hδ,
      (polygonEdgeParam_smooth n il w _).contDiffOn, (polygonEdgeParam_smooth n ir w _).contDiffOn,
      fun x hx => localEdge il hil k x (hl x hx), ?_, ?_⟩
    · intro x hx
      simpa only [Int.cast_zero, add_zero] using localEdge ir hir 0 x (by simpa using hr x hx)
    · rw [(polygonEdgeParam_deriv n il w _ t).deriv, (polygonEdgeParam_deriv n ir w _ t).deriv]
      exact hnorm
  rcases hir.1.eq_or_lt with hnode | hinner
  · let δ := (1 : ℝ) / n
    have hδ : 0 < δ := div_pos zero_lt_one hnR
    have hnδ : (n : ℝ) * δ = 1 := mul_div_cancel₀ _ hnR.ne'
    have hright (x : ℝ) (hx : x ∈ Icc t (t + δ)) :
        (n : ℝ) * (x + b) ∈ Icc (i : ℝ) ((i : ℝ) + 1) := by
      have hl := mul_le_mul_of_nonneg_left hx.1 hnR.le
      have hu := mul_le_mul_of_nonneg_left hx.2 hnR.le
      dsimp [b]
      constructor <;> nlinarith [hnode, hnδ]
    by_cases hi₀ : i = 0
    · have hnprev : n - 1 < n := by omega
      have hsucc : n - 1 + 1 = n := by omega
      have hwjoin : w (n - 1 + 1) = w i := by rw [hsucc, hw, hi₀]
      refine build (n - 1) i hnprev hi (Or.inr hwjoin) δ hδ 1 ?_ hright
      intro x hx
      have hl := mul_le_mul_of_nonneg_left hx.1 hnR.le
      have hu := mul_le_mul_of_nonneg_left hx.2 hnR.le
      have hprev : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hsucc
      have hzero : (n : ℝ) * r = 0 := by simpa [hi₀] using hnode.symm
      dsimp [b]
      constructor <;> push_cast <;> nlinarith [hzero, hprev, hnδ]
    · have hiprev : i - 1 < n := by omega
      have hsucc : i - 1 + 1 = i := by omega
      refine build (i - 1) i hiprev hi (Or.inr (congrArg w hsucc)) δ hδ 0 ?_ hright
      intro x hx
      have hl := mul_le_mul_of_nonneg_left hx.1 hnR.le
      have hu := mul_le_mul_of_nonneg_left hx.2 hnR.le
      have hprev : ((i - 1 : ℕ) : ℝ) + 1 = i := by exact_mod_cast hsucc
      simp only [b, Int.cast_zero, add_zero]
      constructor <;> nlinarith [hnode, hprev, hnδ]
  · let δ := min ((n : ℝ) * r - i) ((i : ℝ) + 1 - (n : ℝ) * r) / n
    have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hinner) (sub_pos.mpr hir.2)) hnR
    have hnδ : (n : ℝ) * δ = min ((n : ℝ) * r - i) ((i : ℝ) + 1 - (n : ℝ) * r) :=
      mul_div_cancel₀ _ hnR.ne'
    have hlδ : (n : ℝ) * δ ≤ (n : ℝ) * r - i := hnδ.trans_le (min_le_left _ _)
    have hrδ : (n : ℝ) * δ ≤ (i : ℝ) + 1 - (n : ℝ) * r := hnδ.trans_le (min_le_right _ _)
    have hboth (x : ℝ) (hx : x ∈ Icc (t - δ) (t + δ)) :
        (n : ℝ) * (x + b) ∈ Icc (i : ℝ) ((i : ℝ) + 1) := by
      have hl := mul_le_mul_of_nonneg_left hx.1 hnR.le
      have hu := mul_le_mul_of_nonneg_left hx.2 hnR.le
      dsimp [b]
      constructor <;> nlinarith
    apply build i i hi hi (Or.inl rfl) δ hδ 0
    · intro x hx
      simpa only [Int.cast_zero, add_zero] using hboth x ⟨hx.1, by linarith [hx.2]⟩
    · exact fun x hx => hboth x ⟨by linarith [hx.1], hx.2⟩


private def gridJordanLoop {w : ℕ → ℂ} {n : ℕ} (hn : 0 < n) (hw : w n = w 0)
    (hh : 0 < h) (hE : E ⊆ edges h S)
    (hrev : ∀ e ∈ E, e.swap ∉ E) (hstep : ∀ i < n, (w i, w (i + 1)) ∈ E)
    (hinj : InjOn w (Iio n)) : RegularJordanLoop where
  curve := polygonLoop w n hw
  injective := gridPolygon_injective hh hE hrev hn hw hstep hinj
  joins := polygonJoins n
  smooth_off_joins := polygon_smooth_at hn hw
  regular_joins := gridPolygon_regular hn hw hh hE hrev hstep

private theorem polygonLoop_isPolygon {w : ℕ → ℂ} {n : ℕ} (hn : 0 < n) (hw : w n = w 0)
    (c : RegularJordanLoop) (hc : c.curve = polygonLoop w n hw) : IsPolygon c := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s (i : Fin (n + 1)) := (i.val : ℝ) / n
  refine ⟨n, hn, s, ?_, by simp [s], by simp [s, hnR.ne'], ?_⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (by exact_mod_cast (show i.val < j.val from hij)) hnR
  · intro i u hu
    have ha : (n : ℝ) * s i.castSucc = i := by
      dsimp [s]
      field_simp
    have hb : (n : ℝ) * s i.succ = (i : ℝ) + 1 := by
      simp only [s, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      field_simp
    have hh : (n : ℝ) * ((1 - u) * s i.castSucc + u * s i.succ) = (i : ℝ) + u := by
      linear_combination (1 - u) * ha + u * hb
    rw [hc, polygonLoop_on_edge hw i.isLt (by rw [hh]; constructor <;> linarith [hu.1, hu.2]),
      polygonLoop_on_edge hw i.isLt (by rw [ha]; exact ⟨le_rfl, by linarith⟩),
      polygonLoop_on_edge hw i.isLt (by rw [hb]; exact ⟨by linarith, le_rfl⟩)]
    unfold polygonEdgeParam
    rw [ha, hb, hh]
    simp [show (i : ℝ) + u - i = u by ring, AffineMap.lineMap_apply_module]

private theorem polygonLoop_period {w : ℕ → ℂ} {n : ℕ} (hn : 0 < n) (hw : w n = w 0)
    (c : RegularJordanLoop) (hc : c.curve = polygonLoop w n hw)
    (a : ℂ) (hnonzero : (∑ i ∈ Finset.range n,
      segmentIntegral (fun z => 1 / (z - a)) (w i) (w (i + 1))) ≠ 0)
    (havoid : ∀ i < n, a ∉ segment ℝ (w i) (w (i + 1))) :
    winding c.traversal a ≠ 0 := by
  obtain ⟨γ, ha, hb, hs, ht, _, htrace, hpiece, hint⟩ := exists_polygonal_path w n
  have hcγ : γ.IsClosed := by
    change γ.path.target = γ.path.source
    rw [ht, hs, hw]
  have han : a ∉ γ.trace := by
    rw [htrace]
    rintro (h | h)
    · exact havoid 0 hn ((mem_singleton_iff.mp h).symm ▸ left_mem_segment ℝ _ _)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact havoid i i.isLt hi
  have htrav : affineTraversal γ.path = c.traversal := by
    ext x
    change γ (γ.path.a + (γ.path.b - γ.path.a) * (x : ℝ)) = lift c.curve x
    rw [ha, hb, zero_add, sub_zero, hc]
    by_cases hx : (x : ℝ) < 1
    · obtain ⟨i, hi, hix⟩ := polygonParameterCell hn ⟨x.property.1, hx⟩
      rw [hpiece i hi ⟨hix.1, hix.2.le⟩, polygonLoop_on_edge hw hi ⟨hix.1, hix.2.le⟩]
      rfl
    · have hx1 : (x : ℝ) = 1 := le_antisymm x.property.2 (le_of_not_gt hx)
      rw [hx1, mul_one, polygonLoop_apply hw ⟨zero_le_one, le_rfl⟩, polygonParam, mul_one,
        polygonMap_last]
      simpa only [D12Complex.ComplexPath.target, hb] using ht
  intro hz
  have hI := winding_integral γ a hcγ han
  rw [htrav, hz, Int.cast_zero] at hI
  have hturn : Specs.YeChenExp.Winding.turn ≠ 0 :=
    D13Unified.Ch21.IndexProperties.period_ne_zero
  have hint0 := (mul_eq_zero.mp hI.symm).resolve_left (inv_ne_zero hturn)
  have hcontin : ContinuousOn (fun z : ℂ => 1 / (z - a)) γ.trace :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun he => han (he ▸ hz)))
  rw [hint _ hcontin, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => segmentIntegral (fun z => 1 / (z - a)) (w i) (w (i + 1)))] at hint0
  exact hnonzero hint0

private theorem polygonLoop_trace_subset {w : ℕ → ℂ} {n : ℕ} (hn : 0 < n) (hw : w n = w 0)
    (c : RegularJordanLoop) (hc : c.curve = polygonLoop w n hw) {U : Set ℂ}
    (hseg : ∀ i < n, segment ℝ (w i) (w (i + 1)) ⊆ U) : c.trace ⊆ U := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, hr, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨i, hi, hir⟩ := polygonParameterCell hn hr
  change lift c.curve r ∈ U
  rw [hc, polygonLoop_on_edge hw hi ⟨hir.1, hir.2.le⟩]
  exact hseg i hi (lineMap_mem_segment ℝ _ _ ⟨by linarith [hir.1], by linarith [hir.2]⟩)

theorem simplyConnected_iff_fillsPolygons :
    Specs.YeChenExp.JordanSides.simplyConnected_iff_fillsPolygons_type := by
  classical
  intro U hU
  refine ⟨fun hs c _ hc A B h => simplyConnected_fillsJordan U hU hs c hc h, ?_⟩
  intro hfill
  apply (simplyConnected_iff_sphericalComplement_connected U hU).mpr
  by_contra hdisc
  obtain ⟨a, h, S, ha, hh, hT, hnonzero⟩ :=
    grid_boundary_with_nonzero_period U hU.2.1 hdisc
  let E := (edges h S).filter (fun e => e.swap ∉ edges h S)
  let g (e : ℂ × ℂ) := segmentIntegral (fun z => 1 / (z - a)) e.1 e.2
  have hE : E ⊆ edges h S := Finset.filter_subset _ _
  have hrev (e : ℂ × ℂ) (he : e ∈ E) : e.swap ∉ E :=
    fun h => (Finset.mem_filter.mp he).2 (hE h)
  have hb := balanced_edges_cancel_reverse (edges h S) (edges_balanced hh.ne' S)
  obtain ⟨n, w, hn, ⟨hw, hstep, hwperiod⟩, hinj⟩ :=
    exists_simple_walkPeriod E g (exists_walkPeriod E g hb hnonzero)
  let c := gridJordanLoop hn hw hh hE hrev hstep hinj
  have hseg (i : ℕ) (hi : i < n) : segment ℝ (w i) (w (i + 1)) ⊆ U :=
    fun z hz => hT (mem_iUnion.mpr ⟨⟨(w i, w (i + 1)), hstep i hi⟩, hz⟩)
  have hz : winding c.traversal a ≠ 0 :=
    polygonLoop_period hn hw c rfl a hwperiod (fun i hi hz => ha (hseg i hi hz))
  have htrace : c.trace ⊆ U := polygonLoop_trace_subset hn hw c rfl hseg
  obtain ⟨A, B, hsides, _⟩ := regularJordanSeparation c
  have hA := (jordanInsideTest c A B hsides a (fun ht => ha (htrace ht))).mpr hz
  exact ha (hfill c (polygonLoop_isPolygon hn hw c rfl) htrace A B hsides hA)

end YeChenExp
