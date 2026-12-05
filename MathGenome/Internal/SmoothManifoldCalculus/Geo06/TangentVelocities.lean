import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentVelocities
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Basis.Basic

namespace Geo06.TangentVelocities

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData
open Specs.Geo06.TangentDerivations
open Geo06.TangentDerivations (coordinate_tangent_model_of_compatible_chart
  exists_chartGermExtension exists_chartChangeExtension_of_compatible_charts)
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
open Specs.Geo06.TangentVelocities
open Set Filter
open scoped Topology

universe u

theorem uniqueDiff_curveParameterSet : uniqueDiff_curveParameterSetType := by
  have hpos : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hneg : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp [closure_Iio]
  have hIci : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne, ne_comm]
  have hIic : Iic (0 : ℝ) \ {0} = Iio 0 := by
    ext t
    simp [lt_iff_le_and_ne]
  intro s
  refine ⟨?_, ?_⟩
  · cases s
    · exact uniqueDiffWithinAt_univ
    · exact uniqueDiffWithinAt_Ici 0
    · exact uniqueDiffWithinAt_Iic 0
  · apply NeBot.ne
    apply mem_closure_iff_nhdsWithin_neBot.mp
    cases s
    · exact closure_mono (by intro t ht; exact ⟨mem_univ _, ne_of_gt ht⟩) hpos
    · rwa [curveParameterSet, hIci]
    · rwa [curveParameterSet, hIic]

private theorem zero_mem_parameterSet (s : CurveSide) : 0 ∈ curveParameterSet s := by
  cases s <;> simp [curveParameterSet]

section Curves
variable {n : ℕ} {a b d : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold n a M} {p : M} {s : CurveSide} {c : ℝ → M}
variable {e : ModelChart n b M} {k : ModelChart n d M}

private theorem deriv_along_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hc : c 0 = p) (hcont : ContinuousWithinAt c (curveParameterSet s) 0)
    {v : Euclidean n} (hv : HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0)
    {F : Euclidean n → V} (hF : DifferentiableAt ℝ F (e p).val)
    {f : M → V} (hf : (fun y => F (e y).val) =ᶠ[𝓝 p] f) :
    HasDerivWithinAt (f ∘ c) (fderiv ℝ F (e p).val v) (curveParameterSet s) 0 := by
  have hchain := hF.hasFDerivAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hv (by rw [hc])
  have ht : Tendsto c (𝓝[curveParameterSet s] 0) (𝓝 p) := by
    simpa only [ContinuousWithinAt, hc] using hcont
  exact hchain.congr_of_eventuallyEq_of_mem (hf.symm.comp_tendsto ht) (zero_mem_parameterSet s)

private theorem differentiableAt_of_smooth_near {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : Euclidean n → V} {x : Euclidean n}
    (h : ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    DifferentiableAt ℝ F x := by
  obtain ⟨U, hU, hx, hF⟩ := h
  exact (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem curve_velocity_change : curve_velocity_changeType.{u} := by
  intro n a b d M _ S p e k s c hc F hF v hv
  exact deriv_along_curve hc.1 hc.2.1 hv (differentiableAt_of_smooth_near hF.1) hF.2

private theorem curve_has_chart_derivative (he : CompatibleChartAt S p e)
    (hc : CurveSmoothAt S p s c) :
    ∃ v, HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0 := by
  obtain ⟨_, k, hk, hpk, _, F, hF⟩ := he
  obtain ⟨U, hU, h0U, H, hH, heq⟩ := hc.2.2 k hk hpk
  have hH' := ((hH.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasDerivAt
  have hv := hH'.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq (zero_mem_parameterSet s)
  exact ⟨_, curve_velocity_change S p k e s c hc F hF _ hv⟩

private theorem coordinate_values_of_curve (hD : CurveRepresentsDerivation S p s c
    (D : TangentSpace S p)) {v : Euclidean n}
    (hv : HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0)
    (coords : Fin n → SmoothGerm S p) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (hcoords : ∀ i, (coords i).val = Germ.ofFun (fun y => (e y).val i))
    (hE : ∀ D i, E D i = D.val (coords i)) : v = E D := by
  funext i
  rw [hE]
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiff_curveParameterSet s).1
    (hasDerivWithinAt_pi.mp hv i) (hD.2 (coords i) _ (hcoords i).symm)

theorem curve_velocity_coordinates : curve_velocity_coordinatesType.{u} := by
  intro n a b M _ S p e he s c D hD coords E hcoords hE
  obtain ⟨v, hv⟩ := curve_has_chart_derivative he hD.1
  rwa [coordinate_values_of_curve hD hv coords E hcoords hE] at hv

private theorem represents_of_chart_derivative
    (he : CompatibleChartAt S p e) (hc : CurveSmoothAt S p s c)
    {D : TangentSpace S p} {v : Euclidean n}
    (hv : HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0)
    (hD : ∀ (g : SmoothGerm S p) (F : Euclidean n → ℝ),
      ChartGermExtension S p e g F → D.val g = fderiv ℝ F (e p).val v) :
    CurveRepresentsDerivation S p s c D := by
  refine ⟨hc, ?_⟩
  intro g f hf
  obtain ⟨F, hF⟩ := exists_chartGermExtension S p e he g
  rw [hD g F hF]
  exact deriv_along_curve hc.1 hc.2.1 hv (differentiableAt_of_smooth_near hF.1)
    (Germ.coe_eq.mp (hF.2.trans hf.symm))

end Curves

theorem smooth_curve_defines_derivation :
    smooth_curve_defines_derivationType.{u} := by
  intro n a M _ S p s c hc
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hcompat := atlasChart_compatible S p e he hp
  obtain ⟨coords, _, E, hcoords, hE, _, hinv⟩ := coordinate_tangent_model_of_compatible_chart S p e hcompat
  obtain ⟨v, hv⟩ := curve_has_chart_derivative hcompat hc
  refine ⟨E.symm v, represents_of_chart_derivative hcompat hc hv (hinv v), ?_⟩
  intro D hD
  exact E.injective ((coordinate_values_of_curve hD hv coords E hcoords hE).symm.trans
    (E.apply_symm_apply v).symm)

theorem curve_velocity_chart_independent : curve_velocity_chart_independentType.{u} := by
  intro n a M _ S p s t c d D A hD hA e he hp v w hv hw
  obtain ⟨coords, _, E, hcoords, hE, _, _⟩ :=
    coordinate_tangent_model_of_compatible_chart S p e (atlasChart_compatible S p e he hp)
  rw [coordinate_values_of_curve hD hv coords E hcoords hE,
    coordinate_values_of_curve hA hw coords E hcoords hE]
  exact E.injective.eq_iff

private theorem line_hasDeriv {n : ℕ} (x v : Euclidean n) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

theorem straight_coordinate_curve :
    straight_coordinate_curveType.{u} := by
  classical
  intro n a b M _ S p e he s v hline
  let L : ℝ → Euclidean n := fun t => (e p).val + t • v
  have hL0 : L 0 = (e p).val := by simp [L]
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hLs : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  let q : ℝ → ModelSpace n b := fun t =>
    if h : L t ∈ modelSet n b then ⟨L t, h⟩ else e p
  have hq0 : q 0 = e p := by
    have h : L 0 ∈ modelSet n b := hL0.symm ▸ (e p).property
    apply Subtype.ext
    simp only [q, dite_eq_left h, hL0]
  have hqval : (fun t => (q t).val) =ᶠ[𝓝[curveParameterSet s] 0] L := by
    filter_upwards [hline] with t ht
    exact congrArg Subtype.val (dite_eq_left ht)
  have hqc : ContinuousWithinAt q (curveParameterSet s) 0 := by
    apply tendsto_subtype_rng.mpr
    exact hLc.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem hqval
      (zero_mem_parameterSet s)
  let c : ℝ → M := fun t => e.symm (q t)
  have hc0 : c 0 = p := by
    change e.symm (q 0) = p
    rw [hq0, e.left_inv he.1]
  have hqt0 : q 0 ∈ e.target := hq0.symm ▸ e.map_source he.1
  have hcc : ContinuousWithinAt c (curveParameterSet s) 0 :=
    (e.symm.continuousAt hqt0).comp_continuousWithinAt hqc
  have hct : Tendsto c (𝓝[curveParameterSet s] 0) (𝓝 p) := by
    simpa only [ContinuousWithinAt, hc0] using hcc
  have hec : (fun t => (e (c t)).val) =ᶠ[𝓝[curveParameterSet s] 0] L := by
    have hqt : ∀ᶠ t in 𝓝[curveParameterSet s] 0, q t ∈ e.target :=
      (show Tendsto q _ _ from hqc).eventually (e.open_target.mem_nhds hqt0)
    filter_upwards [hqt, hqval] with t ht hval
    change (e (e.symm (q t))).val = L t
    rw [e.right_inv ht, hval]
  refine ⟨c, ⟨hc0, hcc, ?_⟩, hec,
    (line_hasDeriv _ _).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hec
      (zero_mem_parameterSet s)⟩
  intro k hk hpk
  obtain ⟨F, ⟨U, hU, hpU, hF⟩, heF⟩ :=
    exists_chartChangeExtension_of_compatible_charts S p e k he
      (atlasChart_compatible S p k hk hpk)
  refine ⟨L ⁻¹' U, hU.preimage hLc, ?_, F ∘ L,
    hF.comp hLs.contDiffOn (fun t ht => ht), ?_⟩
  · change L 0 ∈ U
    rwa [hL0]
  · exact (heF.comp_tendsto hct).symm.trans (hec.fun_comp F)

private theorem has_curve_for_admissible_line
    {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {p : M} {e : ModelChart n b M}
    (he : CompatibleChartAt S p e) {s : CurveSide} {v : Euclidean n} {D : TangentSpace S p}
    (hline : ∀ᶠ t in 𝓝[curveParameterSet s] (0 : ℝ), (e p).val + t • v ∈ modelSet n b)
    (hD : ∀ (g : SmoothGerm S p) (F : Euclidean n → ℝ),
      ChartGermExtension S p e g F → D.val g = fderiv ℝ F (e p).val v) :
    ∃ c : ℝ → M, CurveRepresentsDerivation S p s c D ∧
      (fun t => (e (c t)).val) =ᶠ[𝓝[curveParameterSet s] (0 : ℝ)]
        (fun t => (e p).val + t • v) ∧
      HasDerivWithinAt (fun t => (e (c t)).val) v (curveParameterSet s) 0 := by
  obtain ⟨c, hc, heq, hv⟩ := straight_coordinate_curve S p e he s v hline
  exact ⟨c, represents_of_chart_derivative he hc hv hD, heq, hv⟩

theorem interior_derivation_has_twoSided_curve :
    interior_derivation_has_twoSided_curveType.{u} := by
  intro n a M _ S p hp D
  obtain ⟨e, he, hpe, hint⟩ := hp
  have hcompat := atlasChart_compatible S p e he hpe
  obtain ⟨_, _, E, _, _, _, hinv⟩ := coordinate_tangent_model_of_compatible_chart S p e hcompat
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), (e p).val + t • E D ∈ modelSet n a := by
    have hc : Continuous (fun t : ℝ => (e p).val + t • E D) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : (e p).val + (0 : ℝ) • E D ∈ interior (modelSet n a) := by simpa using hint
    exact (hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds hmem)).mono
      (fun _ ht => interior_subset ht)
  obtain ⟨c, hc, heq, hv⟩ := has_curve_for_admissible_line
    hcompat (s := .twoSided) (v := E D)
    (by simpa [curveParameterSet] using hline)
    (D := D) (by simpa only [E.symm_apply_apply] using hinv (E D))
  exact ⟨e, E D, c, he, hpe, hint, hc, by simpa [curveParameterSet] using heq,
    by simpa [curveParameterSet] using hv⟩

private theorem model_line_has_side {n : ℕ} {b : ModelKind} (x : ModelSpace n b)
    (v : Euclidean n) :
    ∃ s : CurveSide, (s = .forward ∨ s = .backward) ∧
      ∀ t ∈ curveParameterSet s, x.val + t • v ∈ modelSet n b := by
  cases b with
  | euclidean => exact ⟨.forward, Or.inl rfl, fun _ _ => mem_univ _⟩
  | halfSpace =>
    cases n with
    | zero => exact ⟨.forward, Or.inl rfl, fun _ _ => mem_univ _⟩
    | succ n =>
      have hx : 0 ≤ x.val (Fin.last n) := x.property
      by_cases h : 0 ≤ v (Fin.last n)
      · refine ⟨.forward, Or.inl rfl, ?_⟩
        intro t ht
        change 0 ≤ x.val (Fin.last n) + t * v (Fin.last n)
        exact add_nonneg hx (mul_nonneg ht h)
      · refine ⟨.backward, Or.inr rfl, ?_⟩
        intro t ht
        change 0 ≤ x.val (Fin.last n) + t * v (Fin.last n)
        exact add_nonneg hx (mul_nonneg_of_nonpos_of_nonpos ht (le_of_not_ge h))

theorem ambient_and_oneSided_derivation_realization :
    ambient_and_oneSided_derivation_realizationType.{u} := by
  intro n a b M _ S p e he D
  obtain ⟨_, _, E, _, _, _, hinv⟩ := coordinate_tangent_model_of_compatible_chart S p e he
  obtain ⟨s, hs, hline⟩ := model_line_has_side (e p) (E D)
  have hD (g : SmoothGerm S p) (F : Euclidean n → ℝ) (hF : ChartGermExtension S p e g F) :
      D.val g = fderiv ℝ F (e p).val (E D) := by
    simpa only [E.symm_apply_apply] using hinv (E D) g F hF
  obtain ⟨c, hc, heq, hv⟩ := has_curve_for_admissible_line he
    (Filter.Eventually.mono self_mem_nhdsWithin hline) hD
  refine ⟨E D, s, c, hs, ?_, hc, heq, hv⟩
  intro g F hF
  rw [hD g F hF]
  exact (differentiableAt_of_smooth_near hF.1).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_hasDeriv _ _) (by simp)

theorem every_derivation_is_curve_velocity :
    every_derivation_is_curve_velocityType.{u} := by
  intro n a M _ S p D
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨v, s, c, hs, hF, hc, heq, hv⟩ :=
    ambient_and_oneSided_derivation_realization
      S p e (atlasChart_compatible S p e he hp) D
  exact ⟨s, c, hc⟩

private theorem model_line_mem_of_prod_nonneg {n : ℕ} {b : ModelKind}
    (x : ModelSpace n b) (v : Euclidean n) (t : ℝ) (h : ∀ i, 0 ≤ t * v i) :
    x.val + t • v ∈ modelSet n b := by
  cases b with
  | euclidean => exact mem_univ _
  | halfSpace =>
    cases n with
    | zero => exact mem_univ _
    | succ n =>
      change 0 ≤ x.val (Fin.last n) + t * v (Fin.last n)
      exact add_nonneg x.property (h (Fin.last n))

theorem oneSided_curve_velocities_span :
    oneSided_curve_velocities_spanType.{u} := by
  classical
  intro n a M _ S p s hs
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hcompat := atlasChart_compatible S p e he hp
  obtain ⟨_, basis, E, _, _, hbasis, hinv⟩ := coordinate_tangent_model_of_compatible_chart S p e hcompat
  let P := Submodule.span ℝ {D : TangentSpace S p | ∃ c, CurveRepresentsDerivation S p s c D}
  change P = ⊤
  suffices hb : ∀ i, basis i ∈ P by
    apply top_unique
    rw [← basis.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  have add_to_span (D : TangentSpace S p)
      (h : ∀ t ∈ curveParameterSet s, ∀ j, 0 ≤ t * E D j) : D ∈ P := by
    have hline : ∀ᶠ t in 𝓝[curveParameterSet s] (0 : ℝ), (e p).val + t • E D ∈ modelSet n a :=
      Filter.Eventually.mono self_mem_nhdsWithin (fun t ht => model_line_mem_of_prod_nonneg (e p) _ t (h t ht))
    obtain ⟨c, hc, _, _⟩ := has_curve_for_admissible_line hcompat hline
      (D := D) (by simpa only [E.symm_apply_apply] using hinv (E D))
    exact Submodule.subset_span ⟨c, hc⟩
  intro i
  have hpos (j : Fin n) : 0 ≤ E (basis i) j := by
    rw [hbasis, Pi.single_apply]
    split <;> norm_num
  rcases hs with rfl | rfl
  · exact add_to_span _ (fun _ ht j => mul_nonneg ht (hpos j))
  · have hneg : (-1 : ℝ) • basis i ∈ P := by
      refine add_to_span _ (fun t ht j => mul_nonneg_of_nonpos_of_nonpos ht ?_)
      simpa using hpos j
    simpa [smul_smul] using P.smul_mem (-1 : ℝ) hneg

abbrev CurveSide : CurveSideType := CurveSideValue
abbrev curveParameterSet : curveParameterSetType := curveParameterSetValue
abbrev CurveSmoothAt : CurveSmoothAtType.{u} := CurveSmoothAtValue
abbrev CurveRepresentsDerivation : CurveRepresentsDerivationType.{u} :=
  CurveRepresentsDerivationValue

end Geo06.TangentVelocities
