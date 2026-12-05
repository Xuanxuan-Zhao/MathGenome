import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryVelocityCones
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Isomorphisms

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentVelocities
namespace Geo06.BoundaryVelocityCones

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open Specs.Geo06.BoundaryVelocityCones
open Specs.Geo06.TangentDerivations (CompatibleChartAt ChartChangeExtension)
open Specs.Geo06.TangentVelocities
open Specs.Geo06.TangentDifferential (differentialValue)
open Filter Set
open scoped Topology SmoothManifolds.BoundaryConeData

universe u

abbrev VelocitySign_conditional : VelocitySignType := VelocitySignValue

abbrev IsBoundaryStructure_conditional : IsBoundaryStructureType.{u} :=
  @IsBoundaryStructureValue.{u}

open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations

private theorem boundary_coordinate_zero {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M) (p : intrinsicBoundary S)
    (e : ModelChart (n + 1) .halfSpace M) (he : CompatibleChartAt S p.val e) :
    (e p.val).val (Fin.last n) = 0 := by
  obtain ⟨hp, d, hd, hpd, ⟨F, ⟨U, hU, hpU, hFU⟩, heqF⟩,
    ⟨G, ⟨V, hV, hpV, hGV⟩, heqG⟩⟩ := he
  have hedge : ChartContDiffAt (⊤ : ℕ∞) e d id p.val := ⟨U, hU, hpU, F, hFU, heqF⟩
  have hdge : ChartContDiffAt (⊤ : ℕ∞) d e id p.val := ⟨V, hV, hpV, G, hGV, heqG⟩
  have hface := Geo06.IntrinsicBoundary.modelFace_chart_independent
    (r := (⊤ : ℕ∞)) (by simp) e d p.val hp hpd hedge hdge
  exact hface.mpr ((Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S d hd p.val hpd).mp p.property)

private theorem right_derivative_nonneg {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ t, 0 ≤ f t) (h0 : f 0 = 0) (hd : HasDerivWithinAt f r (Ici 0) 0) :
    0 ≤ r := by
  have hs : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun t ht =>
    ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)),
      by simpa only [mem_singleton_iff] using ne_of_gt (mem_Ioi.mp ht)⟩
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hs))
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope_def_field, h0, sub_zero]
  exact div_nonneg (hf t) (le_of_lt ht)

private theorem left_derivative_nonpos {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ t, 0 ≤ f t) (h0 : f 0 = 0) (hd : HasDerivWithinAt f r (Iic 0) 0) :
    r ≤ 0 := by
  have hs : Iio (0 : ℝ) ⊆ Iic 0 \ {0} := fun t ht =>
    ⟨mem_Iic.mpr (le_of_lt (mem_Iio.mp ht)),
      by simpa only [mem_singleton_iff] using ne_of_lt (mem_Iio.mp ht)⟩
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hs))
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope_def_field, h0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hf t) (le_of_lt ht)

private theorem curve_velocity_sign {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M) (p : intrinsicBoundary S)
    (e : ModelChart (n + 1) .halfSpace M) (he : CompatibleChartAt S p.val e)
    (E : TangentSpace S p.val ≃ₗ[ℝ] Euclidean (n + 1)) (hE : IsChartCoordinates S p.val e E)
    (side : CurveSideValue) (c : ℝ → M) (v : TangentSpace S p.val)
    (hc : CurveRepresentsDerivationValue S p.val side c v) :
    VelocitySignValue side (E v (Fin.last n)) := by
  obtain ⟨coords, hcoords, hEval⟩ := hE
  let f : ℝ → ℝ := fun t => (e (c t)).val (Fin.last n)
  have hf (t : ℝ) : 0 ≤ f t := (e (c t)).property
  have h0 : f 0 = 0 := by
    change (e (c 0)).val (Fin.last n) = 0
    rw [hc.1.1]
    exact boundary_coordinate_zero S p e he
  have hd : HasDerivWithinAt f (E v (Fin.last n)) (curveParameterSetValue side) 0 := by
    rw [hEval]
    exact hc.2 (coords (Fin.last n)) (fun q => (e q).val (Fin.last n)) (hcoords _).symm
  cases side with
  | forward => exact right_derivative_nonneg hf h0 hd
  | backward => exact left_derivative_nonpos hf h0 hd
  | twoSided =>
    have hda := hasDerivWithinAt_univ.mp hd
    exact le_antisymm (left_derivative_nonpos hf h0 hda.hasDerivWithinAt)
      (right_derivative_nonneg hf h0 hda.hasDerivWithinAt)

private theorem exists_straight_representative
    (hStraight : straight_coordinate_curveType.{u})
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M) (p : intrinsicBoundary S)
    (e : ModelChart (n + 1) .halfSpace M) (he : CompatibleChartAt S p.val e)
    (E : TangentSpace S p.val ≃ₗ[ℝ] Euclidean (n + 1)) (hE : IsChartCoordinates S p.val e E)
    (side : CurveSideValue) (v : TangentSpace S p.val)
    (hsign : VelocitySignValue side (E v (Fin.last n))) :
    ∃ c : ℝ → M, CurveRepresentsDerivationValue S p.val side c v ∧
      (fun t => (e (c t)).val) =ᶠ[𝓝[curveParameterSetValue side] (0 : ℝ)]
        (fun t => (e p.val).val + t • E v) := by
  have hface := boundary_coordinate_zero S p e he
  have hline : ∀ᶠ t in 𝓝[curveParameterSetValue side] (0 : ℝ),
      (e p.val).val + t • E v ∈ modelSet (n + 1) .halfSpace := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 ≤ (e p.val).val (Fin.last n) + t * E v (Fin.last n)
    rw [hface, zero_add]
    cases side with
    | forward => exact mul_nonneg ht hsign
    | backward => exact mul_nonneg_of_nonpos_of_nonpos ht hsign
    | twoSided =>
      change E v (Fin.last n) = 0 at hsign
      simp [hsign]
  obtain ⟨c, hc, haffine, hd⟩ := hStraight S p.val e he side (E v) hline
  obtain ⟨coords, _, F, hcoords, hEval, _, hDirectional⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S p.val e he
  obtain ⟨xs, hxs, hE⟩ := hE
  have hEF : E v = F v := by
    funext i
    rw [hE, hEval]
    exact congrArg v.val (Subtype.ext ((hxs i).trans (hcoords i).symm))
  have ht : Tendsto c (𝓝[curveParameterSetValue side] (0 : ℝ)) (𝓝 p.val) :=
    hc.1 ▸ hc.2.1
  refine ⟨c, ⟨hc, ?_⟩, haffine⟩
  intro g f hf
  obtain ⟨G, hG⟩ := Geo06.TangentDerivations.exists_chartGermExtension S p.val e he g
  obtain ⟨⟨U, hU, hpU, hGU⟩, heq⟩ := hG
  have hdir := hDirectional (F v) g G ⟨⟨U, hU, hpU, hGU⟩, heq⟩
  rw [F.symm_apply_apply, ← hEF] at hdir
  have hD := (hGU.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hcomp := hD.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hd (by rw [hc.1])
  rw [← hdir] at hcomp
  apply hcomp.congr_of_eventuallyEq_of_mem
  · exact (Germ.coe_eq.mp (hf.trans heq.symm)).comp_tendsto ht
  · cases side <;> simp [_root_.SmoothManifolds.TangentData.curveParameterSet]

theorem boundary_curve_cones_conditional
    (hStraight : straight_coordinate_curveType.{u}) : boundary_curve_conesType.{u} := by
  intro n M _ S p e he E hE side v
  constructor
  · rintro ⟨c, hc⟩
    exact curve_velocity_sign S p e he E hE side c v hc
  · intro hv
    obtain ⟨c, hc, _⟩ := exists_straight_representative hStraight
      S p e he E hE side v hv
    exact ⟨c, hc⟩

theorem boundary_velocity_immersion_conditional
    (hStraight : straight_coordinate_curveType.{u}) :
    boundary_velocity_immersionType.{u} := by
  intro n M _ S p e he E hE side v hv hsign
  obtain ⟨c, hc, heq⟩ := exists_straight_representative hStraight
    S p e he E hE side v hsign
  let A : ℝ → Euclidean (n + 1) := fun t => (e p.val).val + t • E v
  let I := curveParameterSetValue side
  have hct : Tendsto c (𝓝[I] (0 : ℝ)) (𝓝 p.val) := hc.1.1 ▸ hc.1.2.1
  have hsrc := hct.eventually (e.open_source.mem_nhds he.1)
  have hnear : {t | c t ∈ e.source ∧ (e (c t)).val = A t} ∈ 𝓝[I] (0 : ℝ) :=
    hsrc.and heq
  obtain ⟨ε, hε, hinterval⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let J := I ∩ Ioo (-ε) ε
  have hchart (t : ℝ) (ht : t ∈ J) : c t ∈ e.source ∧ (e (c t)).val = A t := by
    apply hinterval
    refine ⟨?_, ht.1⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht.2
  have hA (t : ℝ) : HasDerivAt A (E v) t := by
    simpa [A] using ((hasDerivAt_id t).smul_const (E v)).const_add (e p.val).val
  have hAcont : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
  have hcoordsEq : EqOn (fun t => (e (c t)).val) A J := fun t ht => (hchart t ht).2
  have hcoordCont : ContinuousOn (fun t => e (c t)) J := by
    intro t ht
    apply tendsto_subtype_rng.mpr
    exact hAcont.continuousOn.congr hcoordsEq t ht
  have hcont : ContinuousOn c J := by
    refine (e.symm.continuousOn.comp hcoordCont ?_).congr ?_
    · intro t ht
      exact e.map_source (hchart t ht).1
    · intro t ht
      exact (e.left_inv (hchart t ht).1).symm
  refine ⟨c, ε, hε, hc, hcont, ?_⟩
  intro t ht
  refine ⟨(hchart t ht).1, hcoordsEq ht, (hA t).hasDerivWithinAt.congr hcoordsEq (hcoordsEq ht), ?_⟩
  intro hzero
  exact hv (E.injective (hzero.trans E.map_zero.symm))

theorem boundary_full_tangent_dimension_conditional : boundary_full_tangent_dimensionType.{u} := by
  intro n M _ S p
  exact Geo06.TangentDerivations.tangent_dimension S p.val

private theorem normal_rescaling (hCones : boundary_curve_conesType.{u})
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M) (p : intrinsicBoundary S)
    (e d : ModelChart (n + 1) .halfSpace M)
    (he : CompatibleChartAt S p.val e) (hd : CompatibleChartAt S p.val d)
    (E F : TangentSpace S p.val ≃ₗ[ℝ] Euclidean (n + 1))
    (hE : IsChartCoordinates S p.val e E) (hF : IsChartCoordinates S p.val d F) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, F v (Fin.last n) = r * E v (Fin.last n) := by
  have hzero (v : TangentSpace S p.val) : E v (Fin.last n) = 0 ↔ F v (Fin.last n) = 0 :=
    (hCones S p e he E hE .twoSided v).symm.trans (hCones S p d hd F hF .twoSided v)
  let w := E.symm (Pi.single (Fin.last n) (1 : ℝ))
  have hw : E w (Fin.last n) = 1 := by simp [w]
  have hwF : 0 ≤ F w (Fin.last n) :=
    (hCones S p d hd F hF .forward w).mp
      ((hCones S p e he E hE .forward w).mpr (show 0 ≤ E w (Fin.last n) by simp [hw]))
  have hwF' : F w (Fin.last n) ≠ 0 := fun h => one_ne_zero (hw.symm.trans ((hzero w).mpr h))
  refine ⟨F w (Fin.last n), lt_of_le_of_ne hwF hwF'.symm, ?_⟩
  intro v
  let z := v - E v (Fin.last n) • w
  have hz : E z (Fin.last n) = 0 := by simp [z, hw]
  have hzF := (hzero z).mp hz
  have hv : v = z + E v (Fin.last n) • w := (sub_add_cancel _ _).symm
  calc
    F v (Fin.last n) = F (z + E v (Fin.last n) • w) (Fin.last n) :=
      congrArg (fun a => F a (Fin.last n)) hv
    _ = F w (Fin.last n) * E v (Fin.last n) := by simp [hzF, mul_comm]

theorem boundary_transition_positive_conditional
    (hStraight : straight_coordinate_curveType.{u}) :
    boundary_transition_positiveType.{u} := by
  intro n M _ S p e d he hd H hH
  obtain ⟨xs, _, E, hxs, hEvalE, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S p.val e he
  obtain ⟨ys, _, F, hys, hEvalF, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S p.val d hd
  obtain ⟨r, hr, hrs⟩ := normal_rescaling
    (boundary_curve_cones_conditional hStraight) S p e d he hd
      E F ⟨xs, hxs, hEvalE⟩ ⟨ys, hys, hEvalF⟩
  have hj := Geo06.TangentDerivations.tangent_coordinates_change_of_compatible_charts
    S p.val e d he hd xs ys E F hxs hys hEvalE hEvalF H hH
  refine ⟨r, hr, fun v => ?_⟩
  simpa only [hj v, E.apply_symm_apply] using hrs (E.symm v)

open private chart_germ_of_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

private theorem extension_of_chartContDiffAt {n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] {p : M} {e : ModelChart n a M} {d : ModelChart n b M}
    (h : ChartContDiffAt (⊤ : ℕ∞) e d id p) : ∃ H, ChartChangeExtension p e d H := by
  obtain ⟨U, hU, hpU, H, hH, heq⟩ := h
  exact ⟨H, ⟨U, hU, hpU, hH⟩, heq⟩

private theorem inclusion_image_in_face_chart
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S))
    (hB : IsBoundaryStructureValue S B) (h : IsSmoothMap B S Subtype.val)
    (p : intrinsicBoundary S) :
    ∃ (d : ModelChart (n + 1) .halfSpace M) (F : TangentSpace S p.val ≃ₗ[ℝ] Euclidean (n + 1)),
      CompatibleChartAt S p.val d ∧ IsChartCoordinates S p.val d F ∧
      (let L := differentialValue B S Subtype.val h p
       Function.Injective L ∧ ∀ v, v ∈ LinearMap.range L ↔ F v (Fin.last n) = 0) := by
  obtain ⟨b, hb, hp⟩ := B.topologicalManifold.covers p
  rw [hB.1] at hb
  have hbFace := hb
  obtain ⟨_, d, hd, hsrc, _, hrestriction⟩ := hbFace
  have hpd : p.val ∈ d.source := by simpa only [hsrc, mem_preimage] using hp
  have hdCompat := atlasChart_compatible S p.val d hd hpd
  obtain ⟨b', hb', hp'⟩ := B.smoothStructure.property.1.1 p
  rw [hB.2] at hb'
  have hcomp := hb' b hb
  have hbCompat : CompatibleChartAt B p b := by
    refine ⟨hp, b', ?_, hp',
      extension_of_chartContDiffAt (chart_germ_of_compatible
        (Geo06.SmoothAtlases.contDiffCompatible_symm hcomp) hp hp'),
      extension_of_chartContDiffAt (chart_germ_of_compatible hcomp hp' hp)⟩
    rwa [hB.2]
  obtain ⟨xs, _, E, hxs, hEvalE, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart B p b hbCompat
  obtain ⟨ys, _, F, hys, hEvalF, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model_of_compatible_chart S p.val d hdCompat
  let L := differentialValue B S Subtype.val h p
  have hL : IsDifferential B S Subtype.val p L :=
    Geo06.TangentDifferential.differential_spec B S Subtype.val h p
  have hinclusion (w : TangentSpace B p) : F (L w) = Fin.snoc (E w) 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, hEvalF]
      have hk : Germ.ofFun ((fun q : M => (d q).val (Fin.last n)) ∘ Subtype.val) =
          (0 : SmoothGerm B p).val := by
        apply Germ.coe_eq.mpr
        filter_upwards [b.open_source.mem_nhds hp] with q hq
        have hqd : q.val ∈ d.source := by simpa only [hsrc, mem_preimage] using hq
        exact (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S d hd q.val hqd).mp q.property
      rw [hL w _ 0 _ (hys _).symm hk, map_zero]
    · rw [Fin.snoc_castSucc, hEvalF, hEvalE]
      apply hL w _ _ (fun q : M => (d q).val j.castSucc) (hys _).symm
      rw [hxs]
      apply Germ.coe_eq.mpr
      filter_upwards [b.open_source.mem_nhds hp] with q hq
      exact (hrestriction q hq j).symm
  refine ⟨d, F, hdCompat, ⟨ys, hys, hEvalF⟩, ?_, ?_⟩
  · intro v w hvw
    apply E.injective
    funext i
    change L v = L w at hvw
    simpa only [hinclusion, Fin.snoc_castSucc] using congrArg (fun x => F x i.castSucc) hvw
  · intro v
    constructor
    · rintro ⟨w, rfl⟩
      rw [hinclusion, Fin.snoc_last]
    · intro hv
      refine ⟨E.symm (Fin.init (F v)), F.injective ?_⟩
      rw [hinclusion, E.apply_symm_apply, ← hv, Fin.snoc_init_self]

private theorem inclusion_image (hCones : boundary_curve_conesType.{u})
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M)
    (B : SmoothManifold n .euclidean (intrinsicBoundary S))
    (hB : IsBoundaryStructureValue S B) (h : IsSmoothMap B S Subtype.val)
    (p : intrinsicBoundary S) (e : ModelChart (n + 1) .halfSpace M)
    (he : CompatibleChartAt S p.val e)
    (E : TangentSpace S p.val ≃ₗ[ℝ] Euclidean (n + 1)) (hE : IsChartCoordinates S p.val e E) :
    let L := differentialValue B S Subtype.val h p
    Function.Injective L ∧ ∀ v, v ∈ LinearMap.range L ↔ E v (Fin.last n) = 0 := by
  obtain ⟨d, F, hd, hF, hinj, hrange⟩ := inclusion_image_in_face_chart S B hB h p
  obtain ⟨r, hr, hscale⟩ := normal_rescaling hCones S p e d he hd E F hE hF
  refine ⟨hinj, fun v => (hrange v).trans ?_⟩
  rw [hscale v, mul_eq_zero]
  exact or_iff_right hr.ne'

theorem boundary_tangent_identification_conditional
    (hStraight : straight_coordinate_curveType.{u}) :
    boundary_tangent_identificationType.{u} := by
  intro n M _ S
  obtain ⟨B, hAtlas, hSmoothAtlas, _, h, _⟩ :=
    Geo06.IntrinsicBoundary.exists_boundary_smoothManifold S
  refine ⟨B, h, ⟨hAtlas, hSmoothAtlas⟩, ?_⟩
  exact inclusion_image (boundary_curve_cones_conditional hStraight)
    S B ⟨hAtlas, hSmoothAtlas⟩ h

theorem boundary_normal_quotient_conditional
    (hStraight : straight_coordinate_curveType.{u}) :
    boundary_normal_quotientType.{u} := by
  intro n M _ S B hB h p e he E hE
  have hCones : boundary_curve_conesType.{u} :=
    boundary_curve_cones_conditional hStraight
  let L := differentialValue B S Subtype.val h p
  let N : TangentSpace S p.val →ₗ[ℝ] ℝ := (LinearMap.proj (Fin.last n)).comp E.toLinearMap
  have hsurj : Function.Surjective N := by
    intro r
    refine ⟨E.symm (Pi.single (Fin.last n) r), ?_⟩
    simp [N]
  have hker : LinearMap.range L = LinearMap.ker N := by
    ext v
    exact (inclusion_image hCones S B hB h p e he E hE).2 v
  let Q : (TangentSpace S p.val ⧸ LinearMap.range L) ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq _ _ hker).trans (N.quotKerEquivOfSurjective hsurj)
  have hQ (v) : Q (Submodule.Quotient.mk v) = E v (Fin.last n) := by
    simp [Q, N]
  have ray_image (P : ℝ → Prop) :
      Submodule.Quotient.mk '' {v | P (E v (Fin.last n))} = {q | P (Q q)} := by
    ext q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range L) q
    constructor
    · rintro ⟨w, hw, hq⟩
      change P (Q (Submodule.Quotient.mk v))
      rw [← hq, hQ]
      exact hw
    · intro hv
      exact ⟨v, by simpa only [mem_ofPred_eq, hQ] using hv, rfl⟩
  refine ⟨Q, hQ, by simpa using Q.finrank_eq, ray_image (0 < ·), ray_image (· < 0), ?_⟩
  intro d hd F hF
  obtain ⟨r, hr, hscale⟩ := normal_rescaling hCones S p e d he hd E F hE hF
  exact ⟨r, hr, fun v => by rw [hQ, hscale]⟩

open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (chartToHalfSpace)
open Specs.Geo06.IntrinsicBoundary (faceRestrictionAtlasValue mixedIntrinsicBoundaryValue)

open private restrictedFaceChart faceChart_inclusion faceChart_projection compose_germs
  restrict_germ compatible_from_germs from MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary

private theorem faceRestrictions_compatible {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M)
    {b c : ModelChart n .euclidean (intrinsicBoundary S)}
    (hb : b ∈ faceRestrictionAtlasValue (intrinsicBoundary S) S.smoothStructure.val)
    (hc : c ∈ faceRestrictionAtlasValue (intrinsicBoundary S) S.smoothStructure.val) :
    ContDiffCompatible (⊤ : ℕ∞) b c := by
  have htransition {b c : ModelChart n .euclidean (intrinsicBoundary S)}
      (hb : b ∈ faceRestrictionAtlasValue (intrinsicBoundary S) S.smoothStructure.val)
      (hc : c ∈ faceRestrictionAtlasValue (intrinsicBoundary S) S.smoothStructure.val)
      (p : intrinsicBoundary S) (hpb : p ∈ b.source) (hpc : p ∈ c.source) :
      ChartContDiffAt (⊤ : ℕ∞) b c id p := by
    obtain ⟨_, e, he, hbe, _, hbeCoords⟩ := hb
    obtain ⟨_, d, hd, hcd, _, hcdCoords⟩ := hc
    have hpe : p.val ∈ e.source := by simpa only [hbe, mem_preimage] using hpb
    have hpd : p.val ∈ d.source := by simpa only [hcd, mem_preimage] using hpc
    have hED := restrict_germ
      (chart_germ_of_compatible (S.smoothStructure.property.1.2 e he d hd) hpe hpd)
    exact compose_germs
      (compose_germs (faceChart_inclusion
        (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S e he) hbe hbeCoords hpb) hED)
      (faceChart_projection hcdCoords hpc)
  exact compatible_from_germs Geo06.ManifoldMaps.chartContDiffAt_iff_modelExtension
    (htransition hb hc) (htransition hc hb)

theorem mixed_atlas_boundary_model_conditional : mixed_atlas_boundary_modelType.{u} := by
  intro n M _ _ _ A hA
  obtain ⟨T, hT, hTs, hModel⟩ := Geo06.SmoothAtlases.exists_modelChange (n + 1)
  let C := chartToHalfSpace T '' A
  have hC : IsContDiffAtlas (⊤ : ℕ∞) C :=
    (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hT (hTs ⊤) A).mp hA
  let S : SmoothManifold (n + 1) .halfSpace M :=
    ⟨⟨inferInstance, inferInstance, C, hC.1⟩,
      ⟨maximalExtension (⊤ : ℕ∞) C, Geo06.SmoothAtlases.maximalExtension_isMaximal hC⟩⟩
  have hsub {c : MixedModelChartValue (n + 1) M} (hc : c ∈ A) :
      chartToHalfSpace T c ∈ S.smoothStructure.val :=
    Geo06.SmoothAtlases.subset_maximalExtension hC (mem_image_of_mem _ hc)
  have hP : intrinsicBoundary S = mixedIntrinsicBoundaryValue A := by
    apply Set.ext
    intro p
    obtain ⟨⟨kind, e⟩, he, hp⟩ := hA.1 p
    have hmixed := Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart
      (r := (⊤ : ℕ∞)) (by simp) hA ⟨kind, e⟩ he p hp
    cases kind with
    | halfSpace =>
      have heS : e ∈ S.smoothStructure.val := hsub (c := ⟨.halfSpace, e⟩) he
      exact (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S e heS p hp).trans hmixed.symm
    | euclidean =>
      let c := chartToHalfSpace T (⟨.euclidean, e⟩ : MixedModelChartValue (n + 1) M)
      have hcS : c ∈ S.smoothStructure.val := hsub (c := ⟨.euclidean, e⟩) he
      have hc : p ∈ c.source := (Geo06.SmoothAtlases.chartToHalfSpace_euclidean T hT e).1.symm ▸ hp
      constructor
      · intro hboundary
        have hz := (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hcS p hc).mp hboundary
        have hposMem : T (e p) ∈ T.target := T.map_source (by simp [hT])
        have hpos : 0 < (T (e p)).val (Fin.last n) := by
          change T.target = {y | 0 < y.val (Fin.last n)} ∧ _ at hModel
          rw [hModel.1] at hposMem
          exact hposMem
        exact ((ne_of_gt hpos) hz).elim
      · intro hboundary
        exact ((hmixed.mp hboundary) : False).elim
  refine ⟨T, S, hT, hTs ⊤, rfl, hP, ?_, ?_⟩
  · intro c hc p hp
    exact Geo06.TangentDerivations.chartToHalfSpace_compatible S T hT (hTs ⊤) c (hsub hc) p hp
  let P := intrinsicBoundary S
  let D : Set (ModelChart (n + 1) .halfSpace M) :=
    {c | (⟨.halfSpace, c⟩ : MixedModelChartValue (n + 1) M) ∈ A}
  let F := faceRestrictionAtlasValue P D
  let G := faceRestrictionAtlasValue P S.smoothStructure.val
  have hFG : F ⊆ G := by
    rintro b ⟨hne, e, he, hsource, htarget, hcoords⟩
    exact ⟨hne, e, hsub (c := ⟨.halfSpace, e⟩) he, hsource, htarget, hcoords⟩
  have hF : IsContDiffAtlas (⊤ : ℕ∞) F := by
    refine ⟨?_, fun b hb c hc => faceRestrictions_compatible S (hFG hb) (hFG hc)⟩
    intro p
    have hp : p.val ∈ mixedIntrinsicBoundaryValue A := hP ▸ p.property
    obtain ⟨⟨kind, e⟩, he, hpe, hface⟩ := hp
    cases kind with
    | euclidean => exact hface.elim
    | halfSpace =>
      have hne : (Subtype.val ⁻¹' e.source : Set P).Nonempty := ⟨p, hpe⟩
      let b := restrictedFaceChart e
        (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S e (hsub (c := ⟨.halfSpace, e⟩) he)) hne
      exact ⟨b, ⟨hne, e, he, rfl, rfl, fun _ _ _ => rfl⟩, hpe⟩
  have hG : G ⊆ maximalExtension (⊤ : ℕ∞) F := fun b hb c hc =>
    faceRestrictions_compatible S hb (hFG hc)
  change maximalExtension (⊤ : ℕ∞) F = maximalExtension (⊤ : ℕ∞) G
  exact (Geo06.SmoothAtlases.atlas_subset_maximalExtension
    (Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas hF) hG).antisymm
    (fun c hc d hd => hc d (hFG hd))

end Geo06.BoundaryVelocityCones

universe v8_closure_6461790cad7e963a_u0
def _root_.«Geo06».«BoundaryVelocityCones».«IsBoundaryStructure» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«IsBoundaryStructureType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«IsBoundaryStructure_conditional».{v8_closure_6461790cad7e963a_u0}
def _root_.«Geo06».«BoundaryVelocityCones».«VelocitySign» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«VelocitySignType» :=
  @_root_.«Geo06».«BoundaryVelocityCones».«VelocitySign_conditional»
theorem _root_.«Geo06».«BoundaryVelocityCones».«boundary_curve_cones» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«boundary_curve_conesType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«boundary_curve_cones_conditional».{v8_closure_6461790cad7e963a_u0} (@_root_.«Geo06».«TangentVelocities».«straight_coordinate_curve».{v8_closure_6461790cad7e963a_u0})
theorem _root_.«Geo06».«BoundaryVelocityCones».«boundary_full_tangent_dimension» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«boundary_full_tangent_dimensionType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«boundary_full_tangent_dimension_conditional».{v8_closure_6461790cad7e963a_u0}
theorem _root_.«Geo06».«BoundaryVelocityCones».«boundary_normal_quotient» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«boundary_normal_quotientType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«boundary_normal_quotient_conditional».{v8_closure_6461790cad7e963a_u0} (@_root_.«Geo06».«TangentVelocities».«straight_coordinate_curve».{v8_closure_6461790cad7e963a_u0})
theorem _root_.«Geo06».«BoundaryVelocityCones».«boundary_tangent_identification» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«boundary_tangent_identificationType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«boundary_tangent_identification_conditional».{v8_closure_6461790cad7e963a_u0} (@_root_.«Geo06».«TangentVelocities».«straight_coordinate_curve».{v8_closure_6461790cad7e963a_u0})
theorem _root_.«Geo06».«BoundaryVelocityCones».«boundary_transition_positive» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«boundary_transition_positiveType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«boundary_transition_positive_conditional».{v8_closure_6461790cad7e963a_u0} (@_root_.«Geo06».«TangentVelocities».«straight_coordinate_curve».{v8_closure_6461790cad7e963a_u0})
theorem _root_.«Geo06».«BoundaryVelocityCones».«boundary_velocity_immersion» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«boundary_velocity_immersionType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«boundary_velocity_immersion_conditional».{v8_closure_6461790cad7e963a_u0} (@_root_.«Geo06».«TangentVelocities».«straight_coordinate_curve».{v8_closure_6461790cad7e963a_u0})
theorem _root_.«Geo06».«BoundaryVelocityCones».«mixed_atlas_boundary_model» : _root_.«Specs».«Geo06».«BoundaryVelocityCones».«mixed_atlas_boundary_modelType».{v8_closure_6461790cad7e963a_u0} :=
  @_root_.«Geo06».«BoundaryVelocityCones».«mixed_atlas_boundary_model_conditional».{v8_closure_6461790cad7e963a_u0}
