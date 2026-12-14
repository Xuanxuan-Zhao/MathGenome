import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitTangent
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutCriterion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

/-! Local topological properties of unit tangent vectors. -/

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.TangentBundleData
open P202.MetricData P202.GeodesicData P202.CutTimeData
open P202.Geometry P202.Geometry.SmoothMetrics
open Set Filter Topology
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem tangentNorm_pos {g : RiemannianMetric S} {p : M}
    {v : TangentSpace S p} (hv : v ≠ 0) : 0 < tangentNorm g p v :=
  lt_of_le_of_ne (tangentNorm_nonneg g p v) (Ne.symm ((tangentNorm_eq_zero_iff g p v).not.mpr hv))

private theorem normalized_norm {g : RiemannianMetric S} {p : M}
    {v : TangentSpace S p} (hv : 0 < tangentNorm g p v) :
    tangentNorm g p ((tangentNorm g p v)⁻¹ • v) = 1 := by
  rw [tangentNorm_smul, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']

theorem unitDirection_nonempty (hn : 0 < n) (g : RiemannianMetric S) (p : M) :
    Nonempty (UnitDirection g p) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let E := (tangentStructure S).fiberCoordinates.equiv e he p hp
  let v := E.symm (1 : Euclidean n)
  have hv : v ≠ 0 := by
    intro hv
    have h : (1 : Euclidean n) = 0 := E.symm.injective (hv.trans E.symm.map_zero.symm)
    have h' : (1 : ℝ) = 0 := congrFun h ⟨0, hn⟩
    exact one_ne_zero h'
  exact ⟨⟨_, normalized_norm (tangentNorm_pos hv)⟩⟩

theorem unitDirection_compact (g : RiemannianMetric S) (p : M)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) :
    letI := unitDirectionTopology g p E
    CompactSpace (UnitDirection g p) := by
  let := unitDirectionTopology g p E
  let f : UnitDirection g p → Euclidean n := fun v => E v.val
  have hf : IsInducing f := ⟨rfl⟩
  let N : Euclidean n → ℝ := fun x => tangentNorm g p (E.symm x)
  have hr : range f = {x | N x = 1} := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      simpa [f, N] using v.property
    · intro hx
      exact ⟨⟨E.symm x, hx⟩, E.apply_symm_apply x⟩
  obtain ⟨hN, hK⟩ := CutCriterion.fiber_norm_compact_coordinates g p E
  refine ⟨hf.isCompact_iff.mpr ?_⟩
  rw [image_univ, hr]
  exact (hK 1).of_isClosed_subset (isClosed_eq hN continuous_const) (fun _ hx => le_of_eq hx)

theorem unitFiberInclusion_continuous (g : RiemannianMetric S) (p : M)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) :
    letI := unitDirectionTopology g p E
    Continuous (unitFiberInclusion g p) := by
  let := unitDirectionTopology g p E
  apply continuous_induced_rng.mpr
  have hE : Continuous (fun v : UnitDirection g p => E v.val) :=
    continuous_induced_dom
  have h := (ExponentialNormalCoordinates.fiberInclusion_continuous_basis p E).comp hE
  change Continuous (fun v : UnitDirection g p => (⟨p, v.val⟩ : Phase S))
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using h

theorem unitProjection_continuous (g : RiemannianMetric S) :
    Continuous (unitProjection g) := by
  have hp : Continuous (projection S) :=
    continuous_iff_continuousAt.mpr fun w =>
      (SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) w).1
  exact hp.comp continuous_induced_dom

private theorem continuousAt_of_tangentChart
    {X : Type*} [TopologicalSpace X] {f : X → Phase S} {x : X}
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hx : (f x).1 ∈ e.source) (hnear : ∀ᶠ y in 𝓝 x, (f y).1 ∈ e.source)
    (hcoord : ContinuousAt
      (fun y => (((tangentStructure S).chart e he) (f y)).val) x) :
    ContinuousAt f x := by
  let B := tangentStructure S
  let b := B.chart e he
  have hsource (z : Phase S) : z ∈ b.source ↔ z.1 ∈ e.source := by
    rw [B.chart_source e he]
    rfl
  have hc : ContinuousAt (fun y => b (f y)) x := tendsto_subtype_rng.mpr hcoord
  have hi := (b.continuousAt_symm (b.map_source ((hsource _).mpr hx))).comp
    (f := fun y => b (f y)) hc
  exact hi.congr (hnear.mono fun y hy => b.left_inv ((hsource _).mpr hy))

private theorem phaseScaling_continuous :
    Continuous (fun tw : ℝ × Phase S => (⟨tw.2.1, tw.1 • tw.2.2⟩ : Phase S)) := by
  apply continuous_iff_continuousAt.mpr
  intro tw
  let B := tangentStructure S
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 tw.2.1
  let b := B.chart e he
  have hsource : tw.2 ∈ b.source := by
    rw [B.chart_source e he]
    exact hp
  have hnear : ∀ᶠ y : ℝ × Phase S in 𝓝 tw, y.2 ∈ b.source :=
    continuous_snd.continuousAt.eventually (b.open_source.mem_nhds hsource)
  apply continuousAt_of_tangentChart
    (f := fun y : ℝ × Phase S => (⟨y.2.1, y.1 • y.2.2⟩ : Phase S)) e he hp
  · refine hnear.mono fun y hy => ?_
    rwa [B.chart_source e he] at hy
  let coords : ℝ × Phase S → Euclidean n × Euclidean n :=
    fun y => B.productCoordinates.linearEquiv.symm (b y.2).val
  have hc : ContinuousAt coords tw :=
    B.productCoordinates.linearEquiv.symm.toContinuousLinearEquiv.continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp ((b.continuousAt hsource).comp
        continuous_snd.continuousAt))
  have hm : ContinuousAt
      (fun y : ℝ × Phase S =>
        B.productCoordinates.linearEquiv ((coords y).1, y.1 • (coords y).2)) tw :=
    B.productCoordinates.linearEquiv.toContinuousLinearEquiv.continuous.continuousAt.comp
      (hc.fst.prodMk (continuous_fst.continuousAt.smul hc.snd))
  refine hm.congr (hnear.mono fun y hy => ?_)
  have hy' : y.2.1 ∈ e.source := by rwa [B.chart_source e he] at hy
  have hcoord : coords y =
      ((e y.2.1).val, B.fiberCoordinates.equiv e he y.2.1 hy' y.2.2) := by
    change B.productCoordinates.linearEquiv.symm (b y.2).val = _
    rw [B.chart_apply e he y.2 hy']
    exact B.productCoordinates.linearEquiv.symm_apply_apply _
  change B.productCoordinates.linearEquiv ((coords y).1, y.1 • (coords y).2) =
    (b ⟨y.2.1, y.1 • y.2.2⟩).val
  rw [hcoord, B.chart_apply e he (⟨y.2.1, y.1 • y.2.2⟩ : Phase S) hy']
  simp only [map_smul]

theorem scaleUnitTangent_continuous (g : RiemannianMetric S) :
    Continuous (fun tw : ℝ × UnitTangent g => scaleUnitTangent g tw.1 tw.2) := by
  exact phaseScaling_continuous.comp
      (continuous_fst.prodMk
      ((continuous_induced_dom (f := (Subtype.val : UnitTangent g → Phase S))).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × UnitTangent g → UnitTangent g))))

theorem unitDirection_localSection (g : RiemannianMetric S) (p : M) (v : UnitDirection g p) :
    ∃ (U : Set M) (hp : p ∈ U) (s : U → UnitTangent g),
      IsOpen U ∧ Continuous s ∧ (∀ q : U, unitProjection g (s q) = q.val) ∧
        s ⟨p, hp⟩ = unitFiberInclusion g p v := by
  let B := tangentStructure S
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let a := B.fiberCoordinates.equiv e he p hp v.val
  have ha : a ≠ 0 := by
    intro h
    have hv : v.val = 0 := (B.fiberCoordinates.equiv e he p hp).injective
      (h.trans (B.fiberCoordinates.equiv e he p hp).map_zero.symm)
    have hn := v.property
    rw [hv, tangentNorm_zero] at hn
    exact zero_ne_one hn
  let w : e.source → Phase S :=
    fun q => ⟨q.val, (B.fiberCoordinates.equiv e he q.val q.property).symm a⟩
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro q
    apply continuousAt_of_tangentChart e he q.property
      (Eventually.of_forall fun y => y.property)
    have hc : ContinuousAt
        (fun y : e.source => B.productCoordinates.linearEquiv ((e y.val).val, a)) q :=
      B.productCoordinates.linearEquiv.toContinuousLinearEquiv.continuous.continuousAt.comp
        ((continuous_subtype_val.continuousAt.comp
          ((e.continuousAt q.property).comp continuous_subtype_val.continuousAt)).prodMk
          continuousAt_const)
    refine hc.congr (Eventually.of_forall fun y => ?_)
    change _ = (B.chart e he (w y)).val
    rw [B.chart_apply e he (w y) y.property]
    simp only [w, LinearEquiv.apply_symm_apply]
  let N : e.source → ℝ := fun q => tangentNorm g (w q).1 (w q).2
  have hN : Continuous N := (ConvexNormalNeighborhoods.phaseNorm_continuous g).comp hw
  have hpos (q : e.source) : 0 < N q := by
    apply tangentNorm_pos
    intro hz
    apply ha
    calc
      a = B.fiberCoordinates.equiv e he q.val q.property (w q).2 :=
        ((B.fiberCoordinates.equiv e he q.val q.property).apply_symm_apply a).symm
      _ = 0 := hz ▸ (B.fiberCoordinates.equiv e he q.val q.property).map_zero
  let s : e.source → UnitTangent g := fun q =>
    ⟨⟨q.val, (N q)⁻¹ • (w q).2⟩, normalized_norm (hpos q)⟩
  refine ⟨e.source, hp, s, e.open_source, ?_, fun _ => rfl, ?_⟩
  · apply continuous_induced_rng.mpr
    exact phaseScaling_continuous.comp ((hN.inv₀ fun q => (hpos q).ne').prodMk hw)
  · have hwp : w ⟨p, hp⟩ = (⟨p, v.val⟩ : Phase S) := by
      change (⟨p, (B.fiberCoordinates.equiv e he p hp).symm a⟩ : Phase S) = _
      rw [show a = B.fiberCoordinates.equiv e he p hp v.val from rfl,
        LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change (⟨(w ⟨p, hp⟩).1, (tangentNorm g (w ⟨p, hp⟩).1 (w ⟨p, hp⟩).2)⁻¹ •
      (w ⟨p, hp⟩).2⟩ : Phase S) = ⟨p, v.val⟩
    rw [hwp]
    change (⟨p, (tangentNorm g p v.val)⁻¹ • v.val⟩ : Phase S) = ⟨p, v.val⟩
    rw [v.property, inv_one, one_smul]

end Geo0701
