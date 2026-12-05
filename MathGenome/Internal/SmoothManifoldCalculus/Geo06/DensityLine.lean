import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityLine
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.MetricVolume

namespace Geo06.DensityLine

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.MetricVolumeData
  _root_.SmoothManifolds.DensityIntegrationData _root_.SmoothManifolds.MetricVolumeResults
  _root_.SmoothManifolds.FrameData Bundle Module Set Filter
open scoped Topology
open Specs.Geo06.DensityLine

universe u

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

def densityLine_conditional : densityLineType.{u} := densityLineValue.{u}

theorem fiber_evaluation_conditional : fiber_evaluationType.{u} := by
  intro n V _ _ b
  refine ⟨densityEvaluationEquiv b, fun _ => rfl, ?_⟩
  intro ρ
  constructor
  · intro h v
    rw [determinant_expansion b v, ρ.property]
    exact mul_nonneg (abs_nonneg _) h
  · intro h
    exact h (exteriorPower.ιMulti ℝ n b)

theorem tuple_law_conditional : tuple_lawType.{u} := by
  intro n V _ _ ρ
  constructor
  · intro v hv
    have hzero : ρ.val 0 = 0 := by
      simpa only [zero_smul, abs_zero, zero_mul] using ρ.property 0 0
    unfold tupleEvaluation
    rw [(exteriorPower.ιMulti ℝ n).map_linearDependent v hv, hzero]
  · intro b v
    unfold tupleEvaluation
    rw [wedge_basis_expansion b v, ρ.property]

private theorem transitionDet_ne_zero
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (K : FiberCoordinates S)
    (c d : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (p : ↥(c.source ∩ d.source)) :
    transitionDeterminant K c d hc hd p ≠ 0 := by
  unfold transitionDeterminant
  exact (LinearEquiv.isUnit_det' _).ne_zero

theorem density_transition_conditional : density_transitionType.{u} := by
  intro n a M _ S K c d hc hd
  dsimp only
  have hs := SmoothManifolds.OrientationResults.transitionDeterminant_smooth_on S K d c hd hc
    (c.source ∩ d.source) (c.open_source.inter d.open_source) inter_subset_right inter_subset_left
  have hne (p : ↥(c.source ∩ d.source)) :=
    transitionDet_ne_zero K d c hd hc ⟨p.val, p.property.2, p.property.1⟩
  refine ⟨fun p => (hs p).postcompOn isOpen_ne (hne p) (contDiffOn_abs (fun x hx => hx)), ?_⟩
  intro p ρ
  exact ⟨abs_pos.mpr (hne p), density_transition K c d hc hd p ρ⟩

section Bundle

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def oneCoordinate : ℝ ≃ₗ[ℝ] Euclidean 1 where
  toFun t := fun _ => t
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i => congrArg v (Subsingleton.elim 0 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def densityCoordinates (K : FiberCoordinates S) (i : TangentIndex S)
    (p : i.val.source) : DensityLine S p.val ≃ₗ[ℝ] Euclidean 1 :=
  (LinearEquiv.ofBijective (densityCoefficient K i.val i.property p)
    (densityCoefficient_bijective K i.val i.property p)).trans oneCoordinate

private def overlapFactor (K : FiberCoordinates S) (i j : TangentIndex S)
    (p : ↥(i.val.source ∩ j.val.source)) : ℝ :=
  |transitionDeterminant K j.val i.val j.property i.property ⟨p.val, p.property.2, p.property.1⟩|

private def densityPresentation (K : FiberCoordinates S) :
    SmoothManifolds.BundleOperations.CoordinatePresentation S 1 (TangentIndex S)
      (fun p => ↥(DensityLine S p)) where
  domain i := i.val.source
  isOpen_domain i := i.val.open_source
  covers p := by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
    exact ⟨⟨c, hc⟩, hp⟩
  coord i p hp := densityCoordinates K i ⟨p, hp⟩
  transition i j p := SmoothManifolds.FrameData.totalize
    (fun q => overlapFactor K i j q • ContinuousLinearMap.id ℝ (Euclidean 1)) p
  transition_eq i j p hi hj v := by
    rw [SmoothManifolds.FrameData.totalize_of_mem _ _ (show p ∈ i.val.source ∩ j.val.source from ⟨hi, hj⟩)]
    let ρ := (densityCoordinates K i ⟨p, hi⟩).symm v
    have hc := density_transition K i.val j.val i.property j.property ⟨p, hi, hj⟩ ρ
    have hv : densityCoefficient K i.val i.property ⟨p, hi⟩ ρ = v 0 :=
      congrFun ((densityCoordinates K i ⟨p, hi⟩).apply_symm_apply v) 0
    ext k
    change overlapFactor K i j ⟨p, hi, hj⟩ * v k =
      densityCoefficient K j.val j.property ⟨p, hj⟩ ρ
    rw [show k = 0 from Subsingleton.elim _ _, hc, hv]
    rfl
  smooth i j p hi hj := by
    have hs := (density_transition_conditional S K i.val j.val i.property j.property).1
    exact ((hs ⟨p, hi, hj⟩).postcomp
      (contDiff_id.smul (contDiff_const (c := ContinuousLinearMap.id ℝ (Euclidean 1))))).totalize
      (i.val.open_source.inter j.val.open_source)

private theorem smoothSection_iff (D : DensityBundle S) (K : FiberCoordinates S)
    (ρ : DensityField S) : IsSmoothSection D ρ ↔ IsSmoothDensity ρ := by
  letI := D.space.topology
  let B := D.space.bundle
  let f : M → TotalSpace (Euclidean 1) (fun p => ↥(DensityLine S p)) := fun p => ⟨p, ρ p⟩
  change IsSmoothMap S B.totalManifold f ↔ IsSmoothDensity ρ
  constructor
  · intro hf L c hc
    let i : TangentIndex S := ⟨c, hc⟩
    have hres := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) S.smoothStructure.val
      B.totalManifold.smoothStructure.val f c.source c.open_source).mp (fun p _ => hf p)
    intro p
    have hp : p.val ∈ B.baseSet i := (D.baseSet i).symm ▸ p.property
    have hvec := SmoothManifolds.Frames.sectionCoordinates_smoothAt B c.source c.open_source i
      (fun q => ρ q.val) p hp (hres p)
    have hscalar := hvec.postcomp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 => ℝ) 0).contDiff
    apply hscalar.congr
    exact Eventually.of_forall (fun q => D.coordinates L i q (ρ q.val))
  · intro h p
    obtain ⟨i, hi⟩ := B.covers p
    have hp : p ∈ i.val.source := D.baseSet i ▸ hi
    let g : i.val.source → Euclidean 1 := fun q _ =>
      densityCoefficient K i.val i.property q (ρ q.val)
    have hg : VectorSmoothAt
        (openSubsetAtlas S.smoothStructure.val i.val.source i.val.open_source) g ⟨p, hp⟩ :=
      VectorSmoothAt.pi (fun _ => h K i.val i.property ⟨p, hp⟩)
    apply SmoothManifolds.Frames.smoothAt_from_trivialization B S.smoothStructure.property.1 i hi
      (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1 p)
      (hg.totalize i.val.open_source) (fun _ => rfl)
    filter_upwards [i.val.open_source.mem_nhds hp] with y hy
    rw [SmoothManifolds.FrameData.totalize_of_mem _ y hy]
    funext k
    rw [show k = 0 from Subsingleton.elim _ _]
    exact D.coordinates K i ⟨y, hy⟩ (ρ y)

theorem exists_densityBundle_conditional : exists_densityBundleType.{u} := by
  intro n a M _ S
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  obtain ⟨V, hbase, hcoord⟩ := (densityPresentation K).exists_bundle
  letI := V.topology
  let D : DensityBundle S := {
    space := V
    baseSet := hbase
    coordinates := by
      intro L i p ρ
      have h := congrFun (hcoord i p.val p.property ρ) 0
      change _ = densityCoefficient K i.val i.property p ρ at h
      rw [h]
      have he := SmoothManifolds.TangentBundle.chartCoordinates_unique
        (K.isCoordinates i.val i.property p.val p.property)
        (L.isCoordinates i.val i.property p.val p.property)
      simp only [densityCoefficient, LinearMap.coe_mk, AddHom.coe_mk,
        SmoothManifolds.OrientationData.coordinateVector, he] }
  exact ⟨D, smoothSection_iff D K⟩

end Bundle

theorem metric_density_conditional : metric_densityType.{u} := by
  intro n a M _ S TB R g
  letI := R.space.topology
  obtain ⟨D⟩ := SmoothManifolds.BundleOperations.exists_dual R.space.bundle
  let C : CotangentBundle S := ⟨TB, R, D⟩
  let g' : Metric C := g
  obtain ⟨ρ, ⟨hρ, hs, hp, _, hcoeff⟩, _⟩ :=
    SmoothManifolds.MetricVolumeResults.density_exists_unique S C g'
  refine ⟨ρ, ⟨hρ, hs, hp, ?_⟩, ?_⟩
  · intro K c hc p
    exact ⟨metricMatrix_det_pos g' K c hc p, hcoeff K c hc p⟩
  · intro σ hσ
    exact (metricDensity_unique g' σ hσ.1).trans (metricDensity_unique g' ρ hρ).symm

theorem metric_density_zero_conditional : metric_density_zeroType.{u} := by
  intro a M _ S TB R g ρ hρ
  letI := R.space.topology
  obtain ⟨D⟩ := SmoothManifolds.BundleOperations.exists_dual R.space.bundle
  let C : CotangentBundle S := ⟨TB, R, D⟩
  let g' : Metric C := g
  have hunit (p : M) :
      (ρ p).val ((exteriorPower.zeroEquiv ℝ (TangentSpace S p)).symm 1) = 1 :=
    (hρ p _).trans (zero_norm g' p)
  refine ⟨hunit, ?_⟩
  intro K c hc p
  refine ⟨Matrix.det_isEmpty, ?_⟩
  have he : SmoothManifolds.OrientationData.coordinateVector K c hc p =
      (exteriorPower.zeroEquiv ℝ (TangentSpace S p.val)).symm 1 := by
    apply (exteriorPower.zeroEquiv ℝ (TangentSpace S p.val)).injective
    simp [SmoothManifolds.OrientationData.coordinateVector]
  change (ρ p.val).val (SmoothManifolds.OrientationData.coordinateVector K c hc p) = 1
  rw [he, hunit]

end

end Geo06.DensityLine

universe v8_closure_d9ff9e8d5c05f4dd_u0
def _root_.«Geo06».«DensityLine».«densityLine» : _root_.«Specs».«Geo06».«DensityLine».«densityLineType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«densityLine_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
theorem _root_.«Geo06».«DensityLine».«density_transition» : _root_.«Specs».«Geo06».«DensityLine».«density_transitionType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«density_transition_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
theorem _root_.«Geo06».«DensityLine».«exists_densityBundle» : _root_.«Specs».«Geo06».«DensityLine».«exists_densityBundleType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«exists_densityBundle_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
theorem _root_.«Geo06».«DensityLine».«fiber_evaluation» : _root_.«Specs».«Geo06».«DensityLine».«fiber_evaluationType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«fiber_evaluation_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
theorem _root_.«Geo06».«DensityLine».«metric_density» : _root_.«Specs».«Geo06».«DensityLine».«metric_densityType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«metric_density_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
theorem _root_.«Geo06».«DensityLine».«metric_density_zero» : _root_.«Specs».«Geo06».«DensityLine».«metric_density_zeroType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«metric_density_zero_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
theorem _root_.«Geo06».«DensityLine».«tuple_law» : _root_.«Specs».«Geo06».«DensityLine».«tuple_lawType».{v8_closure_d9ff9e8d5c05f4dd_u0} :=
  @_root_.«Geo06».«DensityLine».«tuple_law_conditional».{v8_closure_d9ff9e8d5c05f4dd_u0}
