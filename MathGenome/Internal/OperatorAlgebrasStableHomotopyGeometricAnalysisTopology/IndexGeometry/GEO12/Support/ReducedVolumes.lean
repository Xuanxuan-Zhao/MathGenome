import Mathlib.Geometry.Manifold.Algebra.Structures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedVolumes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.BilinearForm

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace IndexGeometry.GEO12.ReducedVolumes
open Geometry Sobolev
variable {M : Manifold}
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

private def metricDensity (m : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity m
  positive x b := Real.sqrt_pos.mpr (Transport.Native.gramPositive m x b).det_pos
  change x b c := by
    have eq (u : Frame M x) : gram m x u = LinearMap.BilinForm.toMatrix u (m.g x) := by
      ext i j
      exact (LinearMap.BilinForm.toMatrix_apply u (m.g x) i j).symm
    have mul : (b.toMatrix c).transpose * gram m x b * b.toMatrix c = gram m x c := by
      rw [eq, eq]
      exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (m.g x)
    unfold volumeDensity
    rw [← mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm,
      ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have hd : ContMDiffWithinAt M.model 𝓘(ℝ, ℝ) ∞
        (fun y => (gram m y (b y)).det) U x := by
      simp only [Matrix.det_apply']
      exact ContMDiffWithinAt.sum fun σ _ => contMDiffWithinAt_const.mul
        (ContMDiffWithinAt.prod fun i _ => m.smooth U ho _ _ (hb (σ i)) (hb i) x hx)
    exact (Real.contDiffAt_sqrt (Transport.Native.gramPositive m x (b x)).det_pos.ne').contMDiffAt.comp_contMDiffWithinAt x hd

private lemma transition_det {a b x : M} (ha : x ∈ (chart a).source)
    (hb : x ∈ (chart b).source) :
    (tangentCoordChange M.model a b x).toLinearMap.det *
      (tangentCoordChange M.model x a x).toLinearMap.det =
      (tangentCoordChange M.model x b x).toLinearMap.det := by
  rw [← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun _ => tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, ha⟩, hb⟩

private lemma rho_transition (d : PositiveDensity M) {a b x : M}
    (ha : x ∈ (chart a).source) (hb : x ∈ (chart b).source) :
    |(tangentCoordChange M.model a b x).toLinearMap.det| * rho d b x = rho d a x := by
  have hx : x ∈ (chart x).source := mem_extChartAt_source x
  have iden : (tangentCoordChange M.model x x x).toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ => tangentCoordChange_self hx
  have ne (c : M) (hc : x ∈ (chart c).source) :
      (tangentCoordChange M.model x c x).toLinearMap.det ≠ 0 := by
    have h := transition_det hc hx
    rw [iden, LinearMap.det_id] at h
    exact right_ne_zero_of_mul (h ▸ one_ne_zero : _ ≠ (0 : ℝ))
  have h := transition_det ha hb
  have hn := left_ne_zero_of_mul (h.symm ▸ ne b hb : _ ≠ (0 : ℝ))
  unfold rho
  rw [← h, abs_mul, ← mul_div_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hn)]

private lemma target_meas (a : M) : MeasurableSet (chart a).target := by
  rw [extChartAt_target]
  exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
    M.model.isClosed_range.measurableSet

private lemma pre_meas {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    {f : A → B} {s : Set A} {t : Set B} (hf : ContinuousOn f s)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (f ⁻¹' t ∩ s) := by
  have h := (MeasurableEmbedding.subtype_coe hs).measurableSet_image'
    (hf.restrict.measurable ht)
  convert h using 1
  ext x
  simp [Set.restrict, and_comm]

private def weight (d : PositiveDensity M) (a : M) (y : X M) : ℝ≥0∞ :=
  ENNReal.ofReal (rho d a ((chart a).symm y))

private def localMeasure (d : PositiveDensity M) (a : M) : Measure M :=
  Measure.map (chart a).symm ((volume.withDensity (weight d a)).restrict (chart a).target)

private lemma local_apply (d : PositiveDensity M) (a : M) {s : Set M}
    (hs : MeasurableSet s) (ha : s ⊆ (chart a).source) :
    localMeasure d a s = ∫⁻ y in chart a '' s, weight d a y := by
  have ht := target_meas a
  have hm := pre_meas (continuousOn_extChartAt_symm a) ht hs
  unfold localMeasure
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt_symm a).aemeasurable ht) hs,
    Measure.restrict_apply' ht, withDensity_apply _ hm,
    (chart a).image_eq_target_inter_inv_preimage ha, inter_comm]

private lemma local_agree (d : PositiveDensity M) (a b : M) {s : Set M}
    (hs : MeasurableSet s) (ha : s ⊆ (chart a).source) (hb : s ⊆ (chart b).source) :
    localMeasure d a s = localMeasure d b s := by
  let F := chart b ∘ (chart a).symm
  let D := fun y => tangentCoordChange M.model a b ((chart a).symm y)
  have hm : MeasurableSet (chart a '' s) := by
    rw [(chart a).image_eq_target_inter_inv_preimage ha, inter_comm]
    exact pre_meas (continuousOn_extChartAt_symm a) (target_meas a) hs
  have hr : chart a '' s ⊆ range M.model :=
    (image_mono ha).trans ((chart a).mapsTo.image_subset.trans (extChartAt_target_subset_range a))
  have hd : ∀ y ∈ chart a '' s, HasFDerivWithinAt F (D y) (chart a '' s) y := by
    rintro _ ⟨x,hx,rfl⟩
    unfold D
    rw [(chart a).left_inv (ha hx)]
    exact (hasFDerivWithinAt_tangentCoordChange ⟨ha hx,hb hx⟩).mono hr
  have he (x) (hx : x ∈ s) : F (chart a x) = chart b x := by
    simp only [F, Function.comp_apply, (chart a).left_inv (ha hx)]
  have hi : InjOn F (chart a '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ h
    rw [he x hx, he z hz] at h
    rw [(chart b).injOn (hb hx) (hb hz) h]
  have him : F '' (chart a '' s) = chart b '' s := by
    rw [image_image]
    exact image_congr he
  rw [local_apply d a hs ha, local_apply d b hs hb, ← him,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hi]
  apply setLIntegral_congr_fun hm
  rintro _ ⟨x,hx,rfl⟩
  simp only [weight, D, he x hx, (chart a).left_inv (ha hx), (chart b).left_inv (hb hx)]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal (rho_transition d (ha hx) (hb hx)).symm

private lemma glue [Nonempty M] (d : PositiveDensity M) :
    ∃ μ : Measure M, ∀ (a : M) (s : Set M), MeasurableSet s → s ⊆ (chart a).source →
      μ s = localMeasure d a s := by
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun a : M => (chart a).source) (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  let U := fun i => (chart (f i)).source
  have hm : ∀ i, MeasurableSet (disjointed U i) :=
    MeasurableSet.disjointed (fun i => (isOpen_extChartAt_source (f i)).measurableSet)
  have hu : ⋃ i, disjointed U i = univ := by
    rw [iUnion_disjointed]
    exact univ_subset_iff.mp hf
  refine ⟨Measure.sum fun i => (localMeasure d (f i)).restrict (disjointed U i), ?_⟩
  intro a s hs ha
  have e := Measure.restrict_iUnion (μ := localMeasure d a) (disjoint_disjointed U) hm
  rw [hu, Measure.restrict_univ] at e
  rw [e, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  apply tsum_congr
  intro i
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  exact local_agree d _ _ (hs.inter (hm i)) (inter_subset_right.trans (disjointed_subset U i))
    (inter_subset_left.trans ha)

theorem densityMeasure [Nonempty M] (d : PositiveDensity M) : Nonempty (DensityMeasure d) := by
  obtain ⟨μ,hμ⟩ := glue d
  refine ⟨⟨μ, ?_⟩⟩
  intro a
  ext1 t ht
  have hs : MeasurableSet (chart a).source := (isOpen_extChartAt_source a).measurableSet
  have hp := pre_meas (continuousOn_extChartAt (I := M.model) a) hs ht
  have e : chart a '' (chart a ⁻¹' t ∩ (chart a).source) = t ∩ (chart a).target := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨hx,(chart a).map_source h⟩
    · rintro ⟨hy,h⟩
      exact ⟨(chart a).symm y, ⟨show chart a ((chart a).symm y) ∈ t by
        rwa [(chart a).right_inv h], (chart a).map_target h⟩, (chart a).right_inv h⟩
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt a).aemeasurable hs) ht,
    Measure.restrict_apply' hs, hμ a _ hp inter_subset_right,
    local_apply d a hp inter_subset_right, e, withDensity_apply _ ht, Measure.restrict_restrict ht]
  rfl

theorem existsVolume : Specs.IndexGeometry.GEO12.ReducedVolumes.existsVolume := by
  intro M hM _ m
  obtain ⟨ν⟩ := densityMeasure (metricDensity m)
  exact ⟨⟨metricDensity m, rfl, ν⟩⟩

end IndexGeometry.GEO12.ReducedVolumes
