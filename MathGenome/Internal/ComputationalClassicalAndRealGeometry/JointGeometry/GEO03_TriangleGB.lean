import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TriangleGB
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TriangleTurns
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalGaussBonnet
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DensityIntegrationData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202Specs.PlanarRegionTopology P202Specs.PlaneTurning P202Specs.LocalGaussBonnet
open P202Specs.ChartRegionStokes (chartTarget PositiveChart modelPoint)

namespace JointGeometry.Triangle

universe u
variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

private theorem chartPoint_injOn (c : ModelChart 2 .euclidean M) :
    InjOn (chartPoint c) (chartTarget c) := by
  intro x hx y hy h
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  exact congrArg Subtype.val (c.symm.injOn hx hy h)

private theorem chartPoint_continuousOn (c : ModelChart 2 .euclidean M) :
    ContinuousOn (chartPoint c) (chartTarget c) := by
  intro x hx
  exact (P202.MetricBoundaryTurning.chartPoint_continuousAt c hx).continuousWithinAt

private theorem chartImage_area [MeasurableSpace M] [BorelSpace M] (g : RiemannianMetric S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (μ : Measure M) (hfinite : ∀ B : Set M, IsCompact B → μ B < ⊤)
    (hchart : ∀ f : M → ℝ, Integrable f μ → Function.support f ⊆ c.source →
      (∫ p, f p ∂μ) = ∫ x, P202.VolumeData.chartIntegrand g f
        (tangentStructure S).fiberCoordinates c hc x)
    (B : Set Plane) (hB : IsCompact B) (hBt : B ⊆ chartTarget c) :
    (μ (chartPoint c '' B)).toReal = ∫ x in B, areaWeight g c hc x := by
  let : T2Space M := S.topologicalManifold.hausdorff
  classical
  let V := chartPoint c '' B
  have hV : IsCompact V := hB.image_of_continuousOn ((chartPoint_continuousOn c).mono hBt)
  have hVm := hV.isClosed.measurableSet
  let f : M → ℝ := V.indicator (fun _ => 1)
  have hf : Integrable f μ :=
    (integrable_indicator_iff hVm).2 (integrableOn_const (hfinite V hV).ne)
  have hs : Function.support f ⊆ c.source := by
    intro p hp
    have hpV : p ∈ V := by
      by_contra h
      exact hp (indicator_of_notMem h _)
    obtain ⟨x, hx, rfl⟩ := hpV
    exact c.map_target (hBt hx)
  have eqDensity (x : Plane) :
      P202.VolumeData.chartIntegrand g f (tangentStructure S).fiberCoordinates c hc
        (EuclideanSpace.equiv (Fin 2) ℝ x) = B.indicator (areaWeight g c hc) x := by
    have he : EuclideanSpace.equiv (Fin 2) ℝ x ∈ modelSet 2 .euclidean := mem_univ _
    unfold P202.VolumeData.chartIntegrand SmoothManifolds.LocalIntegrationData.extendModel
    rw [dite_eq_left he]
    change (if hx : modelPoint x ∈ c.target then
      f (chartPoint c x) * Real.sqrt (P202.VolumeData.gramMatrix g
        (tangentStructure S).fiberCoordinates c hc ⟨chartPoint c x, c.map_target hx⟩).det
      else 0) = _
    by_cases hx : x ∈ chartTarget c
    · have hxt : modelPoint x ∈ c.target := hx
      rw [dite_eq_left hxt]
      change f (chartPoint c x) * _ = _
      have hW : areaWeight g c hc x = _ := dite_eq_left hxt
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, hW]
        have hxV : chartPoint c x ∈ V := mem_image_of_mem _ hxB
        simp [f, hxV]
      · have hxV : chartPoint c x ∉ V := by
          rintro ⟨y, hy, heq⟩
          exact hxB ((chartPoint_injOn c (hBt hy) hx heq) ▸ hy)
        simp [f, hxV, hxB]
    · have hxt : modelPoint x ∉ c.target := hx
      rw [dite_eq_right hxt, indicator_of_notMem (fun hxB => hx (hBt hxB))]
  have hPres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  calc
    (μ V).toReal = ∫ p, f p ∂μ := by
      rw [integral_indicator_const _ hVm, smul_eq_mul, mul_one]
      rfl
    _ = ∫ y, P202.VolumeData.chartIntegrand g f (tangentStructure S).fiberCoordinates c hc y :=
      hchart f hf hs
    _ = ∫ x : Plane, B.indicator (areaWeight g c hc) x := by
      rw [← hPres.integral_comp']
      exact integral_congr_ae (Eventually.of_forall eqDensity)
    _ = ∫ x in B, areaWeight g c hc x := integral_indicator hB.isClosed.measurableSet

private theorem triangle_region_identity (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (T : CurvatureTensor S) (hT : RepresentsCurvature C T)
    (o : SmoothManifolds.OrientationData.Orientation S) (c : ModelChart 2 .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (ho : PositiveChart (P202.VolumeData.cotangentBundle S) o c hc)
    (v : Fin 3 → Plane) (hv : 0 < det (v 1 - v 0) (v 2 - v 0))
    (hD : convexHull ℝ (range v) ⊆ chartTarget c)
    (hside : ∀ (i : Fin 3) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → P202.GeodesicData.Phase S) (φ : ℝ → ℝ),
        P202.GeodesicData.IsGeodesicOn S C I.carrier γ ∧ ContDiffAt ℝ 1 φ t ∧
        deriv φ t ≠ 0 ∧ φ t ∈ I.carrier ∧
        (fun s => (γ (φ s)).1) =ᶠ[𝓝 t] (fun s => chartPoint c (side v i s))) :
    (∫ x in convexHull ℝ (range v), curvatureIntegrand g T c hc x) +
      (∑ i : Fin 3, (Real.pi - tangentRayAngle g c hc (v (finRotate 3 i))
        (v i - v (finRotate 3 i)) (v (finRotate 3 (finRotate 3 i)) - v (finRotate 3 i)))) =
      2 * Real.pi := by
  obtain ⟨R, hR, _, hcarrier, horient, A₀, hA, _, harc⟩ := triangleRegion v hv
  let i₀ : Fin R.boundaryCount := ⟨0, by omega⟩
  have hi (i : Fin R.boundaryCount) : i = i₀ := Fin.ext (by have := i.isLt; exact show i.val = 0 by omega)
  let A (i : Fin R.boundaryCount) : ArcPresentation (R.curve i) := hi i ▸ A₀
  have hRt : R.carrier ⊆ chartTarget c := hcarrier ▸ hD
  have htrace : (R.curve i₀).trace ⊆ chartTarget c := by
    intro x hx
    apply hRt
    apply frontier_subset_closure (s := R.domain)
    rw [R.boundary_eq]
    exact mem_iUnion.mpr ⟨i₀, hx⟩
  have hg := (P202.LocalGaussBonnet.localGaussBonnet S g C hC T hT o c hc ho R hRt).2
    A (fun _ => 1) horient
  have hformula := hg.2.2.2.2.2 hR
  have hzero (j : Fin A₀.count) :
      (∫ t in (0 : ℝ)..1, geodesicIntegrand g C o c hc A₀ j t) = 0 := by
    trans ∫ t in (0 : ℝ)..1, (fun _ : ℝ => (0 : ℝ)) t
    swap
    · exact intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    obtain ⟨I, γ, φ, hγ, hφ, hreg, htime, heq⟩ := hside (j.cast hA) t ht
    apply geodesicIntegrand_eq_zero g C hC o c hc htrace A₀ j t
      ⟨ht.1.le, ht.2.le⟩ I γ hγ φ hφ hreg htime
    change (fun s => (γ (φ s)).1) =ᶠ[𝓝 t] (fun s => chartPoint c (A₀.arc j s))
    rw [harc]
    exact heq
  have hgeod : geodesicIntegral g C o c hc R A (fun _ => 1) = 0 := by
    unfold geodesicIntegral
    apply Finset.sum_eq_zero
    intro i _
    have hei := hi i
    subst i
    change 1 * (∑ j, ∫ t in (0 : ℝ)..1, geodesicIntegrand g C o c hc A₀ j t) = 0
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  have hang (j : Fin A₀.count) :=
    triangleCornerAngle g o c hc ho v hv htrace A₀ hA harc j
  rw [hgeod, add_zero] at hformula
  unfold exteriorAngleSum at hformula
  rw [Finset.sum_eq_single i₀ (fun i _ h => (h (hi i)).elim) (by simp)] at hformula
  simp only [interiorAngle, one_mul, sub_sub_cancel] at hformula
  rw [← hcarrier]
  change curvatureIntegral g T c hc R + _ = _
  rw [← hformula]
  congr 1
  exact (Fintype.sum_equiv (finCongr hA) _ _ (fun j => hang j)).symm

theorem triangleGaussBonnet : Expected.triangleGaussBonnet.{u} := by
  intro M _ S g C hC T hT o c hc ho v hv D hD κ hκ hside
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : T2Space M := S.topologicalManifold.hausdorff
  let F := chartPoint c
  obtain ⟨μ, hreg, hfinite, hint, hchart⟩ :=
    P202.Geometry.RiemannianVolume.measure_chart_exists g
  obtain ⟨R, _, _, hcarrier, _⟩ := triangleRegion v hv
  have hDc : IsCompact D := by
    change IsCompact (convexHull ℝ (range v))
    rw [← hcarrier]
    exact R.compact_closure
  have hFc : IsCompact (F '' D) := hDc.image_of_continuousOn ((chartPoint_continuousOn c).mono hD)
  have hBsub : frontier D ⊆ D := by
    simpa only [hDc.isClosed.closure_eq] using (frontier_subset_closure (s := D))
  have hBc : IsCompact (frontier D) := hDc.of_isClosed_subset isClosed_frontier hBsub
  have harea := chartImage_area g c hc μ hfinite
    (hchart (tangentStructure S).fiberCoordinates c hc).2
  have hBzero : μ (F '' frontier D) = 0 := by
    have hn : volume (frontier D) = 0 := (convex_convexHull ℝ (range v)).addHaar_frontier volume
    have h := (harea (frontier D) hBc (hBsub.trans hD)).trans (setIntegral_measure_zero _ hn)
    exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right
      (hfinite _ (hBc.image_of_continuousOn ((chartPoint_continuousOn c).mono (hBsub.trans hD)))).ne
  have hsplit : interior D ∪ frontier D = D := by
    rw [← closure_eq_interior_union_frontier, hDc.isClosed.closure_eq]
  have hopen : μ (F '' interior D) = μ (F '' D) := by
    rw [← congrArg (fun B => μ (F '' B)) hsplit, image_union]
    exact le_antisymm (measure_mono subset_union_left)
      (by simpa [hBzero] using (measure_union_le (μ := μ) (F '' interior D) (F '' frontier D)))
  refine ⟨μ, hreg, hfinite, hint, hfinite _ hFc, hBzero, hopen, ?_⟩
  have hconst : (∫ x in D, curvatureIntegrand g T c hc x) = κ * (μ (F '' D)).toReal := by
    rw [harea D hDc hD, ← integral_const_mul]
    apply setIntegral_congr_fun hDc.isClosed.measurableSet
    intro x hx
    simp only [curvatureIntegrand, hκ x hx]
  rw [← hconst]
  exact triangle_region_identity g C hC T hT o c hc ho v hv hD hside

end JointGeometry.Triangle
