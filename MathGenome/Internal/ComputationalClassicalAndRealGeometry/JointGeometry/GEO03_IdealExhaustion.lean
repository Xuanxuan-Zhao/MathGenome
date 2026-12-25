import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_IdealExhaustion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace JointGeometry.IdealExhaustion

open Set Filter MeasureTheory
open scoped Topology
open AffineMap
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData
open P202.HyperboloidData (Spatial spatialDot)
open SpaceFormSpecs (Hyperboloid)
open KleinTriangleSpecs
open IdealExhaustionSpecs

open private norm_sq_coordinates lift_project from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein

private theorem factor_pos (n : ℕ) : 0 < factor n := by
  unfold factor
  have h : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith [div_lt_one (by positivity : 0 < (n : ℝ) + 2) |>.mpr h]

private theorem factor_lt_one (n : ℕ) : factor n < 1 := by
  unfold factor
  have h : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  linarith

private theorem factor_mono : Monotone factor := by
  intro n m hnm
  unfold factor
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem factor_tendsto : Tendsto factor atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h)

private theorem barycenter_mem (T : Triangle) : barycenter T ∈ interior (hull T) := by
  let b : AffineBasis (Fin 3) ℝ (Spatial 2) :=
    ⟨T.vertex, T.independent, T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp)⟩
  exact b.centroid_mem_interior_convexHull

private theorem closedDisk_eq :
    closedDisk = KleinSpecs.spatialCoordinates 2 ⁻¹' Metric.closedBall 0 1 := by
  ext x
  change spatialDot x x ≤ 1 ↔ _
  rw [← norm_sq_coordinates, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg (KleinSpecs.spatialCoordinates 2 x)]

private theorem openDisk_eq :
    openDisk = KleinSpecs.spatialCoordinates 2 ⁻¹' Metric.ball 0 1 := by
  ext x
  change spatialDot x x < 1 ↔ _
  rw [← norm_sq_coordinates, mem_preimage, Metric.mem_ball, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg (KleinSpecs.spatialCoordinates 2 x)]

private theorem interior_hull_subset_openDisk (T : Triangle) :
    interior (hull T) ⊆ openDisk := by
  have h : hull T ⊆ closedDisk := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      exact T.mem_closedDisk i
    · rw [closedDisk_eq]
      exact (convex_closedBall _ _).linear_preimage
        (KleinSpecs.spatialCoordinates 2).toLinearMap
  rw [openDisk_eq, ← interior_closedBall _ one_ne_zero]
  change interior (hull T) ⊆
    (KleinSpecs.spatialCoordinates 2).toHomeomorph ⁻¹' interior (Metric.closedBall 0 1)
  rw [(KleinSpecs.spatialCoordinates 2).toHomeomorph.isOpenMap.preimage_interior_eq_interior_preimage
      (KleinSpecs.spatialCoordinates 2).toHomeomorph.continuous]
  change interior (hull T) ⊆ interior (KleinSpecs.spatialCoordinates 2 ⁻¹' _)
  rw [← closedDisk_eq]
  exact interior_mono h

private theorem homothety_subset_interior (T : Triangle) (n : ℕ) :
    homothety (barycenter T) (factor n) '' hull T ⊆ interior (hull T) := by
  rintro _ ⟨x, hx, rfl⟩
  have h := (convex_convexHull ℝ (range T.vertex)).combo_interior_closure_mem_interior
    (barycenter_mem T) (subset_closure hx) (sub_pos.mpr (factor_lt_one n))
    (factor_pos n).le (sub_add_cancel 1 (factor n))
  rw [homothety_eq_lineMap, lineMap_apply_module]
  exact h

private theorem hull_eq_image (T F : Triangle) (n : ℕ)
    (hF : ∀ i, F.vertex i = contractedVertex T n i) :
    hull F = homothety (barycenter T) (factor n) '' hull T := by
  rw [hull, hull, AffineMap.image_convexHull, ← range_comp]
  exact congrArg (fun v : Fin 3 → Spatial 2 => convexHull ℝ (range v))
    (funext fun i => (hF i).trans (homothety_eq_lineMap ..).symm)

theorem finiteExhaustion : finiteExhaustionType := by
  intro T
  let c := barycenter T
  let f (n : ℕ) := homothety c (factor n)
  have hv (n : ℕ) (i : Fin 3) : f n (T.vertex i) ∈ openDisk :=
    interior_hull_subset_openDisk T (homothety_subset_interior T n
      ⟨T.vertex i, subset_convexHull ℝ _ (mem_range_self i), rfl⟩)
  let F (n : ℕ) : Triangle :=
    ⟨f n ∘ T.vertex, fun i => by
      have hi := hv n i
      unfold openDisk at hi
      exact (show spatialDot (f n (T.vertex i)) (f n (T.vertex i)) < 1 from hi).le,
      T.independent.map' (f n) (homothety_injective c (factor_pos n).ne')⟩
  have hF (n : ℕ) (i : Fin 3) : (F n).vertex i = contractedVertex T n i :=
    homothety_eq_lineMap ..
  have hHull (n : ℕ) : hull (F n) = f n '' hull T := hull_eq_image T (F n) n (hF n)
  refine ⟨F, hF, hv, ?_, ?_, ?_, factor_tendsto⟩
  · intro n
    change hull (F n) ∩ openDisk = hull (F n)
    rw [hHull]
    exact inter_eq_self_of_subset_left
      ((homothety_subset_interior T n).trans (interior_hull_subset_openDisk T))
  · intro n m hnm
    change hull (F n) ⊆ hull (F m)
    rw [hHull, hHull]
    rintro _ ⟨x, hx, rfl⟩
    let r := factor n / factor m
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (factor_pos n).le (factor_pos m).le,
        (div_le_one (factor_pos m)).mpr (factor_mono hnm)⟩
    refine ⟨homothety c r x, ?_, ?_⟩
    · rw [homothety_eq_lineMap]
      exact (convex_convexHull ℝ (range T.vertex)).lineMap_mem
        (interior_subset (barycenter_mem T)) hx hr
    · change homothety c (factor m) (homothety c r x) = homothety c (factor n) x
      rw [← homothety_mul_apply, show factor m * r = factor n by
        dsimp [r]
        field_simp [(factor_pos m).ne']]
  · simp only [hHull]
    apply Subset.antisymm (iUnion_subset (homothety_subset_interior T))
    intro x hx
    have hlim : Tendsto (fun n => homothety c (factor n)⁻¹ x) atTop (𝓝 x) := by
      simp only [homothety_apply, vsub_eq_sub, vadd_eq_add]
      convert (((factor_tendsto.inv₀ one_ne_zero).smul_const (x - c)).add_const c) using 1
      simp
    obtain ⟨n, hn⟩ := (hlim.eventually (mem_interior_iff_mem_nhds.mp hx)).exists
    refine mem_iUnion.mpr ⟨n, homothety c (factor n)⁻¹ x, hn, ?_⟩
    change homothety c (factor n) (homothety c (factor n)⁻¹ x) = x
    rw [← homothety_mul_apply, mul_inv_cancel₀ (factor_pos n).ne', homothety_one, AffineMap.id_apply]


open private chartEmbedding chartEmbedding_measurableEmbedding chartWeight
  measure_chart_local from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

/-- Transfer a Lebesgue null subset of the Klein disk through the inverse
projection and the actual Riemannian density in the spatial chart. -/
private theorem klein_preimage_null {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (hchart : P202.ModelPolarData.HasProjectionChart S)
    (s : Set (Spatial 2)) (hs : s ⊆ openDisk) (hnull : volume s = 0) :
    P202.CutNullData.volume g (project ⁻¹' s) = 0 := by
  obtain ⟨c, hc, hsource, _, hcoord⟩ := hchart
  let f : Spatial 2 → Spatial 2 := fun x => (lift x).1
  have hf : DifferentiableOn ℝ f s := by
    have hrad : ContDiff ℝ (1 : ℕ∞) (fun x : Spatial 2 => 1 - spatialDot x x) := by
      simp only [← norm_sq_coordinates]
      exact contDiff_const.sub ((contDiff_norm_sq ℝ).comp
        (KleinSpecs.spatialCoordinates 2).contDiff)
    have hp (x : Spatial 2) (hx : x ∈ s) : 0 < 1 - spatialDot x x :=
      sub_pos.mpr (hs hx)
    have hd : ContDiffOn ℝ (1 : ℕ∞) f s :=
      ((hrad.contDiffOn.sqrt (fun x hx => (hp x hx).ne')).inv
        (fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')).smul contDiffOn_id
    exact hd.differentiableOn (by simp)
  have hfnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := volume) hf hnull
  have hleft (p : Hyperboloid 2) : f (project p) = p.val.1 := by
    have h := congrArg Prod.fst (lift_project p)
    have he : KleinSpecs.project p = KleinSpecs.spatialCoordinates 2 (project p) := by
      unfold KleinSpecs.project project
      rw [map_smul]
    change (KleinSpecs.lift (KleinSpecs.project p)).1 = _ at h
    rwa [he, KleinSpecs.lift, norm_sq_coordinates,
      ContinuousLinearEquiv.symm_apply_apply] at h
  let : MeasurableSpace (Hyperboloid 2) := borel _
  let : BorelSpace (Hyperboloid 2) := ⟨rfl⟩
  let μ := P202.CutNullData.volume g
  have hμ := (P202.Geometry.RiemannianVolume.measure_representation_exists g).choose_spec.1
  let : μ.Regular := hμ.1
  let K := (tangentStructure S).fiberCoordinates
  let t : Set c.source := Subtype.val ⁻¹' (project ⁻¹' s)
  have ht : (volume.comap (chartEmbedding c)) t = 0 := by
    rw [(chartEmbedding_measurableEmbedding c).comap_apply]
    apply measure_mono_null _ hfnull
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨project p.val, hp, (hleft p.val).trans (hcoord p.val).symm⟩
  have hz := withDensity_absolutelyContinuous (volume.comap (chartEmbedding c))
    (fun p => ENNReal.ofReal (chartWeight g K c hc p)) ht
  rw [← measure_chart_local g μ hμ.2.2 K c hc,
    (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply] at hz
  change μ (Subtype.val '' (Subtype.val ⁻¹' (project ⁻¹' s) : Set c.source)) = 0 at hz
  simpa [Subtype.image_preimage_coe, hsource] using hz

theorem boundaryNull : boundaryNullType := by
  intro S g hchart _ T
  apply klein_preimage_null g hchart _ (fun _ h => h.1.2)
  apply measure_mono_null (t := frontier (hull T))
  · intro x hx
    exact ⟨subset_closure hx.1.1, hx.2⟩
  · exact (convex_convexHull ℝ (range T.vertex)).addHaar_frontier volume

theorem areaExhaustion : areaExhaustionType := by
  intro S g hg hchart T F hF
  obtain ⟨G, hG, _, hDisk, hMono, hUnion, _⟩ := finiteExhaustion T
  have hHull (n : ℕ) : hull (F n) = hull (G n) :=
    (hull_eq_image T (F n) n (hF n)).trans (hull_eq_image T (G n) n (hG n)).symm
  have hFdisk (n : ℕ) : diskRegion (F n) = hull (G n) := by
    change hull (F n) ∩ openDisk = hull (G n)
    rw [hHull]
    exact hDisk n
  let U (n : ℕ) := project ⁻¹' hull (G n)
  let μ := P202.CutNullData.volume g
  have hlim := tendsto_measure_iUnion_atTop (μ := μ)
    (s := U) (fun _ _ h => preimage_mono (hMono h))
  have hU : (⋃ n, U n) = project ⁻¹' interior (hull T) := by
    rw [← hUnion, preimage_iUnion]
  rw [hU] at hlim
  have hsub : interior (hull T) ⊆ diskRegion T :=
    subset_inter interior_subset (interior_hull_subset_openDisk T)
  have heq : μ (project ⁻¹' interior (hull T)) = area g hg T := by
    change μ (project ⁻¹' interior (hull T)) = μ (project ⁻¹' diskRegion T)
    have hz := boundaryNull g hchart hg T
    rw [preimage_sdiff] at hz
    have h := measure_sdiff_null (μ := μ) (s := project ⁻¹' diskRegion T) hz
    rwa [sdiff_sdiff_cancel_left (preimage_mono hsub)] at h
  rw [heq] at hlim
  simpa only [Function.comp_def, U, μ, area, region, hFdisk] using hlim

end JointGeometry.IdealExhaustion
