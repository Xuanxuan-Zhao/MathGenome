import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusHaar
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusSpace

noncomputable section

open MeasureTheory Set unitInterval
open scoped NNReal

namespace Geo05

/-- The metric copy has the same topology as the common torus. -/
def flatHomeomorph (F : PlaneNorm) : T ≃ₜ Flat F where
  toEquiv := (torusEquiv F).toEquiv
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

theorem flat_topological_identification : MTorusSpaceSpec.TopologicalIdentification :=
  fun F => ⟨flatHomeomorph F, rfl⟩

instance flatCompactSpace (F : PlaneNorm) : CompactSpace (Flat F) :=
  (flatHomeomorph F).compactSpace

instance flatNonempty (F : PlaneNorm) : Nonempty (Flat F) :=
  ⟨torusEquiv F 0⟩

/-- A straight segment between minimizing lifts projects to a geodesic. -/
theorem flat_geodesic (F : PlaneNorm) : Geodesic (Flat F) := by
  apply SegmentLaws.geodesic_iff_normalized.mpr
  intro p q
  obtain ⟨x, hx⟩ := proj_surjective p.toTorus
  have hp : torusEquiv F (proj x) = p := MTorusSpec.Flat.ext hx
  obtain ⟨y, hy, hmin⟩ := exists_flatLift F x q
  have hlength : F.1 (y - x) = dist p q := by
    rw [hmin, hp, dist_comm p q]
    rfl
  let f : I → Flat F := fun t => torusEquiv F (proj (x + (t : ℝ) • (y - x)))
  let L : ℝ≥0 := ⟨dist p q, dist_nonneg⟩
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change flatDist F (f s) (f t) ≤ dist p q * |(s : ℝ) - (t : ℝ)|
    calc
      _ ≤ F.1 ((x + (s : ℝ) • (y - x)) - (x + (t : ℝ) • (y - x))) :=
        flatDist_proj_le F _ _
      _ = _ := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, map_smul_eq_mul, Real.norm_eq_abs,
          hlength, mul_comm]
  let path : Path p q :=
    { toFun := f
      continuous_toFun := hf.continuous
      source' := by simpa [f] using hp
      target' := by simpa [f] using hy }
  exact ⟨⟨path, SegmentLaws.isGeodesicSegment_of_lipschitz path hf rfl⟩⟩

theorem flat_geometry : MTorusSpaceSpec.Geometry := by
  intro F
  exact ⟨flatMetric F, rfl, flatMetric_topology F, (BorelSpace.measurable_eq (α := Flat F)).symm,
    flatCompactSpace F, flatNonempty F, flat_geodesic F⟩

/-- The group equivalence underlying the torus identification. -/
def flatAddEquiv (F : PlaneNorm) : T ≃+ Flat F where
  toEquiv := (torusEquiv F).toEquiv
  map_add' _ _ := rfl

instance flatIsTopologicalAddGroup (F : PlaneNorm) : IsTopologicalAddGroup (Flat F) :=
  isTopologicalAddGroup_induced (flatAddEquiv F).symm

theorem measurePreserving_torusEquiv (F : PlaneNorm) :
    MeasurePreserving (torusEquiv F) haar (flatMeasure F) :=
  (torusEquiv F).measurable.measurePreserving haar

theorem measurePreserving_torusEquiv_symm (F : PlaneNorm) :
    MeasurePreserving (torusEquiv F).symm (flatMeasure F) haar :=
  (measurePreserving_torusEquiv F).symm (torusEquiv F)

theorem flat_measure_identification : MTorusSpaceSpec.MeasureIdentification :=
  fun F => ⟨measurePreserving_torusEquiv F, measurePreserving_torusEquiv_symm F⟩

instance flatMeasure_isProbabilityMeasure (F : PlaneNorm) :
    IsProbabilityMeasure (flatMeasure F) :=
  (Measure.isProbabilityMeasure_map_iff (torusEquiv F).measurable.aemeasurable).2
    haar_isProbabilityMeasure

instance flatMeasure_isAddHaarMeasure (F : PlaneNorm) : (flatMeasure F).IsAddHaarMeasure :=
  (flatAddEquiv F).isAddHaarMeasure_map haar (flatHomeomorph F).continuous
    (flatHomeomorph F).symm.continuous

theorem flatMeasure_support (F : PlaneNorm) : (flatMeasure F).support = univ :=
  Measure.support_eq_univ

theorem ae_flat_iff (F : PlaneNorm) (p : Flat F → Prop) :
    (∀ᵐ x ∂flatMeasure F, p x) ↔ ∀ᵐ t ∂haar, p (torusEquiv F t) :=
  (torusEquiv F).measurableEmbedding.ae_map_iff

/-- Pullback of real square-integrable functions along the inverse identification. -/
def flatL2Equiv (F : PlaneNorm) : Lp ℝ 2 haar ≃ₗᵢ[ℝ] Lp ℝ 2 (flatMeasure F) where
  toLinearEquiv :=
    { __ := Lp.compMeasurePreservingₗ ℝ (torusEquiv F).symm (measurePreserving_torusEquiv_symm F)
      invFun := Lp.compMeasurePreserving (torusEquiv F) (measurePreserving_torusEquiv F)
      left_inv := by
        intro f
        change Lp.compMeasurePreserving _ (measurePreserving_torusEquiv F)
          (Lp.compMeasurePreserving _ (measurePreserving_torusEquiv_symm F) f) = f
        rw [← Lp.compMeasurePreserving_comp_apply]
        have h : (torusEquiv F).symm ∘ torusEquiv F = id := funext (torusEquiv F).symm_apply_apply
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving f
          ((measurePreserving_torusEquiv_symm F).comp (measurePreserving_torusEquiv F))] with t ht
        simpa only [h, Function.comp_id] using ht
      right_inv := by
        intro g
        change Lp.compMeasurePreserving _ (measurePreserving_torusEquiv_symm F)
          (Lp.compMeasurePreserving _ (measurePreserving_torusEquiv F) g) = g
        rw [← Lp.compMeasurePreserving_comp_apply]
        have h : torusEquiv F ∘ (torusEquiv F).symm = id := funext (torusEquiv F).apply_symm_apply
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving g
          ((measurePreserving_torusEquiv F).comp (measurePreserving_torusEquiv_symm F))] with x hx
        simpa only [h, Function.comp_id] using hx }
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_torusEquiv_symm F)

theorem flatL2_identification : MTorusSpaceSpec.L2Identification :=
  fun F => ⟨flatL2Equiv F,
    fun f => Lp.coeFn_compMeasurePreserving f (measurePreserving_torusEquiv_symm F),
    fun g => Lp.coeFn_compMeasurePreserving g (measurePreserving_torusEquiv F)⟩

end Geo05
