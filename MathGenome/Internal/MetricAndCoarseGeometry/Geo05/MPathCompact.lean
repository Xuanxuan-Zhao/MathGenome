import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Compactness and endpoint fibres for normalized geodesic paths. -/

open Filter Set unitInterval
open scoped Topology

namespace Geo05.MPathCompact

universe u

variable {X : Type u} [MetricSpace X]

/-- The constant-speed equations are closed under uniform convergence. -/
private theorem isClosed_geodesics :
    IsClosed {f : BoundedContinuousFunction I X | ∀ s t : I,
      dist (f s) (f t) = dist s t * dist (f 0) (f 1)} := by
  have hEval (t : I) : Continuous (fun f : BoundedContinuousFunction I X => f t) :=
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous
  rw [show {f : BoundedContinuousFunction I X | ∀ s t : I,
      dist (f s) (f t) = dist s t * dist (f 0) (f 1)} =
      ⋂ s : I, ⋂ t : I, {f : BoundedContinuousFunction I X |
        dist (f s) (f t) = dist s t * dist (f 0) (f 1)} by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_eq ((hEval s).dist (hEval t))
      (continuous_const.mul ((hEval 0).dist (hEval 1)))

/-- On a compact metric space, each normalized geodesic has speed bounded by its diameter. -/
private theorem isCompact_geodesics [CompactSpace X] :
    IsCompact {f : BoundedContinuousFunction I X | ∀ s t : I,
      dist (f s) (f t) = dist s t * dist (f 0) (f 1)} := by
  let D := Metric.diam (univ : Set X)
  have hD : Filter.Tendsto (fun r : ℝ => r * D) (𝓝 0) (𝓝 0) := by
    have h : Filter.Tendsto (fun r : ℝ => r * D) (𝓝 0) (𝓝 (0 * D)) :=
      tendsto_id.mul tendsto_const_nhds
    simpa only [zero_mul] using h
  refine BoundedContinuousFunction.arzela_ascoli₁ _ isClosed_geodesics
    (Metric.equicontinuous_of_continuity_modulus (fun r => r * D) hD _ ?_)
  intro s t f
  change dist (f.val s) (f.val t) ≤ dist s t * D
  rw [f.property s t]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
    dist_nonneg

/-- The space of geodesic paths with the uniform metric is compact. -/
theorem compactSpace [CompactSpace X] : CompactSpace (GeodesicPath X) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact I X
  let f : GeodesicPath X → BoundedContinuousFunction I X := fun γ => e γ.val
  have hf : Isometry f := e.isometry.comp isometry_subtype_coe
  have hRange : range f = {g : BoundedContinuousFunction I X | ∀ s t : I,
      dist (g s) (g t) = dist s t * dist (g 0) (g 1)} := by
    ext g
    constructor
    · rintro ⟨γ, rfl⟩
      exact γ.property
    · intro hg
      exact ⟨⟨e.symm g, hg⟩, e.apply_symm_apply g⟩
  refine ⟨hf.isEmbedding.isCompact_iff.mpr ?_⟩
  rw [image_univ, hRange]
  exact isCompact_geodesics

theorem continuous_eval (t : I) : Continuous (GeodesicPath.eval (X := X) t) :=
  GeodesicPath.continuous_eval t

theorem continuous_endpoints : Continuous (GeodesicPath.endpoints (X := X)) :=
  GeodesicPath.continuous_endpoints

theorem segment_equiv_endpoint_fibre (x y : X) :
    ∃ e : GeodesicSegment x y ≃ {γ : GeodesicPath X // γ.endpoints = (x, y)},
      Isometry e ∧ ∀ (p : GeodesicSegment x y) (t : I),
        GeodesicPath.eval t (e p).val = p.val t :=
  Geo05.segment_equiv_endpoint_fibre x y

/-- Each fixed-endpoint fibre is a closed subset of the compact path space. -/
theorem compact_endpoint_fibre [CompactSpace X] (z : X × X) :
    IsCompact {γ : GeodesicPath X | γ.endpoints = z} := by
  let : CompactSpace (GeodesicPath X) := compactSpace
  exact (isClosed_eq continuous_endpoints continuous_const).isCompact

/-- Geodesicity supplies a path in every endpoint fibre. -/
theorem surjective_endpoints (hX : Geodesic X) :
    Function.Surjective (GeodesicPath.endpoints (X := X)) := by
  rintro ⟨x, y⟩
  obtain ⟨p⟩ := SegmentLaws.geodesic_iff_normalized.mp hX x y
  let γ := GeodesicSegment.equivEndpointFibre x y p
  exact ⟨γ.val, γ.property⟩

end Geo05.MPathCompact
