import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HVisualExtension
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HVisual
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBoundaryFunctor
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CoarseInverse

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HExtension
/-! Conditional proofs of the conclusions of GEO-05 D01.05. -/

namespace Geo05

open BoundaryMapSpec (IsBoundaryMap)

universe u v w

theorem visualMetrics_conditional : VisualExtensionSpec.visualMetrics.{u} :=
  fun o hX => exists_visualMetrics o hX

theorem boundaryExtension_conditional
    (embedding : ExtensionSpec.boundaryMap_isEmbedding.{u, v})
    (boundaryContinuity : ExtensionSpec.continuousAt_boundary.{u, v}) :
    VisualExtensionSpec.boundaryExtension.{u, v} := by
  intro X Y _ _ _ _ f o p hX hY hf
  obtain ⟨F, hF, hUnique⟩ := boundaryMap_existsUnique hX hY hf o p
  exact ⟨F, hF, hUnique, embedding hX hY hf hF, boundaryContinuity hX hY hf hF⟩

theorem inducedBoundaryMap_eq_of_boundedDistance_conditional :
    VisualExtensionSpec.boundedDistance.{u, v} :=
  boundaryMap_eq_of_boundedDistance

theorem inducedBoundaryMap_comp_conditional : VisualExtensionSpec.composition.{u, v, w} :=
  boundaryMap_comp

theorem quasiIsometryBoundaryHomeomorph_conditional
    (embedding : ExtensionSpec.boundaryMap_isEmbedding.{u, v}) :
    VisualExtensionSpec.quasiIsometryBoundaryHomeomorph.{u, v} := by
  intro X Y _ _ _ _ f o p hX hY hf
  let _ := EndpointSpaceSpec.boundaryTopology o
  let _ := EndpointSpaceSpec.boundaryTopology p
  have : Nonempty X := ⟨o⟩
  have : Nonempty Y := ⟨p⟩
  obtain ⟨lam, eps, hAffine⟩ := hf.1
  obtain ⟨D, hD⟩ := isCoarselySurjective_iff.mp hf.2
  obtain ⟨g, hg, hRight, hLeft, _⟩ := exists_quasiInverse hAffine hD
  have hgf : AtBoundedDistance (g ∘ f) id :=
    ⟨⟨max (lam * ((D : ℝ) + 1 + eps)) 0, le_max_right _ _⟩,
      fun x => (hLeft x).trans (le_max_left _ _)⟩
  have hfg : AtBoundedDistance (f ∘ g) id :=
    ⟨⟨(D : ℝ) + 1, add_nonneg D.coe_nonneg zero_le_one⟩, hRight⟩
  obtain ⟨F, hF, _⟩ := boundaryMap_existsUnique hX hY hf.1 o p
  obtain ⟨G, hG, _⟩ := boundaryMap_existsUnique hY hX hg.1 p o
  have hIdX : IsBoundaryMap (id : X → X) (id : RayBoundary o → RayBoundary o) :=
    boundaryMap_id.mpr rfl
  have hIdY : IsBoundaryMap (id : Y → Y) (id : RayBoundary p → RayBoundary p) :=
    boundaryMap_id.mpr rfl
  have hGF : G ∘ F = id :=
    boundaryMap_eq_of_boundedDistance hgf (isBoundaryMap_comp hg.1 hF hG) hIdX
  have hFG : F ∘ G = id :=
    boundaryMap_eq_of_boundedDistance hfg (isBoundaryMap_comp hf.1 hG hF) hIdY
  let e : RayBoundary o ≃ RayBoundary p :=
    ⟨F, G, congrFun hGF, congrFun hFG⟩
  have hInducing : Topology.IsInducing e :=
    (embedding hX hY hf.1 hF).isInducing
  exact ⟨g, e.toHomeomorphOfIsInducing hInducing, hg, ⟨hgf, hfg⟩, hF, hG⟩

end Geo05

universe v8_closure_d1e5e235d98d583b_u0 v8_closure_d1e5e235d98d583b_u1 v8_closure_d1e5e235d98d583b_u2
theorem _root_.«Geo05».«boundaryExtension» : _root_.«Geo05».«VisualExtensionSpec».«boundaryExtension».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1} :=
  @_root_.«Geo05».«boundaryExtension_conditional».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1} (@_root_.«Geo05».«boundaryMap_isEmbedding».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1}) (@_root_.«Geo05».«continuousAt_boundary».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1})
theorem _root_.«Geo05».«inducedBoundaryMap_comp» : _root_.«Geo05».«VisualExtensionSpec».«composition».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1, v8_closure_d1e5e235d98d583b_u2} :=
  @_root_.«Geo05».«inducedBoundaryMap_comp_conditional».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1, v8_closure_d1e5e235d98d583b_u2}
theorem _root_.«Geo05».«inducedBoundaryMap_eq_of_boundedDistance» : _root_.«Geo05».«VisualExtensionSpec».«boundedDistance».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1} :=
  @_root_.«Geo05».«inducedBoundaryMap_eq_of_boundedDistance_conditional».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1}
theorem _root_.«Geo05».«quasiIsometryBoundaryHomeomorph» : _root_.«Geo05».«VisualExtensionSpec».«quasiIsometryBoundaryHomeomorph».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1} :=
  @_root_.«Geo05».«quasiIsometryBoundaryHomeomorph_conditional».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1} (@_root_.«Geo05».«boundaryMap_isEmbedding».{v8_closure_d1e5e235d98d583b_u0, v8_closure_d1e5e235d98d583b_u1})
theorem _root_.«Geo05».«visualMetrics» : _root_.«Geo05».«VisualExtensionSpec».«visualMetrics».{v8_closure_d1e5e235d98d583b_u0} :=
  @_root_.«Geo05».«visualMetrics_conditional».{v8_closure_d1e5e235d98d583b_u0}
