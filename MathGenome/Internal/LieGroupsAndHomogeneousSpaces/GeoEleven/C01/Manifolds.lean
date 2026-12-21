import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds

open Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven

open Specs.GeoEleven.Manifolds

/-- The boundaryless manifold convention on the given topology and charted space. -/
abbrev SmoothManifold (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] : Prop :=
  IsManifold 𝓘(ℝ, E) ∞ M

theorem smoothExtensionAt_contDiffWithinAt : smoothExtensionAt_contDiffWithinAtType := by
  intro E F _ _ _ _ f s x h
  obtain ⟨U, g, hU, hxU, hg, hagree, hx⟩ := h
  refine (hg.contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt.congr_of_eventuallyEq ?_ hx.symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)] with y hys hyU
  exact (hagree ⟨hys, hyU⟩).symm

theorem fderiv_eq_of_agreeWithin : fderiv_eq_of_agreeWithinType := by
  intro E F _ _ _ _ g h s x hs hg hh hgh hx
  exact hs.eq hg.hasFDerivAt.hasFDerivWithinAt
    (hh.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hgh hx)

theorem hasAmbientSmoothAtlas_isManifold : hasAmbientSmoothAtlas_isManifoldType := by
  intro E H M _ _ _ _ _ I h
  exact isManifold_of_contDiffOn I ∞ M fun e d he hd x hx =>
    smoothExtensionAt_contDiffWithinAt (h e d he hd x hx)

theorem ambientSmoothOn_contMDiffOn : ambientSmoothOn_contMDiffOnType := by
  intro E F H K M N _ _ _ _ _ _ _ _ _ _ I J f s h x hx
  exact contMDiffWithinAt_iff'.2
    ⟨h.1 x hx, smoothExtensionAt_contDiffWithinAt (h.2 x hx)⟩

theorem contMDiffOn_open_iff : contMDiffOn_open_iffType := by
  intro E F H K M N _ _ _ _ _ _ _ _ _ _ I J f s hs
  exact ⟨fun h x hx => (h x hx).contMDiffAt (hs.mem_nhds hx),
    fun h x hx => (h x hx).contMDiffWithinAt⟩

theorem halfSpace_boundary_iff : halfSpace_boundary_iffType := by
  intro n _ M _ _ x
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

theorem zeroDimensional_boundary_eq_empty : zeroDimensional_boundary_eq_emptyType := by
  intro M _ _
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

theorem tangentSpace_finiteDimensional : tangentSpace_finiteDimensionalType := by
  intro E H M _ _ _ _ _ I _ x
  exact FiniteDimensional.of_injective
    (tangentSpaceCastModel I x).toLinearEquiv.toLinearMap (tangentSpaceCastModel I x).injective

/-- Use as a local instance on a fixed tangent fiber. -/
noncomputable abbrev tangentNormedAddCommGroup : tangentNormedAddCommGroupType :=
  tangentNormedAddCommGroupValue

/-- The normed space structure for the local norm on the fiber. -/
noncomputable abbrev tangentNormedSpace : tangentNormedSpaceType :=
  tangentNormedSpaceValue

theorem tangentNorm_topology : tangentNorm_topologyType := by
  intro E H M _ _ _ _ _ I x
  rfl

theorem chartDerivative_isInvertible : chartDerivative_isInvertibleType := by
  intro E H M _ _ _ _ _ I _ x y hy
  obtain ⟨chartDeriv, hchartDeriv⟩ := isInvertible_mfderiv_extChartAt (I := I) hy
  refine ⟨chartDeriv.trans (NormedSpace.fromTangentSpace (extChartAt I x y)), ?_⟩
  rw [mvfderiv, ← hchartDeriv]
  rfl

section Comparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {M : Type*} [t : TopologicalSpace M] (I : ModelWithCorners ℝ E H)

local notation "Max(" c ")" => @IsManifold.maximalAtlas ℝ _ E _ _ H _ I ∞ M t c
local notation "Smooth(" c ", " d ")" => @ContMDiff ℝ _ E _ _ H _ I M t c E _ _ H _ I M t d ∞

private theorem smooth_id_of_maximalAtlas_subset (c d : ChartedSpace H M)
    [@IsManifold ℝ _ E _ _ H _ I ∞ M t c]
    (h : Max(c) ⊆ Max(d)) : Smooth(c, d) id := by
  intro x
  let e := @chartAt H _ M t c x
  have he : e ∈ Max(c) := @IsManifold.chart_mem_maximalAtlas ℝ _ E _ _ H _ I ∞ M t c _ x
  have hx : x ∈ e.source := @mem_chart_source H M _ t c x
  have hforward := @contMDiffAt_of_mem_maximalAtlas ℝ _ E _ _ H _ I M t c ∞ e x he hx
  have hinverse :=
    @contMDiffAt_symm_of_mem_maximalAtlas ℝ _ E _ _ H _ I M t d ∞ e (e x) (h he)
      (e.map_source hx)
  have hcomp := @ContMDiffAt.comp ℝ _ E _ _ H _ I M t E _ _ H _ I H _ E _ _ H _ I M t
    c _ d e ∞ e.symm x hinverse hforward
  refine @ContMDiffAt.congr_of_eventuallyEq ℝ _ E _ _ H _ I M t c E _ _ H _ I M t d
    _ id x ∞ hcomp ?_
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact (e.left_inv hz).symm

private theorem maximalAtlas_subset_of_smooth_id (c d : ChartedSpace H M)
    [@IsManifold ℝ _ E _ _ H _ I ∞ M t c] [@IsManifold ℝ _ E _ _ H _ I ∞ M t d]
    (hcd : Smooth(c, d) id) (hdc : Smooth(d, c) id) : Max(c) ⊆ Max(d) := by
  intro e he
  have hs := (@IsManifold.mem_maximalAtlas_iff_contMDiffOn ℝ _ E _ _ H _ I M t c ∞ _ e).1 he
  apply (@IsManifold.mem_maximalAtlas_iff_contMDiffOn ℝ _ E _ _ H _ I M t d ∞ _ e).2
  refine ⟨?_, ?_⟩
  · exact @ContMDiffOn.comp ℝ _ E _ _ H _ I M t E _ _ H _ I M t E _ _ H _ I H _
      d c _ id e.source ∞ e.source e hs.1
      (@ContMDiff.contMDiffOn ℝ _ E _ _ H _ I M t d E _ _ H _ I M t c id _ ∞ hdc)
      (fun _ hz => hz)
  · exact @ContMDiffOn.comp ℝ _ E _ _ H _ I H _ E _ _ H _ I M t E _ _ H _ I M t
      _ c d e.symm e.target ∞ univ id
      (@ContMDiff.contMDiffOn ℝ _ E _ _ H _ I M t c E _ _ H _ I M t d id _ ∞ hcd) hs.2
      (fun _ _ => mem_univ _)

private theorem sameSmoothStructure_iff_maximalAtlas_eq_of_models (c d : ChartedSpace H M)
    [@IsManifold ℝ _ E _ _ H _ I ∞ M t c] [@IsManifold ℝ _ E _ _ H _ I ∞ M t d] :
    SameSmoothStructure I I M c d ↔ Max(c) = Max(d) := by
  constructor
  · rintro ⟨e, he⟩
    let eEquiv := @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ H _ H _ I I M t c M t d ∞ e
    have hfun : (eEquiv : M → M) = id := funext he
    have hinv : (eEquiv.symm : M → M) = id :=
      funext fun x => (he (eEquiv.symm x)).symm.trans (eEquiv.apply_symm_apply x)
    have hcd : Smooth(c, d) id := by
      rw [← hfun]
      exact @Diffeomorph.contMDiff ℝ _ E _ _ E _ _ H _ H _ I I M t c M t d ∞ e
    have hdc : Smooth(d, c) id := by
      rw [← hinv]
      exact @Diffeomorph.contMDiff_invFun ℝ _ E _ _ E _ _ H _ H _ I I M t c M t d ∞ e
    exact Subset.antisymm (maximalAtlas_subset_of_smooth_id I c d hcd hdc)
      (maximalAtlas_subset_of_smooth_id I d c hdc hcd)
  · intro h
    let e := @Diffeomorph.mk ℝ _ E _ _ E _ _ H _ H _ I I M t c M t d ∞ (Equiv.refl M)
      (smooth_id_of_maximalAtlas_subset I c d h.le)
      (smooth_id_of_maximalAtlas_subset I d c h.ge)
    exact ⟨e, fun _ => rfl⟩

end Comparison

theorem sameSmoothStructure_iff_maximalAtlas_eq : sameSmoothStructure_iff_maximalAtlas_eqType := by
  intro E H _ _ _ M t c d I _ _
  exact sameSmoothStructure_iff_maximalAtlas_eq_of_models I c d

end GeoEleven
