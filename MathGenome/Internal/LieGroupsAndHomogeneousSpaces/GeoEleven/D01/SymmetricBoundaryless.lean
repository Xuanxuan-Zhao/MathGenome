import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GlobalSymmetryDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricBoundaryless
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace GeoEleven

section HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The inward normal gives a nonnegative directional derivative of the map's
normal coordinate at a fixed boundary point. A point symmetry would
make that derivative negative. -/
theorem boundaryless_of_globallySymmetric {g : RiemannianMetric (M := M) (𝓡∂ n)}
    (hg : IsGloballySymmetric g) : BoundarylessManifold (𝓡∂ n) M := by
  constructor
  intro p
  apply ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint p).mpr
  intro hp
  obtain ⟨s, hfix, hs⟩ := hg p
  let E := EuclideanSpace ℝ (Fin n)
  let I := 𝓡∂ n
  let f : M → M := s.val
  let x := extChartAt I p p
  let F : E → E := writtenInExtChartAt I I p f
  let L : E →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin n => ℝ) 0
  let v : E := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
  have hx : L x = 0 := by
    rw [(𝓡∂ n).isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at hp
    exact Eq.symm (show 0 = L x from hp)
  have hfp : f p = p := hfix
  have hFx : F x = x := by
    rw [show F x = extChartAt I (f p) (f p) from
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source p), hfp]
  have hL (z : E) : 0 ≤ L (F z) :=
    ((chartAt (EuclideanHalfSpace n) (f p)) (f ((extChartAt I p).symm z))).property
  have hmin : IsLocalMinOn (L ∘ F) (range I) x := by
    apply Filter.Eventually.of_forall
    intro z
    change L (F x) ≤ L (F z)
    rw [hFx, hx]
    exact hL z
  have hv : v ∈ posTangentConeAt (range I) x := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ L (x + t • v)
    simpa [map_add, map_smul, hx, show L v = 1 from rfl] using ht.le
  have hf : MDifferentiableAt I I f p := s.val.contMDiff.mdifferentiable (by simp) p
  have hD : fderivWithin ℝ F (range I) x = -ContinuousLinearMap.id ℝ E := by
    have cast_tangent (q : M) (hq : q = p) (A : TangentSpace I p →L[ℝ] TangentSpace I q) :
        (cast (congrArg (fun y : M => TangentSpace I p →L[ℝ] TangentSpace I y) hq) A :
          E →L[ℝ] E) = (A : E →L[ℝ] E) := by
      subst q
      rfl
    have hcast : mfderiv I I f p = -ContinuousLinearMap.id ℝ E :=
      (cast_tangent (f p) hfp (mfderiv I I f p)).symm.trans hs
    exact hf.mfderiv_abuse.symm.trans hcast
  have hd := hf.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  have h := hmin.hasFDerivWithinAt_nonneg (L.hasFDerivAt.comp_hasFDerivWithinAt x hd) hv
  change 0 ≤ L (fderivWithin ℝ F (range I) x v) at h
  rw [hD] at h
  norm_num [show L v = 1 from rfl] at h

end HalfSpace

section VectorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [t : TopologicalSpace M] [c : ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- With no boundary points, an extended chart is itself an open partial homeomorphism. -/
private noncomputable def vectorChart (e : OpenPartialHomeomorph M H) (he : e ∈ atlas H M) :
    OpenPartialHomeomorph M E where
  toPartialEquiv := e.extend I
  continuousOn_toFun := e.continuousOn_extend
  continuousOn_invFun := by
    change ContinuousOn (⇑(e.extend I).symm) (e.extend I).target
    rw [e.extend_coe_symm]
    exact e.symm.continuousOn.comp I.continuous_symm.continuousOn
      (fun _ hy => ((e.extend_target (I := I)) ▸ hy).1)
  open_source := e.isOpen_extend_source
  open_target := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let y := (e.extend I).symm z
    have hy : y ∈ e.source := by
      rw [← e.extend_source (I := I)]
      exact (e.extend I).map_target hz
    rw [← (e.extend I).right_inv hz]
    apply mem_of_superset (isOpen_interior.mem_nhds _) interior_subset
    exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hy).mp
      BoundarylessManifold.isInteriorPoint

@[instance_reducible]
private noncomputable def vectorAtlas : ChartedSpace E M where
  atlas := Set.range (fun e : {e : OpenPartialHomeomorph M H // e ∈ atlas H M} =>
    vectorChart (I := I) e.val e.property)
  chartAt p := vectorChart (I := I) (chartAt H p) (chart_mem_atlas H p)
  mem_chart_source p := by
    change p ∈ ((chartAt H p).extend I).source
    simpa only [OpenPartialHomeomorph.extend_source] using mem_chart_source H p
  chart_mem_atlas p := ⟨⟨chartAt H p, chart_mem_atlas H p⟩, rfl⟩

private theorem vectorAtlas_isManifold :
    @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M t (vectorAtlas (I := I)) := by
  let := vectorAtlas (M := M) (I := I)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨e, he⟩, rfl⟩ ⟨⟨d, hd⟩, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, inter_univ, id_comp, comp_id, id_eq]
  exact I.contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas hd)

private noncomputable def vectorAtlasDiffeomorph :
    @Diffeomorph ℝ _ E _ _ E _ _ E _ H _ 𝓘(ℝ, E) I M t (vectorAtlas (I := I)) M t c ∞ := by
  let d := vectorAtlas (M := M) (I := I)
  let u (p : M) := vectorChart (I := I) (chartAt H p) (chart_mem_atlas H p)
  have h (p : M) : ContDiffAt ℝ ∞ (u p ∘ (u p).symm) (u p p) := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(u p).open_target.mem_nhds ((u p).map_source
      (d.mem_chart_source p))] with z hz
    exact (u p).right_inv hz
  refine
    { toEquiv := Equiv.refl M
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro p
    apply contMDiffAt_iff.mpr
    exact ⟨continuousAt_id, (h p).contDiffWithinAt⟩
  · intro p
    apply contMDiffAt_iff.mpr
    exact ⟨continuousAt_id, (h p).contDiffWithinAt⟩

end VectorAtlas

open Specs.GeoEleven.SymmetricBoundaryless

/-- Pull the metric back along the identity diffeomorphism from the Euclidean atlas. -/
theorem exists_boundarylessPresentation : exists_boundarylessPresentationType := by
  intro n _ M t c _ g hg
  let := boundaryless_of_globallySymmetric hg
  let I := 𝓡∂ n
  let d := vectorAtlas (M := M) (I := I)
  let hd := vectorAtlas_isManifold (M := M) (I := I)
  have : IsManifold (𝓡 n) ∞ M := hd
  let e := vectorAtlasDiffeomorph (M := M) (I := I)
  obtain ⟨h, hh⟩ := exists_riemannianMetric_pullback
    ⟨e.contMDiff, fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective⟩ g
  exact ⟨d, hd, h, ⟨e, hh.symm⟩, fun _ => rfl⟩

end GeoEleven
