import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_18
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels

namespace JointTopology.Surgery.C8_18
open SmoothManifolds RegularLevels RegularDomainData JointTopology.Whitney Set Filter Topology
noncomputable section

private def vertical (y : ℝ) (h : y ≠ 0) : FiberAt projection 0 :=
  ⟨⟨⟨![0,y], fun e => h (congrFun e 1)⟩, trivial⟩, rfl⟩

private theorem noncompact : ¬ IsCompact (projection ⁻¹' {0}) := by
  intro h
  let g : X → ℝ := fun x => x.val.val 1
  have hg : Continuous g := (continuous_apply (1 : Fin 2)).comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨b,hb⟩ := (h.image hg).bddAbove
  obtain ⟨y,hy⟩ := exists_gt (max b 0)
  obtain ⟨hby,h0⟩ := max_lt_iff.mp hy
  exact hby.not_ge (hb ⟨(vertical y h0.ne').val, rfl, rfl⟩)

private theorem splitZero : Nontrivial (ConnectedComponents (FiberAt projection 0)) := by
  let a := vertical (-1) (by norm_num)
  let b := vertical 1 one_ne_zero
  refine ⟨ConnectedComponents.mk b, ConnectedComponents.mk a, fun e => ?_⟩
  let g : FiberAt projection 0 → ℝ := fun x => x.val.val.val 1
  have hg : Continuous g := (continuous_apply (1 : Fin 2)).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hi : (0 : ℝ) ∈ Icc (g a) (g b) := ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩
  obtain ⟨x,_,hx⟩ := isPreconnected_connectedComponent.intermediate_value
    (mem_connectedComponent (x := a)) (ConnectedComponents.coe_eq_coe'.mp e) hg.continuousOn hi
  exact x.val.val.property (funext (Fin.forall_fin_two.mpr ⟨x.property,hx⟩))

private theorem line (t : ℝ) (ht : t ≠ 0) : ConnectedSpace (FiberAt projection t) := by
  let g : ℝ → FiberAt projection t := fun y =>
    ⟨⟨⟨![t,y], fun e => ht (congrFun e 0)⟩, trivial⟩, rfl⟩
  have hg : Function.Surjective g := by
    intro x
    exact ⟨x.val.val.val 1, Subtype.ext (Subtype.ext (Subtype.ext
      (funext (Fin.forall_fin_two.mpr ⟨x.property.symm, rfl⟩))))⟩
  apply hg.connectedSpace
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩)

private theorem noProduct (U : Set ℝ) (ho : IsOpen U) (hz : 0 ∈ U)
    (e : ProductHomeo projection 0 U) (he : ∀ z, projection (e z).val = z.2.val) : False := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 hz
  have ht : r/2 ∈ U := hs (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  let t : U := ⟨r/2, ht⟩
  let := line t.val (half_pos hr).ne'
  let j : FiberAt projection t.val → OverSet projection U :=
    fun x => ⟨x.val, x.property.symm ▸ t.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hsur : Function.Surjective (fun x => (e.symm (j x)).1) := by
    intro a
    refine ⟨⟨(e (a,t)).val, he (a,t)⟩, ?_⟩
    have h : j ⟨(e (a,t)).val, he (a,t)⟩ = e (a,t) := Subtype.ext rfl
    dsimp only
    rw [h, e.symm_apply_apply]
  let := hsur.connectedSpace (e.symm.continuous.comp hj).fst
  exact (not_nontrivial_iff_subsingleton.mpr inferInstance) splitZero

open FiniteRegularityData

private theorem linearInCharts {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {m n : ℕ} (S : Manifold m .euclidean M) (T : Manifold n .euclidean N)
    (c : ModelChart m .euclidean M) (d : ModelChart n .euclidean N)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (cs : c.source = univ) (ds : d.source = univ)
    (f : M → N) (hf : Continuous f) (L : Euclidean m →L[ℝ] Euclidean n)
    (h : ∀ x, L (c x).val = (d (f x)).val) :
    IsSmooth S T f ∧ (Function.Injective L → MapClassData.IsImmersion S T f) ∧
      (Function.Surjective L → MapClassData.IsSubmersion S T f) := by
  have cx (x : M) : x ∈ c.source := cs.symm ▸ mem_univ _
  have dy (y : N) : y ∈ d.source := ds.symm ▸ mem_univ _
  have sm : IsSmooth S T f := by
    intro x
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 f x).mpr ⟨hf.continuousAt,c,hc,d,hd,cx x,dy _,
        univ,isOpen_univ,mem_univ _,L,L.contDiff.contDiffOn,Eventually.of_forall h⟩
  have eq (x : M) : chartDerivative c d f x = L :=
    FiniteRegularity.coordinateDerivative_eq c _ x (cx x) L
      ⟨L,L.hasFDerivAt,Eventually.of_forall h⟩
  have inv (x : M) := (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top sm) x c d hc hd (cx x) (dy _)).2
  exact ⟨sm, fun hi x => (inv x).1.mpr (by rw [eq]; exact hi),
    fun hs x => (inv x).2.mpr (by rw [eq]; exact hs)⟩

private def ambientChart : ModelChart 2 .euclidean PlaneStar :=
  (standardEuclideanChart 2).subtypeRestr
    (s := ⟨{v | v ≠ 0}, isOpen_ne_fun continuous_id continuous_const⟩)
    ⟨(vertical 1 one_ne_zero).val.val⟩

private theorem ambientSource : ambientChart.source = univ := by
  unfold ambientChart
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

private def pieceChart : ModelChart 2 .euclidean X :=
  ambientChart.subtypeRestr (s := ⟨X,isOpen_univ⟩) ⟨(vertical 1 one_ne_zero).val⟩

private theorem pieceSource : pieceChart.source = univ := by
  unfold pieceChart
  rw [OpenPartialHomeomorph.subtypeRestr_source,ambientSource]
  rfl

theorem puncturedPlaneProjection : exampleType := by
  refine ⟨?_, noncompact, fun hp => noncompact (hp {0} isCompact_singleton), splitZero,
    fun t ht => ?_, ?_⟩
  · let S := singleChartManifold ambientChart ambientSource
    let R := singleChartManifold pieceChart pieceSource
    let T := singleChartManifold realChart rfl
    have hc : ambientChart ∈ S.smoothStructure.val := singleChartManifold_chart_mem _ _
    have hd : pieceChart ∈ R.smoothStructure.val := singleChartManifold_chart_mem _ _
    have hr : realChart ∈ T.smoothStructure.val := singleChartManifold_chart_mem _ _
    have hi := linearInCharts R S pieceChart ambientChart hd hc pieceSource ambientSource
      Subtype.val continuous_subtype_val (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
    have emb : IsSmoothEmbedding R S Subtype.val :=
      ⟨hi.1, Subtype.val_injective, hi.2.1 (fun _ _ h => h),
        Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
    let A : Stratum S := ⟨X, ⟨(vertical 1 one_ne_zero).val.val,trivial⟩,
      isOpen_univ.isLocallyClosed, 2, .euclidean, R, intrinsicBoundary_euclidean R, emb⟩
    let D : Stratification S X Unit :=
      { noBoundary := intrinsicBoundary_euclidean S
        locallyClosed := isOpen_univ.isLocallyClosed
        piece := fun _ => A
        cover := iUnion_const X
        disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
        locallyFinite := locallyFinite_of_finite _
        frontier := fun _ _ h => (h.1 rfl).elim }
    have hp : Continuous projection :=
      (continuous_apply (0 : Fin 2)).comp (continuous_subtype_val.comp continuous_subtype_val)
    let L : Euclidean 2 →L[ℝ] Euclidean 1 :=
      ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.proj 0)
    have hl := linearInCharts R T pieceChart realChart hd hr pieceSource rfl
      projection hp L (fun _ => rfl)
    have hs : Function.Surjective L := by
      intro y
      refine ⟨fun _ => y 0, funext fun i => ?_⟩
      change y 0 = y i
      rw [Fin.eq_zero i]
    exact ⟨S,T,D,⟨ambientChart,hc,ambientSource,fun _ => rfl⟩,hr,rfl,rfl,
      fun _ _ h => (h.1 rfl).elim, intrinsicBoundary_euclidean T,hp,
      fun _ => ⟨hl.1, hl.2.2 hs⟩⟩
  · let := line t ht
    exact ⟨this, inferInstance⟩
  · rintro ⟨U,ho,hz,e,he⟩
    exact noProduct U ho hz e he

end
end JointTopology.Surgery.C8_18
