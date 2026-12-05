import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldTopology
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! Conditional proofs of the local topology and component assertions in C01.01. -/

namespace Geo06.ManifoldTopology

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
open Specs.Geo06.ManifoldTopology
open Set Filter Topology

universe u

private theorem modelSet_closed (n : ℕ) (kind : ModelKind) : IsClosed (modelSet n kind) := by
  cases kind with
  | euclidean => exact isClosed_univ
  | halfSpace =>
    cases n with
    | zero => exact isClosed_univ
    | succ n => exact isClosed_le continuous_const (continuous_apply (Fin.last n))

private theorem modelSet_convex (n : ℕ) (kind : ModelKind) :
    Convex ℝ (modelSet n kind) := by
  cases kind with
  | euclidean => exact convex_univ
  | halfSpace =>
    cases n with
    | zero => exact convex_univ
    | succ n =>
      exact convex_halfSpace_ge
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (Fin.last n)).isLinear 0

theorem exists_chart_ball_conditional : exists_chart_ballType.{u} := by
  intro n kind M _ _ c p s hp hs
  have ht : c p ∈ c.target := c.map_source hp
  have hpre : c.symm ⁻¹' s ∈ 𝓝 (c p) := by
    apply Filter.mem_map.mp
    rwa [c.symm_map_nhds_eq hp]
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem (c.open_target.mem_nhds ht) hpre)
  let V : Set (ModelSpace n kind) := Metric.ball (c p) r
  have hv : closure V ⊆ Metric.closedBall (c p) r :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hv_target : closure V ⊆ c.target := hv.trans (hball.trans inter_subset_left)
  have hv_pre : closure V ⊆ c.symm ⁻¹' s := hv.trans (hball.trans inter_subset_right)
  let : ProperSpace (ModelSpace n kind) := ProperSpace.of_isClosed (modelSet_closed n kind)
  have hv_compact : IsCompact (closure V) :=
    (isCompact_closedBall (c p) r).of_isClosed_subset isClosed_closure hv
  have himage_compact : IsCompact (c.symm '' closure V) :=
    hv_compact.image_of_continuousOn (c.continuousOn_symm.mono hv_target)
  have hu : closure (c.symm '' V) ⊆ c.symm '' closure V :=
    closure_minimal (image_mono subset_closure) himage_compact.isClosed
  refine ⟨r, hr, (convex_ball _ _).inter (modelSet_convex n kind), hv_compact, hv_target,
    c.isOpen_image_symm_of_subset_target Metric.isOpen_ball (subset_closure.trans hv_target),
    ⟨c p, Metric.mem_ball_self hr, c.left_inv hp⟩,
    himage_compact.of_isClosed_subset isClosed_closure hu, hu.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨c.map_target (hv_target hy), hv_pre hy⟩

theorem locallyCompactSpace_conditional : locallyCompactSpaceType.{u} := by
  intro n kind M _ A
  let := A.hausdorff
  refine ⟨fun p s hs => ?_⟩
  obtain ⟨c, _, hp⟩ := A.covers p
  obtain ⟨r, -, -, -, -, hu_open, hp_u, hu_compact, hu_sub⟩ :=
    exists_chart_ball_conditional c p s hp hs
  exact ⟨_, mem_of_superset (hu_open.mem_nhds hp_u) subset_closure,
    hu_sub.trans inter_subset_right, hu_compact⟩

theorem locallyPathConnectedSpace_conditional : locallyPathConnectedSpaceType.{u} := by
  intro n kind M _ A
  let := A.hausdorff
  refine ⟨fun p => ?_⟩
  rw [hasBasis_self]
  intro s hs
  obtain ⟨c, _, hp⟩ := A.covers p
  obtain ⟨r, hr, hconv, -, hv_target, hu_open, hp_u, -, hu_sub⟩ :=
    exists_chart_ball_conditional c p s hp hs
  let V : Set (ModelSpace n kind) := Subtype.val ⁻¹' Metric.ball (c p).val r
  have hV : IsPathConnected V := by
    have hcenter : (c p).val ∈ Metric.ball (c p).val r ∩ modelSet n kind :=
      ⟨Metric.mem_ball_self hr, (c p).property⟩
    have h := (hconv.isPathConnected ⟨_, hcenter⟩).preimage_coe inter_subset_right
    convert h using 1
    ext y
    exact ⟨fun hy => ⟨hy, y.property⟩, fun hy => hy.1⟩
  exact ⟨c.symm '' V, hu_open.mem_nhds hp_u,
    hV.image' (c.continuousOn_symm.mono (subset_closure.trans hv_target)),
    subset_closure.trans (hu_sub.trans inter_subset_right)⟩

theorem countable_chart_cover_conditional : countable_chart_coverType.{u} := by
  intro n kind M _ A
  classical
  let := A.secondCountable
  choose c hc hp using A.covers
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun p => (c p).open_source.mem_nhds (hp p))
  refine ⟨c '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact hc p
  · intro p
    obtain ⟨q, hq, hmem⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ p)
    exact ⟨c q, mem_image_of_mem c hq, hmem⟩

theorem regularSpace_conditional : regularSpaceType.{u} := by
  intro n kind M _ A
  let := A.hausdorff
  let := locallyCompactSpace_conditional A
  infer_instance

theorem paracompactSpace_conditional : paracompactSpaceType.{u} := by
  intro n kind M _ A
  let := A.hausdorff
  let := A.secondCountable
  let := locallyCompactSpace_conditional A
  infer_instance

theorem isOpen_connectedComponent_conditional : isOpen_connectedComponentType.{u} := by
  intro n kind M _ A p
  let := locallyPathConnectedSpace_conditional A
  exact _root_.isOpen_connectedComponent

theorem isPathConnected_connectedComponent_conditional :
    isPathConnected_connectedComponentType.{u} := by
  intro n kind M _ A p
  let := locallyPathConnectedSpace_conditional A
  rw [← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent

theorem countable_connectedComponents_conditional : countable_connectedComponentsType.{u} := by
  intro n kind M _ A
  let := A.secondCountable
  have hd : (range (connectedComponent (α := M))).PairwiseDisjoint id := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    exact connectedComponent_disjoint hne
  refine hd.countable_of_isOpen ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact isOpen_connectedComponent_conditional A p
  · rintro _ ⟨p, rfl⟩
    exact ⟨p, mem_connectedComponent⟩

theorem discreteTopology_zero_conditional : discreteTopology_zeroType.{u} := by
  intro kind M _ A
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro p
  obtain ⟨c, _, hp⟩ := A.covers p
  have hsource : c.source = {p} := by
    ext q
    refine ⟨fun hq => ?_, fun hq => (mem_singleton_iff.mp hq).symm ▸ hp⟩
    exact mem_singleton_iff.mpr (c.injOn hq hp (Subsingleton.elim (c q) (c p)))
  rw [← hsource]
  exact c.open_source

theorem countable_zero_conditional : countable_zeroType.{u} := by
  intro kind M _ A
  let := A.secondCountable
  let := discreteTopology_zero_conditional A
  exact countable_of_Lindelof_of_discrete

end Geo06.ManifoldTopology

universe v8_closure_a5e0ecc3e3b17641_u0
theorem _root_.«Geo06».«ManifoldTopology».«countable_chart_cover» : _root_.«Specs».«Geo06».«ManifoldTopology».«countable_chart_coverType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«countable_chart_cover_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«countable_connectedComponents» : _root_.«Specs».«Geo06».«ManifoldTopology».«countable_connectedComponentsType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«countable_connectedComponents_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«countable_zero» : _root_.«Specs».«Geo06».«ManifoldTopology».«countable_zeroType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«countable_zero_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«discreteTopology_zero» : _root_.«Specs».«Geo06».«ManifoldTopology».«discreteTopology_zeroType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«discreteTopology_zero_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«exists_chart_ball» : _root_.«Specs».«Geo06».«ManifoldTopology».«exists_chart_ballType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«exists_chart_ball_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«isOpen_connectedComponent» : _root_.«Specs».«Geo06».«ManifoldTopology».«isOpen_connectedComponentType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«isOpen_connectedComponent_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«isPathConnected_connectedComponent» : _root_.«Specs».«Geo06».«ManifoldTopology».«isPathConnected_connectedComponentType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«isPathConnected_connectedComponent_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«locallyCompactSpace» : _root_.«Specs».«Geo06».«ManifoldTopology».«locallyCompactSpaceType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«locallyCompactSpace_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«locallyPathConnectedSpace» : _root_.«Specs».«Geo06».«ManifoldTopology».«locallyPathConnectedSpaceType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«locallyPathConnectedSpace_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«paracompactSpace» : _root_.«Specs».«Geo06».«ManifoldTopology».«paracompactSpaceType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«paracompactSpace_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
theorem _root_.«Geo06».«ManifoldTopology».«regularSpace» : _root_.«Specs».«Geo06».«ManifoldTopology».«regularSpaceType».{v8_closure_a5e0ecc3e3b17641_u0} :=
  @_root_.«Geo06».«ManifoldTopology».«regularSpace_conditional».{v8_closure_a5e0ecc3e3b17641_u0}
