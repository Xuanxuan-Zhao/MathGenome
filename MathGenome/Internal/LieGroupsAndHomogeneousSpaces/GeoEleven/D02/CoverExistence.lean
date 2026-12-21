import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDefinitions
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification
import Mathlib.Analysis.Convex.Contractible

open Set Filter
open scoped Topology

namespace GeoEleven.D02

universe u v

section ChartNeighborhoods

variable {E : Type u} {M : Type v} [normed : NormedAddCommGroup E] [scalar : NormedSpace ℝ E]
  [TopologicalSpace M] [charts : ChartedSpace E M]

include normed scalar charts

private theorem exists_contractible_chart_neighborhood (x : M) {V : Set M}
    (hV : V ∈ 𝓝 x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace U := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  have hcx : c x ∈ c.target := c.map_source hx
  have hcoord : c.target ∩ c.symm ⁻¹' V ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds hcx) ?_
    apply (c.symm.continuousAt hcx).preimage_mem_nhds
    rwa [c.left_inv hx]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcoord
  let B := Metric.ball (c x) r
  have hcenter : c x ∈ B := Metric.mem_ball_self hr
  let d := c.symm.restrOpen B Metric.isOpen_ball
  have hd : d.source = B :=
    inter_eq_right.mpr (hball.trans inter_subset_left)
  refine ⟨d.target, d.open_target, ?_, ?_, ?_⟩
  · have hcxd : c x ∈ d.source := hd.symm ▸ hcenter
    simpa only [d, OpenPartialHomeomorph.coe_restrOpen, c.left_inv hx] using d.map_source hcxd
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := d.surjOn hy
    have hzB : z ∈ B := hd ▸ hz
    exact (hball hzB).2
  · let : ContractibleSpace B := (convex_ball (c x) r).contractibleSpace ⟨c x, hcenter⟩
    exact (d.toHomeomorphSourceTarget.symm.trans (Homeomorph.setCongr hd)).contractibleSpace

private theorem charted_locallyPathConnected : LocallyPathConnectedSpace M := by
  constructor
  intro x
  rw [hasBasis_self]
  intro V hV
  obtain ⟨U, hopen, hx, hsub, hcontract⟩ := exists_contractible_chart_neighborhood (E := E) x hV
  let : ContractibleSpace U := hcontract
  exact ⟨U, hopen.mem_nhds hx, isPathConnected_iff_pathConnectedSpace.mpr inferInstance, hsub⟩

private theorem charted_semilocallySimplyConnected :
    P202Specs.Topology.SemilocallySimplyConnected M := by
  intro x
  obtain ⟨U, hopen, hx, _, hcontract⟩ :=
    exists_contractible_chart_neighborhood (E := E) x (univ_mem : univ ∈ 𝓝 x)
  refine ⟨U, hopen, hx, fun a ha => ?_⟩
  let : ContractibleSpace U := hcontract
  let xU : U := ⟨x, hx⟩
  let aU : Path xU xU :=
    ⟨⟨fun t => ⟨a t, ha t⟩, a.continuous.subtype_mk ha⟩,
      Subtype.ext a.source, Subtype.ext a.target⟩
  let incl : ContinuousMap U M := ⟨Subtype.val, continuous_subtype_val⟩
  have h := (SimplyConnectedSpace.paths_homotopic aU (Path.refl xU)).map incl
  have ha_map : aU.map incl.continuous = a := Path.ext rfl
  have hrefl_map : (Path.refl xU).map incl.continuous = Path.refl x := Path.ext rfl
  rw [ha_map, hrefl_map] at h
  apply P202.Topology.pathClass_injective
  exact Quotient.sound h

end ChartNeighborhoods

/-- The trivial-subgroup cover of a connected manifold, based at the constant path class. -/
theorem exists_basedUniversalCover : GeoElevenSpecs.D02.Expected.exists_basedUniversalCover.{u,v} := by
  intro E M _ _ _ _ _ _ _ _ _ b
  let : LocallyPathConnectedSpace M := charted_locallyPathConnected (E := E)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hsemi := charted_semilocallySimplyConnected (E := E) (M := M)
  obtain ⟨hp, hs, _⟩ := P202.Topology.CoveringClassification.universalCover.{v,v} M hsemi b
  let H : Subgroup (Pi1 M b) := ⊥
  open P202Specs.Topology in
  exact ⟨SubgroupCover b H, inferInstance, SubgroupCover.endpoint H, SubgroupCover.basepoint H,
    (basedCover_iff_covering _ _ _).2 ⟨hp, rfl⟩, hs⟩

end GeoEleven.D02
