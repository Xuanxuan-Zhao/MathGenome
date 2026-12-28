import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SurfaceTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting
import Mathlib.Analysis.Convex.Contractible

open D12Complex D12Complex.Surfaces Set Filter
open scoped Topology
universe u v w
namespace FourVolumeAnalysis.AN04

theorem coordinateDisks : Specs.FourVolumeAnalysis.AN04.coordinateDisks_type.{u} := by
  intro X _ S x N hN
  obtain ⟨e, he, hx⟩ := S.isAtlas.1 x
  have hn : e.val.target ∩ e.val.symm ⁻¹' N ∈ 𝓝 (e.val x) :=
    inter_mem (e.val.open_target.mem_nhds (e.val.map_source hx)) (e.val.tendsto_symm hx hN)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hn
  have ht := h.trans inter_subset_left
  refine ⟨e, he, hx, r, hr, ht, ⟨_, Metric.mem_ball_self hr, e.val.left_inv hx⟩,
    image_subset_iff.mpr (h.trans inter_subset_right),
    e.val.isOpen_image_symm_of_subset_target Metric.isOpen_ball ht, ?_⟩
  let := (convex_ball (e.val x) r).contractibleSpace (Metric.nonempty_ball.mpr hr)
  let := (e.val.symm.homeomorphOfImageSubsetSource ht rfl).symm.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

theorem surfaceConnectivity : Specs.FourVolumeAnalysis.AN04.surfaceConnectivity_type.{u} := by
  intro X _ S
  have : LocallyPathConnectedSpace X := by
    constructor
    intro x
    rw [hasBasis_self]
    intro N hN
    obtain ⟨e, _, _, r, _, _, hx, hs, ho, hc⟩ := coordinateDisks S x N hN
    exact ⟨_, ho.mem_nhds hx, hc.isPathConnected, hs⟩
  have := S.connected
  refine ⟨inferInstance, .of_locallyPathConnectedSpace, ?_⟩
  intro x
  obtain ⟨e, _, _, r, _, _, hx, _, ho, hc⟩ := coordinateDisks S x univ univ_mem
  refine ⟨_, ho, hx, ?_⟩
  intro a ha
  obtain ⟨H, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hc).2 x a ha
  exact congrArg P202Specs.Topology.ofClass
    (Path.Homotopic.Quotient.eq.mpr (show a.Homotopic (Path.refl x) from ⟨H⟩))

/-- In the target sheet chart, a lift agrees locally with the inverse branch
applied to the projection, after changing the base chart. -/
theorem holomorphicComparison {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : RiemannSurface X} {T : RiemannSurface Y} {R : RiemannSurface Z}
    {p : X → Z} {q : Y → Z} (hp : HolomorphicCovering S R p)
    (hq : HolomorphicCovering T R q) {f : X → Y} (hf : Continuous f)
    (h : q ∘ f = p) : HolomorphicMap S T f := by
  subst p
  intro x
  obtain ⟨a, ha, b, hb, ax, bx, U, V, g, hu, _, _, H⟩ := hp.2 x
  obtain ⟨c, hc, d, hd, cy, dy, W, L, k, hw, _, _, K⟩ := hq.2 (f x)
  refine ⟨hf.continuousAt, a, ha, c, hc, ax, cy, ?_⟩
  have cp := (P202.Topology.coveringContinuous X Z _ hp.1).continuousAt (x := x)
  have forward : HolomorphicGermAt (coordinateMap a d (q ∘ f)) (a.val x) :=
    coordinate_germ_change cp (compatibleCharts_refl a) (R.isAtlas.2 b hb d hd)
      ax ax bx dy ⟨U, hu, H.1⟩
  have inv : HolomorphicGermAt k (coordinateMap a d (q ∘ f) (a.val x)) := by
    have hm := K.2.2.1 hw
    simp only [coordinateMap, Function.comp_apply, a.val.left_inv ax, c.val.left_inv cy] at hm ⊢
    exact ⟨L, hm, K.2.1⟩
  apply (inv.comp forward).congr
  have tf := (hf.tendsto x).comp (a.val.tendsto_symm ax)
  have tw := (c.val.continuousAt cy).tendsto.comp tf
  filter_upwards [tf (c.val.open_source.mem_nhds cy), tw (K.1.1.mem_nhds hw)] with z hz hz'
  have hz₁ : f (a.val.symm z) ∈ c.val.source := hz
  have hleft := K.2.2.2.2.1 (show c.val (f (a.val.symm z)) ∈ W from hz')
  simpa only [coordinateMap, Function.comp_apply, c.val.left_inv hz₁] using hleft

theorem comparisonBiholomorphic :
    Specs.FourVolumeAnalysis.AN04.comparisonBiholomorphic_type.{u,v,w} := by
  intro X Y Z _ _ _ S T R p q hp hq e he
  refine ⟨holomorphicComparison hp hq e.continuous he,
    holomorphicComparison hq hp e.symm.continuous ?_⟩
  rw [← he]
  ext y
  simp

theorem deckGroup_eq : Specs.FourVolumeAnalysis.AN04.deckGroup_eq_type.{u,v} := by
  intro X Y _ _ S T p hp
  ext g
  constructor
  · rintro ⟨⟨h₁, h₂⟩, he⟩
    let e : X ≃ₜ X := ⟨g, continuous_iff_continuousAt.mpr (fun x => (h₁ x).1),
      continuous_iff_continuousAt.mpr (fun x => (h₂ x).1)⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨comparisonBiholomorphic hp hp e he, he⟩

end FourVolumeAnalysis.AN04
