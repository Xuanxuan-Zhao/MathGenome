import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GoodCover
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv
import Batteries.Tactic.OpenPrivate

open Set SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open Geo0702.Spin.Nerve P202.Cellular
open Specs.IndexGeometry.GEO12.GoodCover
open private Geo0702.Spin.CWEquiv.partitionMap Geo0702.Spin.CWEquiv.modelHomotopies
  Geo0702.Spin.CWEquiv.intersectionContractible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv

namespace IndexGeometry.GEO12.Support.GoodCover
set_option maxHeartbeats 1000000

private theorem euclideanAtlas (M : Manifold) (h : Closed M) :
    ∃ S : SmoothManifold M.dim .euclidean M,
      IsSmoothMap M.presentation S id ∧ IsSmoothMap S M.presentation id := by
  apply SmoothManifolds.exists_boundaryless_euclidean_smoothManifold M.presentation
  apply eq_empty_of_forall_notMem
  intro x hx
  let c := chartAt (ModelSpace M.dim M.kind) x
  have hf := (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation c
    (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)).mp hx
  have hi : extChartAt M.model x x ∈ interior (range M.model) :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      (show x ∉ M.model.boundary M by simp [h.2])
  have hs : range M.model ⊆ modelSet M.dim M.kind := by
    rintro _ ⟨z,rfl⟩
    rw [M.inclusion]
    exact z.property
  apply (SmoothManifolds.mem_modelFace_iff_not_mem_interior (c x)).mp hf
  rw [← M.inclusion]
  exact interior_mono hs hi

private theorem finiteNerveCells {M : Manifold} {ι : Type} [Finite ι]
    (V : OpenCover M ι) :
    ∃ C : CWStructure (nerve V.sets).Realization, Finite (Σ n, C.toCellStructure.Cell n) := by
  obtain ⟨C, e, _⟩ := nerveCW V
  refine ⟨C, Finite.of_injective
    (fun c : Σ n, C.toCellStructure.Cell n => (e c.1 c.2).1.1) ?_⟩
  rintro ⟨n, a⟩ ⟨m, b⟩ hab
  change (e n a).1.1 = (e m b).1.1 at hab
  have heq : n = m := Nat.succ.inj
    ((e n a).2.symm.trans ((congrArg Finset.card hab).trans (e m b).2))
  subst m
  have : a = b := (e n).injective (Subtype.ext (Subtype.ext hab))
  rw [this]

theorem finiteGoodCover : Specs.IndexGeometry.GEO12.GoodCover.finiteGoodCover := by
  intro M hM κ W ho hc
  let : CompactSpace M := hM.1
  obtain ⟨S, hto, hfrom⟩ := euclideanAtlas M hM
  obtain ⟨g⟩ := P202.Geometry.SmoothMetrics.exists_metric S
  obtain ⟨D, ι, p, U, σ, ρ, hD, _, hcov, hlf, hconv, hcompact, href, _,
    hagree, hcon, hρ, hsub⟩ := Geo0702.exists_goodCover S g W ho hc
  let V : OpenCover M ι := ⟨U, fun i => (hconv i).1,
    fun i => ⟨p i, (hconv i).2.1⟩, hcompact, hlf, hcov⟩
  have : Finite ι := finite_univ_iff.mp
    ((hlf.finite_nonempty_inter_compact isCompact_univ).subset
      (fun i _ => ⟨p i, (hconv i).2.1, mem_univ _⟩))
  choose r hr using href
  obtain ⟨f, hf⟩ := Geo0702.Spin.CWEquiv.partitionMap S V ρ hρ hsub
  obtain ⟨k, hl, hr'⟩ := Geo0702.Spin.CWEquiv.modelHomotopies V σ hcon hagree f
    (fun x i hi => hsub i (subset_closure (show ρ i x ≠ 0 by rwa [← hf])))
  refine ⟨ι, V, r, ⟨inferInstance, S, g, D, p, σ, ρ, hto, hfrom, hD, hconv, hagree,
    ?_, hρ, hsub, Set.toFinite _, finiteNerveCells V, ⟨f, k, hl, hr'⟩, hf⟩, hr⟩
  exact fun s i hi => ⟨hcon s i hi, Geo0702.Spin.CWEquiv.intersectionContractible (hcon s i hi)⟩

theorem compatible : Specs.IndexGeometry.GEO12.GoodCover.compatible := by
  intro M N hM f κ τ W V ho hc vo vc
  let A : κ × τ → Set M := fun b => W b.1 ∩ f ⁻¹' V b.2
  have cov : (⋃ b, A b) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨k, hk⟩ := iUnion_eq_univ_iff.mp hc x
    obtain ⟨t, ht⟩ := iUnion_eq_univ_iff.mp vc (f x)
    exact ⟨(k,t), hk, ht⟩
  obtain ⟨ι, U, b, hm, hb⟩ := finiteGoodCover M hM A
    (fun j => (ho j.1).inter ((vo j.2).preimage f.continuous)) cov
  exact ⟨ι, U, fun i => (b i).1, fun i => (b i).2, hm,
    fun i => ⟨fun _ hx => (hb i hx).1, fun _ hx => (hb i hx).2⟩⟩

end IndexGeometry.GEO12.Support.GoodCover
