import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceIntervals
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddTrackLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace IndexGeometry.TOP08.OddTrackLift
open IndexGeometry.TOP08.Geometry IntersectionSpec JointTopology.Homotopy HCover.Spec
open P202Specs.Topology SubgroupCover P202.Topology.SubgroupCoverConstruction
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem cylinder {P Z : Space} (S : FramedSumSpec.Sphere P)
    (e : Z ≃ₜ unitInterval × P) : SimplyConnectedSpace Z := by
  let u := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (P.dim+1) => ℝ)).toHomeomorph
  have hs : IsSimplyConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (P.dim+1))) 1) :=
    (P202.Topology.spheresSimplyConnected P.dim (by have := S.pos; omega)).2
  have hr : range S.radial = u '' Metric.sphere 0 1 := by
    rw [S.onto, ← Homeomorph.preimage_symm]
    ext v
    rw [mem_preimage,Metric.mem_sphere,dist_zero_right]
    change (∑ i, ((u.symm v).ofLp i)^2) = 1 ↔ ‖u.symm v‖ = 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg (u.symm v)]
  let : SimplyConnectedSpace (range S.radial) := by
    rw [hr]
    exact u.isSimplyConnected_image.mpr hs
  let : SimplyConnectedSpace P := S.emb.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨i⟩ := ContractibleSpace.hequiv_unit unitInterval
  exact ((e.toHomotopyEquiv.trans (i.prodCongr (ContinuousMap.HomotopyEquiv.refl P))).trans
    (Homeomorph.uniqueProd Unit P).toHomotopyEquiv).simplyConnectedSpace

private theorem localPaths (Z : Space) : LocallyPathConnectedSpace Z := by
  let V := SmoothManifolds.ModelData.ModelSpace Z.dim Z.kind
  let : LocallyPathConnectedSpace (range Z.model) := Z.model.convex_range.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace V :=
    Z.model.isClosedEmbedding.isEmbedding.toHomeomorph.symm.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace V Z

open Path.Homotopic.Quotient

variable {Z N M : Space} {b : M} {a : Z} [SimplyConnectedSpace Z]

private def travel (F : C(Z,N)) (a z : Z) : PathClass (F a) (F z) :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a z)).map F

private theorem extendTravel (F : C(Z,N)) (a z w : Z) (p : Path z w) :
    (travel F a z).trans (.mk (p.map F.continuous)) = travel F a w := by
  have h := SimplyConnectedSpace.paths_homotopic
    ((PathConnectedSpace.somePath a z).trans p) (PathConnectedSpace.somePath a w)
  have h' := h.map F
  rw [Path.map_trans] at h'
  exact (mk_trans _ _).symm.trans (Path.Homotopic.Quotient.eq.mpr h')

/-- Start with the chosen path to F a and extend along the image of any path from a. -/
private def follow (F : C(Z,M)) (d : PathClass b (F a)) (z : Z) : Total b :=
  mkClass ⊥ (d.trans (travel F a z))

private theorem follow_cont (F : C(Z,M)) (d : PathClass b (F a)) :
    Continuous (follow F d) := by
  let := localPaths Z
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨x,u,U,hU,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hm : F z ∈ U := sheet_endpoint_mem ⊥ u hz
  apply mem_of_superset (pathComponentIn_mem_nhds ((hU.1.preimage F.continuous).mem_nhds hm))
  rintro w ⟨p,hp⟩
  change follow F d w ∈ sheet ⊥ u U
  rw [← sheet_recenter ⊥ u (d.trans (travel F a z)) hz]
  refine ⟨p.map F.continuous,hp,?_⟩
  rw [trans_assoc,extendTravel]
  rfl

/-- The unique deck element comparing two lifts is locally constant on the cylinder. -/
private theorem uniqueLift (L K : Z → Total b) (hL : Continuous L) (hK : Continuous K)
    (eq : ∀ z, down (L z) = down (K z)) (init : L a = K a) (z : Z) : L z = K z := by
  have ex (x : Z) : ∃! g : Pi1 M b, prepend g (L x) = K x :=
    HCover.simplyTransitive _ _ (eq x)
  choose g hg using fun x => (ex x).exists
  have lc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have loc (q : Total b) : ∃ V ∈ 𝓝 q, InjOn (@down M b) V := by
      obtain ⟨⟨y,v⟩,rfl⟩ := (HCover.identification b).2 q
      obtain ⟨U,hy,hU⟩ := DoubleTraceIntervals.sheetNeighborhood (M := M) y
      exact ⟨_,(sheet_isOpen ⊥ v hU hy).mem_nhds (center_mem_sheet ⊥ v hy),
        (sheet_bijOn ⊥ v hU hy).2.1⟩
    obtain ⟨V,hV,inj⟩ := loc (K x)
    have cont := ((HCover.action (b := b)).2.2.2 (g x)).comp hL
    have mem : V ∈ 𝓝 (prepend (g x) (L x)) := by rw [hg]; exact hV
    filter_upwards [(cont.tendsto x) mem, (hK.tendsto x) hV] with y hy hy'
    exact (ex y).unique (hg y) (inj hy hy' (eq y))
  have one := (ex a).unique (hg a) (((HCover.action (b := b)).1 _).trans init)
  have hz := hg z
  rwa [lc.apply_eq_of_preconnectedSpace z a,one,(HCover.action (b := b)).1] at hz

private theorem represent (F : C(Z,M)) (K : Z → Total b) (hK : Continuous K)
    (eq : ∀ z, F z = down (K z)) (a : Z) :
    ∃ d : Path b (F a), ∀ z, follow F (.mk d) z = K z := by
  have rep (q : Total b) (y : M) (h : y = down q) :
      ∃ d : Path b y, mkClass ⊥ (.mk d) = q := by
    subst y
    obtain ⟨⟨x,u⟩,rfl⟩ := (HCover.identification b).2 q
    induction u using Path.Homotopic.Quotient.ind with
    | mk p => exact ⟨p,rfl⟩
  obtain ⟨d,hd⟩ := rep (K a) _ (eq a)
  refine ⟨d,uniqueLift (a := a) _ _ (follow_cont F (.mk d)) hK eq ?_⟩
  have triv : travel F a a = .refl (F a) := by
    have hh := SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath a a) (Path.refl a)
    exact Path.Homotopic.Quotient.eq.mpr (hh.map F)
  unfold follow
  rw [triv,trans_refl,hd]

/-- Project a labelled pair of paths, then prefix both with d. Conjugating the projected
loop by d makes its inverse tail cancel the prefix of the second path. -/
private theorem transport {c x y : N} (π : C(N,M)) (d : Path b (π c))
    (v : PathClass c x) (u : PathClass c y) (g : Pi1 N c)
    (h : prepend g (mkClass ⊥ v) = mkClass ⊥ u) :
    prepend (changeBasepoint d ((⟨π,rfl⟩ : PointedMap N M c (π c)).induced g))
      (mkClass ⊥ ((Path.Homotopic.Quotient.mk d).trans (v.map π))) =
      mkClass ⊥ ((Path.Homotopic.Quotient.mk d).trans (u.map π)) := by
  rw [HCover.prependClass] at h
  have he : (⟨x,(pathClass g).trans v⟩ : Σ z : N, PathClass c z) = ⟨y,u⟩ :=
    (HCover.identification c).1 h
  let push (q : Σ z : N, PathClass c z) : Total b :=
    mkClass ⊥ ((Path.Homotopic.Quotient.mk d).trans (q.2.map π))
  have hp := congrArg push he
  have concat (p : PathClass c c) (q : PathClass c x) :
      (p.trans q).map π = (p.map π).trans (q.map π) := by
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
      induction q using Path.Homotopic.Quotient.ind with | mk q =>
        exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q π.continuous)
  change mkClass ⊥ ((Path.Homotopic.Quotient.mk d).trans (((pathClass g).trans v).map π)) =
    mkClass ⊥ ((Path.Homotopic.Quotient.mk d).trans (u.map π)) at hp
  rw [concat] at hp
  have hind : pathClass ((⟨π,rfl⟩ : PointedMap N M c (π c)).induced g) =
      (pathClass g).map π := by
    rw [P202.Topology.induced_pathClass]
    exact cast_rfl_rfl _
  rw [HCover.prependClass,P202.Topology.changeBasepoint_pathClass,hind,mk_symm,
    trans_assoc,P202.Topology.class_symm_trans_cancel,trans_assoc]
  exact hp

/-- Lift the track and recover the spatial deck labels using the given based lift. -/
theorem liftTrack : OddTrackLiftSpec.liftTrack := by
  intro P S Z N M e b π F H h
  let : SimplyConnectedSpace Z := cylinder S e
  let a : Z := Classical.arbitrary Z
  obtain ⟨d,hd⟩ := represent (π.comp F) (H ∘ e) (H.continuous.comp e.continuous) h a
  let U : C(Z,Total (F a)) :=
    ⟨follow F (.refl (F a)),follow_cont F (.refl (F a))⟩
  let f : PointedMap N M (F a) (π (F a)) := ⟨π,rfl⟩
  refine ⟨F a,U,(changeBasepoint d).toMonoidHom.comp f.induced,fun _ => rfl,?_⟩
  intro z w g hg
  change prepend g (mkClass ⊥ ((Path.Homotopic.Quotient.refl (F a)).trans (travel F a w))) =
    mkClass ⊥ ((Path.Homotopic.Quotient.refl (F a)).trans (travel F a z)) at hg
  rw [refl_trans,refl_trans] at hg
  change prepend _ ((H ∘ e) w) = (H ∘ e) z
  rw [← hd,← hd]
  exact transport π d (travel F a w) (travel F a z) g hg

end IndexGeometry.TOP08.OddTrackLift
