import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SUnitCoverData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerLift
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.JordanBrouwer
import Batteries.Tactic.OpenPrivate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.UnitCoverData
open Incidence Homotopy.HCover.Spec P202Specs.Topology.SubgroupCover
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple

open private JointTopology.LayerRetract.compactCut from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

private theorem localContractions {n : ℕ} (W : Body.{0} n) :
    StronglyLocallyContractibleSpace W.X := by
  let : StronglyLocallyContractibleSpace (SmoothManifolds.ModelSpace n W.kind) :=
    P202.JordanBrouwer.convex_stronglyLocallyContractible
      (SmoothManifolds.convex_modelSet n W.kind)
  apply P202.JordanBrouwer.local_stronglyLocallyContractible
  intro x
  let A := W.smooth.topologicalManifold
  obtain ⟨e,_,hx⟩ := A.covers x
  refine ⟨e.source,e.open_source,hx,?_⟩
  let := e.open_target.stronglyLocallyContractibleSpace
  exact e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace

private theorem semi {X : Type} [TopologicalSpace X] [StronglyLocallyContractibleSpace X] :
    P202Specs.Topology.SemilocallySimplyConnected X := by
  intro x
  obtain ⟨U,⟨hU,hc⟩,_⟩ := (contractible_basis x).mem_iff.mp Filter.univ_mem
  refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,?_⟩
  intro a ha
  let y : U := ⟨x,mem_of_mem_nhds hU⟩
  let b : Path y y :=
    ⟨⟨fun t => ⟨a t, interior_subset (ha t)⟩,a.continuous.subtype_mk _⟩,
      Subtype.ext a.source,Subtype.ext a.target⟩
  have h : a.Homotopic (Path.refl x) :=
    (SimplyConnectedSpace.paths_homotopic b (Path.refl y)).map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))
  exact congrArg P202Specs.Topology.ofClass (Quotient.sound h)

theorem existsLifts : statement := by
  intro L M C hC T i m
  let := localContractions C.W
  let : PathConnectedSpace C.W.X := pathConnectedSpace_iff_connectedSpace.mpr hC
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨base⟩ := (inferInstance : Nonempty C.W.X)
  have hsemi := semi (X := C.W.X)
  let : SimplyConnectedSpace (Total base) :=
    (Homotopy.HCover.universalCover.{0,0} C.W.X hsemi base).2.1
  have hp := (Surgery.SDeckAction.universalDeck hsemi base).1
  refine ⟨base,hp,inferInstance,?_⟩
  intro j V A S
  have sub : A ⊆ V := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨T.lower.afterStrip x,rfl⟩
  let p : Total base → C.W.X := endpoint ⊥
  have he : DegreewiseShortExact S :=
    P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact ℤ
      (show stageSet p (range id) A ⊆ stageSet p (range id) V from fun _ hx => sub hx)
  have hu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1
  have hc := JointTopology.LayerRetract.compactCut T.lower.handles T.initial.compact
  have hs := (LayerRetract.stripMotion T.lower.extension (.inl hc)).1
  have hi := ((LayerRetract.batchMotion T.lower.handles).1.2.1 i.val i.property).1
  have hj : IsEmbedding (j ∘ i.val.2) :=
    (hu.1.isEmbedding.comp hs.isEmbedding).comp hi.isEmbedding
  obtain ⟨l,cl,pl⟩ := (LayerLift.copies hp hj).1
  refine ⟨he,l,cl,pl,?_⟩
  have hm := hu.2.1 m.val m.property
  obtain ⟨r,cr,pr⟩ := (LayerLift.copies hp hm.1.isEmbedding).1
  let f := r ∘ axis 2 1 ∘ OneLayer.coord 2
  have cf : Continuous f := cr.comp
    ((show Continuous (axis 2 1) from continuous_id.prodMk continuous_const).comp
      (show Continuous (OneLayer.coord 2) from continuous_subtype_val.subtype_mk _))
  have pf (x) : p (f x) = m.val.2 (axis 2 1 (OneLayer.coord 2 x)) := congrFun pr _
  refine ⟨⟨TopCat.ofHom ⟨fun x => ⟨f x, p (f x),rfl⟩,cf.subtype_mk _⟩,?_⟩,pf⟩
  intro x hx
  change p (f x) ∈ V
  rw [pf]
  let z := ((⟨x.val,hx⟩ : HandleData.Sphere 2),(⟨0,by simp⟩ : HandleData.Disk 1))
  exact ⟨T.intermediate.outgoing.map (m.val.1.a z),(hm.2 _ _).mpr ⟨z,rfl,rfl⟩⟩

end JointTopology.UnitCoverData
