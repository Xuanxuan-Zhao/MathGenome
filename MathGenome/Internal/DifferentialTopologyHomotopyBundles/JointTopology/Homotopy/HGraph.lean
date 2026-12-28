import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HGraph
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation
import Batteries.Tactic.OpenPrivate

open P202.Cellular P202.Topology P202Specs.Topology
open KTheoryFoundations.Topology
open private edgeDiskPoint_boundary from MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GraphFundamentalGroup
open private disk_pathConnected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

universe u
namespace JointTopology
variable {X : Type u} [TopologicalSpace X] [CWStructure X]

/-- Compress points and paths separately so the empty skeleton is excluded
without a dimension bound on the whole complex. -/
theorem oneSkeletonConnected [ConnectedSpace X] : ConnectedSpace (OneSkeleton X) := by
  let := cw_pathConnectedSpace (X := X)
  have hs : skeleton X ↑(1 : ℕ) = OneSkeleton X := skeletonIndexing 1
  have hne : Nonempty (OneSkeleton X) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨g, hg, _⟩ := diskIntoSkeleton 1 0 (by decide) (ContinuousMap.const _ x) (by
      intro z
      have hz := z.property
      rw [Metric.mem_sphere, Subsingleton.elim z.val 0, dist_self] at hz
      exact absurd hz zero_ne_one)
    rw [hs] at hg
    let o : Disk 0 := ⟨0, by simp⟩
    exact ⟨⟨g o, hg ⟨o,rfl⟩⟩⟩
  refine { toNonempty := hne, toPreconnectedSpace := ?_ }
  apply preconnectedSpace_of_forall_constant
  intro b hb x y
  let p := PathConnectedSpace.somePath x.val y.val
  let f : C(Disk 1, X) := ⟨p ∘ edgeDiskParameter, p.continuous.comp edgeDiskParameter_continuous⟩
  have left : f (edgeDiskPoint 0) = x.val := by simp [f,p]
  have right : f (edgeDiskPoint 1) = y.val := by simp [f,p]
  obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton 1 1 le_rfl f (by
    intro z
    rw [hs]
    rcases diskOne_boundary_cases z with h | h
    · rw [h,left]; exact x.property
    · rw [h,right]; exact y.property)
  rw [hs] at hg
  let q : C(Disk 1, OneSkeleton X) := ⟨fun t => ⟨g t,hg ⟨t,rfl⟩⟩, g.continuous.subtype_mk _⟩
  have q0 : q (edgeDiskPoint 0) = x :=
    Subtype.ext ((H.fst_eq_snd ⟨⟨_,edgeDiskPoint_boundary false⟩,rfl⟩).symm.trans left)
  have q1 : q (edgeDiskPoint 1) = y :=
    Subtype.ext ((H.fst_eq_snd ⟨⟨_,edgeDiskPoint_boundary true⟩,rfl⟩).symm.trans right)
  let := disk_pathConnected 1
  rw [← q0, ← q1]
  exact PreconnectedSpace.constant inferInstance (hb.comp q.continuous)

open P202.Topology.OneSkeletonGraph

/-- Apply the chosen-tree basis on the skeletal CW structure and transfer
its labels back to the original cells before imposing the attaching words. -/
theorem cwPresentation : HGraphSpec.cwPresentation.{u} := by
  intro Y _ _ h y
  let := oneSkeletonConnected (X := Y)
  let := OneSkeletonGraph.cw (X := Y)
  let := cw_pathConnectedSpace (X := Y)
  let := cw_pathConnectedSpace (X := OneSkeleton Y)
  have graph := oneSkeleton_isGraph (X := Y)
  obtain ⟨T,hT,hmax⟩ := graph_spanningTree_exists graph
  obtain ⟨r⟩ := graphVertex_nonempty graph
  obtain ⟨p,F,hp,hF⟩ := chosenTreeBasis graph T hT r
  let z := PartialSkeletonAttachment.spherePoint 2 (by decide)
  obtain ⟨η⟩ := euclideanBoundaryCircleFundamentalGroup z
  let D : OneSkeletonPresentation Y y := {
    connected := inferInstance
    tree := ambientTree T
    spanning := spanning T hT
    maximal := OneSkeletonGraph.maximal T hmax
    root := vertexEquiv r
    basepath := PathConnectedSpace.somePath _ _
    paths := fun v => p (vertexEquiv.symm v)
    paths_in_tree := fun v t => (carrier_iff T _).mp (hp _ t)
    freeEquiv := (FreeGroup.freeGroupCongr (complementEquiv T)).trans F
    on_edge := fun e => hF (complementEquiv T e)
    sphereBasepoint := z
    sphereEquiv := η
    cellPaths := fun _ => PathConnectedSpace.somePath _ _
  }
  exact ⟨D, cwPresentationOfOneSkeletonData D⟩

end JointTopology
