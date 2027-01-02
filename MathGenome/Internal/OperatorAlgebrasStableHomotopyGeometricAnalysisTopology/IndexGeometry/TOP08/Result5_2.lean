import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.PunctureGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.PunctureConnectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.PunctureCellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.PunctureHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups

noncomputable section
namespace IndexGeometry.TOP08.Puncture
open IndexGeometry.TOP08.Geometry Set Metric P202Specs.Topology
set_option maxHeartbeats 800000
variable {n : ℕ} {M : Space} (D : Disk n M)

lemma Disk.frontier_sc (hn : 3 ≤ n) : SimplyConnectedSpace (frontier D.body) := by
  cases n with
  | zero => omega
  | succ k =>
    have h : SimplyConnectedSpace (StandardSphere k) :=
      (P202.Topology.spheresSimplyConnected k (by omega)).2
    exact (D.chart.homeomorphOfImageSubsetSource (sphere_subset_closedBall.trans D.contains)
      (Homology.sphere_image D)).toHomotopyEquiv.simplyConnectedSpace_iff.mp h

lemma ambient_sc (hn : 3 ≤ n) (h : IsHomotopySphere n M) : SimplyConnectedSpace M :=
  h.2.2.some.simplyConnectedSpace_iff.mpr
    (P202.Topology.spheresSimplyConnected n (by omega)).2

variable {W B : Space}

lemma face_sc (hn : 3 ≤ n) (b : BoundaryMarking B W) {j : W → M}
    (hj : Topology.IsEmbedding j) (he : range (j ∘ b.incl) = frontier D.body) :
    SimplyConnectedSpace (range b.incl) := by
  apply (hj.homeomorphImage (range b.incl)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
  rw [← range_comp, he]
  exact D.frontier_sc hn

lemma identity_cover (X : Type) [TopologicalSpace X] : Covering (@id X) := by
  refine ⟨Function.surjective_id, fun x => ⟨univ, mem_univ _, isOpen_univ, ?_⟩⟩
  let s : CoveringSheet (@id X) univ := ⟨OpenPartialHomeomorph.refl X,rfl,rfl⟩
  exact ⟨{s}, Set.pairwise_singleton _ _, by simp [s]⟩

lemma face_equivalence (b : BoundaryMarking B W) [SimplyConnectedSpace W]
    [SimplyConnectedSpace (range b.incl)]
    (cw : LiftedTestSpec.cwPairType (range b.incl))
    (acyc : Homology.Acyclic (range b.incl)) : IsBoundaryEquivalence b := by
  let a : range b.incl := Classical.arbitrary _
  obtain ⟨g,l,r⟩ := (liftedTest (range b.incl) cw a
    (Function.bijective_of_subsingleton' _) id (identity_cover W)).mpr acyc
  let e : ContinuousMap.HomotopyEquiv (range b.incl) W := ⟨LiftedTest.inc _,g,l,r⟩
  exact ⟨b.embedding.2.toHomeomorph.toHomotopyEquiv.trans e,fun _ => rfl⟩

end IndexGeometry.TOP08.Puncture

namespace IndexGeometry.TOP08
open Puncture

/-- TOP-08, Lemma 5.2. Both equivalences have the prescribed boundary inclusions
as forward maps. -/
theorem twicePuncturedSphere : Puncture.statement := by
  intro n hn M h D E hd
  have sm := ambient_sc hn h
  obtain ⟨B,C,j,hj⟩ := geometry n hn M h sm D E hd
  have ⟨_,emb,im,left,right⟩ := hj
  have sw : SimplyConnectedSpace C.W := by
    apply emb.2.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr
    rw [im]
    exact connectivity n hn M h sm D E hd (D.frontier_sc hn) (E.frontier_sc hn)
  have si := face_sc D hn C.incoming emb.2 left
  have so := face_sc E hn C.outgoing emb.2 right
  obtain ⟨ci,co⟩ := cellular B C
  obtain ⟨hi,ho⟩ := Puncture.Homology.boundaryAcyclic n hn M h D E hd B C j hj
  exact ⟨B,C,j,hj,sw,face_equivalence C.incoming ci hi,face_equivalence C.outgoing co ho⟩

end IndexGeometry.TOP08
