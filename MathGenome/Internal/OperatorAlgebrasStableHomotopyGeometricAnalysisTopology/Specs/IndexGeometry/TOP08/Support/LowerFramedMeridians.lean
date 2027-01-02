import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedLowerLinks

noncomputable section
namespace IndexGeometry.TOP08.LowerFramedMeridians
open JointTopology Set PairedLowerSpec
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks

def statement : Prop :=
  ∀ {d n : ℕ}, 5 ≤ d → 0 < n →
  ∀ {L N : HandleData.Closed.{0} d} {I : Cobordism L L} {C : Cobordism L N}
    (P : HandleLayer I.outgoing C.outgoing 2 (d+1-2))
    (lo : Fin n ≃ {m // m ∈ P.marks}) (b : Fin n → Framing N (d+1-2) 2),
    (∀ i z, P.outgoing.map ((b i).a z) = (lo i).val.2 (free z)) →
  ∀ (r : Fin n → HandleData.Sphere (d+1-2)) (e : Fin n → C(disk 2,L.X))
    (R : ∀ i, RoundFoot (lo i).val.1 (r i) (e i)),
    (Pairwise fun i j => Disjoint (range (R i).chart) (range (R j).chart)) →
  ∃ (J : Fin n → PairedLowerSpec.Double) (t : Fin n → C(Surface 2,N.X)),
    (∀ i x, P.outgoing.map (t i ((J i).outside x)) =
      P.beforeStrip (I.outgoing.map (e i x))) ∧
    (∀ i x, P.outgoing.map (t i ((J i).inside x)) =
      (lo i).val.2 (OneLayer.coord 2 x,SHemisphere.edge (r i))) ∧
    ∃ a : Fin n → Framing N 3 (d-3+1),
      (Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) ∧
      ∀ i, ∃ H : C(unitInterval × Surgery.S 2,N.X),
        (∀ x : Surface 2, H (0,P202.SpheresDisks.diskBoundaryHomeomorph 3 x) = t i x) ∧
        ∀ z, H (1,z) = (a i).a (⟨z.val,mem_sphere_zero_iff_norm.mp z.property⟩,
          Surgery.center (d-3))

end IndexGeometry.TOP08.LowerFramedMeridians
