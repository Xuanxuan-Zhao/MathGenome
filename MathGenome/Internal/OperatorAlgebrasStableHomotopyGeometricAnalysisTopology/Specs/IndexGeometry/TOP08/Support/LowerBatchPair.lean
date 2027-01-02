import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedLowerLinks

namespace IndexGeometry.TOP08.LowerBatchPairSpec
open JointTopology Set
open P202Specs.SpheresDisks JointTopology.DiskCopies
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.DiskSpec

def statement : Prop :=
  ∀ {d n : ℕ}, 5 ≤ d → 0 < n →
  ∀ (L : HandleData.Closed.{0} d), ConnectedSpace L.X →
  let q := d+1-2
  ∀ (a : Fin n → Framing L 2 q) (r : Fin n → HandleData.Sphere q)
    (e : Fin n → C(disk 2,L.X)) (R : ∀ i, PairedLowerSpec.RoundFoot (a i) (r i) (e i)),
    (Pairwise fun i j => Disjoint (range (R i).chart) (range (R j).chart)) →
    ∃ (N : HandleData.Closed.{0} d) (C : Cobordism L N)
      (I : Cobordism L L) (K : Cobordism N N) (_ : Cylinder I) (u : Cylinder K)
      (j : I.W.X → C.W.X) (g : K.W.X → C.W.X)
      (ms : List (Mark L C.W 2 q)) (bs : List (Mark N C.W q 2))
      (_ : Batch I.outgoing 2 q C.outgoing j ms)
      (_ : Batch K.outgoing q 2 C.incoming g bs)
      (lo : Fin n ≃ {m // m ∈ ms}) (back : Fin n ≃ {m // m ∈ bs}),
      (∀ x, u.j (x,1) = K.outgoing.map x) ∧
      j ∘ I.incoming.map = C.incoming.map ∧
      g ∘ K.incoming.map = C.outgoing.map ∧
      (∀ i, (lo i).val.1 = a i) ∧
      ∀ i z, C.outgoing.map ((back i).val.1.a z) = (lo i).val.2 (free z)

end IndexGeometry.TOP08.LowerBatchPairSpec
