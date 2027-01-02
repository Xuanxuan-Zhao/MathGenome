import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixPairedTrace

namespace IndexGeometry.TOP08.UpperFootClearance
open JointTopology JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence Set

def clearType : Prop :=
  ∀ {d : ℕ}, 5 ≤ d → ∀ {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C 2) (n : ℕ) (k : Fin n ≃ {m // m ∈ blocks T.upper})
    (O : Set T.middle.X), IsOpen O → O.Nonempty →
    ∃ V : Set T.middle.X, IsOpen V ∧ V.Nonempty ∧ V ⊆ O ∧
    ∃ H : HandleLayer T.intermediate.outgoing C.outgoing 3 (d-2),
      H.old ∘ T.intermediate.incoming.map = C.incoming.map ∧
      (∀ m ∈ H.marks, Disjoint (range m.1.a) V) ∧
      ∃ k' : Fin n ≃ {m // m ∈ blocks H}, ∀ j,
        ∃ h : C(Surface 2 × unitInterval,T.middle.X),
          (∀ x : Surface 2, h (x,0) = (k j).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)) ∧
          (∀ x : Surface 2, h (x,1) = (k' j).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))

end IndexGeometry.TOP08.UpperFootClearance
