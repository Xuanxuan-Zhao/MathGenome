import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBlockGeometry
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Structures
open HandleOrder in
def normalizeSpec : Prop :=
  ∀ {d} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs),
    ∃ (c : ℕ → ℕ) (D : Schedule (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ c),
      SmoothSchedule D ∧ orderedList d c = xs ∧
      strip J.left p.a ⊆ range D.initial.map ∧
      strip J.right p.b ⊆ range (D.after (Fin.last (d+1))).map ∧
      Labels.ordered D (range p.embed) p.layers p.embed
end IndexGeometry.TOP08.HandleBlockGeometry
