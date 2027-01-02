import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchData

namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place
open JointTopology HandleData HandleOrder

def joinSpec : Prop :=
  ∀ {d k q : ℕ} {A M B : Closed.{0} d}
    {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
    {r s : ℕ} {f : A.X → M.X → Prop} {g : M.X → B.X → Prop}
    (cut : Cut L R C) (l : Batch k q L r f) (h : Batch k q R s g)
    (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)),
    BatchModel l → BatchModel h → BatchModel (.join cut l h apart)

end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place
