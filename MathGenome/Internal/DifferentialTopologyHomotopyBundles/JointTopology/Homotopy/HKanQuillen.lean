import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HKanQuillen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSimTests

open CategoryTheory HomotopicalAlgebra
universe u

namespace JointTopology.Homotopy.Equivariant.Simplicial

/-- The ordinary Kan–Quillen premise of TOP04 5.27 is a model structure
`M : ModelCategory SSet` together with `IsKanQuillen M`. -/
abbrev IsKanQuillen := Spec.IsKanQuillen.{u}

namespace IsKanQuillen

variable {M : ModelCategory SSet.{u}} (h : IsKanQuillen M)
  {X Y : SSet.{u}} (f : X ⟶ Y)

include h

theorem weak_iff : letI := M
    WeakEquivalence f ↔ realizationWeak f := by
  let _ := M
  exact (weakEquivalence_iff f).trans (h.1 f)

theorem fibration_iff_horns : letI := M
    Fibration f ↔ SSet.modelCategoryQuillen.J.rlp f := by
  let _ := M
  exact (fibration_iff f).trans (h.2.1 f)

theorem boundary_iff : letI := M
    SSet.modelCategoryQuillen.I.rlp f ↔ Fibration f ∧ WeakEquivalence f := by
  let _ := M
  exact (h.2.2 f).symm.trans (mem_trivialFibrations_iff f)

end IsKanQuillen

end JointTopology.Homotopy.Equivariant.Simplicial
