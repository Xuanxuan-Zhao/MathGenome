import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Covers

namespace PC2D1.TOP01.DimValue
open TopologicalSpace
universe u v
variable (X : Type u) [TopologicalSpace X]

namespace Impl
abbrev DimLE (n : ℕ) := DimValue.DimLE X n
noncomputable abbrev Dim [MetrizableSpace X] [CompactSpace X] := DimValue.Dim X
end Impl

theorem orderLE_iff_multiplicity {ι : Type v} [Fintype ι] (U : ι → Opens X) (r : ℕ) :
    Covers.OrderLE (fun i => (U i : Set X)) r ↔
      ∀ x, JointGeometry.openCoverMultiplicity X U x ≤ r := by
  exact Covers.orderLE_iff_card (fun i => (U i : Set X)) r

variable [MetrizableSpace X] [CompactSpace X]

@[simp] theorem dim_empty [IsEmpty X] : Dim X = ((-1 : ℤ) : WithTop ℤ) := by
  unfold Dim
  exact dif_neg (not_nonempty_iff.mpr inferInstance)

theorem dim_nonempty [Nonempty X] :
    Dim X = WithTop.map Int.ofNat (JointGeometry.coveringDimension X) := by
  unfold Dim
  exact dif_pos (inferInstance : Nonempty X)

theorem dimLE_iff [Nonempty X] (n : ℕ) :
    DimLE X n ↔ JointGeometry.coveringDimensionLE X n := Iff.rfl

end PC2D1.TOP01.DimValue
