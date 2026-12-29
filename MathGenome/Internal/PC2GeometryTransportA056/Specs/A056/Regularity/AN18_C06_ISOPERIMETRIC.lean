import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridSweep
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT

noncomputable section
open scoped ENNReal
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

/-- The filling belongs to a box subgroup within the indicated Euclidean
distance of the prescribed approximation box. -/
def isoperimetric : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℤ), 1 ≤ m → m < (N : ℤ) →
    ∀ K : Set (E N), IsChainBox K → ∀ B ∈ inSet K m, mass B < ∞ → boundary B = 0 →
    ∃ S : Chain N (m+1),
      (add_sub_cancel_right m 1 ▸ boundary S : Chain N m) = B ∧
      mass S ≤ ENNReal.ofReal C * mass B ^ (1 + 1 / (m : ℝ)) ∧
      ∃ J, IsChainBox J ∧ J ⊆ GridSweep.nearby (C * (mass B).toReal ^ (1 / (m : ℝ))) K ∧
        S ∈ inSet J (m+1)

end A056.Flat.Spec
