import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRelaxation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData

open scoped ENNReal
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

/-- The continuous extension of evaluation separates box chains, even across
different boxes, and realizes compact integer rectifiable currents isometrically
for mass, including the boundary in the integral case. -/
def rectifiableEmbedding : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ R : ∀ m : ℤ, Chain N m →+ AmbientCurrent N m,
  ∀ m : ℤ,
    (∀ P : PolyhedralChain N m, R m (embed P) = P.val) ∧
    (∀ α : AmbientTest N m, Continuous (fun A => R m A α)) ∧
    (∀ K J, IsChainBox K → IsChainBox J →
      ∀ A ∈ inSet K m, ∀ B ∈ inSet J m, R m A = R m B → A = B) ∧
    ∀ T : AmbientCurrent N m, IsCompact (currentSupport T) →
      IsIntegerRectifiable T → currentMass T < ∞ →
      ∃ K, IsChainBox K ∧ currentSupport T ⊆ K ∧
        ∃ A ∈ inSet K m, R m A = T ∧ mass A = currentMass T ∧
          (IsIntegralCurrent T → boundary A ∈ inSet K (m-1) ∧
            R (m-1) (boundary A) = currentBoundary T ∧
            mass (boundary A) = currentMass (currentBoundary T))

end A056.Flat.Spec
