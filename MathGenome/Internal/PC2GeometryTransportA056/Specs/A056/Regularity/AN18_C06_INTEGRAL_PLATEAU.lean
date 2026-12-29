import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData

namespace A056.Flat.Spec

/-- Geometric Plateau problem. For a zero-cycle the action on a scalar
test equal to one on its support is its signed total coefficient. -/
def integralPlateau : Prop :=
  ∀ {N : ℕ} {m : ℤ} {B : AmbientCurrent N (m-1)},
    1 ≤ m → m ≤ N → IsCompact (currentSupport B) → IsIntegralCurrent B →
    currentBoundary B = 0 →
    (m = 1 → ∀ α : AmbientTest N (m-1),
      (∀ x ∈ currentSupport B, α x (fun _ => 0) = 1) → B α = 0) →
    ∃ T : AmbientCurrent N m, IsCompact (currentSupport T) ∧
      IsIntegralCurrent T ∧ currentBoundary T = B ∧
      ∀ S : AmbientCurrent N m, IsCompact (currentSupport S) →
        IsIntegralCurrent S → currentBoundary S = B → currentMass T ≤ currentMass S

end A056.Flat.Spec
