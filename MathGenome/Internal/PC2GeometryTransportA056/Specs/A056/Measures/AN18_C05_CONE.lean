import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps

namespace A056.ConeSpec

/-- In degree zero the signed total is the action on a test function
equal to one on the compact support. The empty tuple evaluates a scalar
covector. Boundary equality is given on arbitrary tests. -/
def filling : Prop :=
  ∀ {N : ℕ} {m : ℤ} {a : E N} {R : ℝ} {C : AmbientCurrent N m},
    0 ≤ m → 0 ≤ R → CompactNormal C → currentSupport C ⊆ Metric.closedBall a R →
    currentBoundary C = 0 →
    (m = 0 → ∀ α : AmbientTest N m,
      (∀ x ∈ currentSupport C, α x (fun _ => 0) = 1) → C α = 0) →
    ∃ S : AmbientCurrent N (m+1), CompactNormal S ∧
      currentSupport S ⊆ Metric.closedBall a R ∧
      (∀ α : AmbientTest N m, S (formD ⊤ m α) = C α) ∧
      (currentMass S).toReal ≤ R * (currentMass C).toReal / ((m : ℝ) + 1) ∧
      (IsIntegerRectifiable C → IsIntegerRectifiable S)

end A056.ConeSpec
