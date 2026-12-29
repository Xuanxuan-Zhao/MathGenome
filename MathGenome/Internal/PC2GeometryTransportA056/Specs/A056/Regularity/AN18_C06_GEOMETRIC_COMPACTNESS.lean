import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_REALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GeometricClosure

open Filter Topology
open scoped ENNReal

namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

/-- Federer–Fleming compactness. The same extension of polyhedral evaluation
realizes the sequence, its limit and their boundaries in a common box. -/
def geometricCompactness : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ R : ∀ m : ℤ, Chain N m →+ AmbientCurrent N m,
  ∀ m : ℤ,
    (∀ P : PolyhedralChain N m, R m (embed P) = P.val) ∧
    (∀ α : AmbientTest N m, Continuous (fun A => R m A α)) ∧
    ∀ (K : Set (E N)) (S : ℕ → AmbientCurrent N m) (C : ℝ≥0∞),
      IsCompact K → (∀ j, currentSupport (S j) ⊆ K) →
      (∀ j, IsIntegralCurrent (S j)) → C < ∞ →
      (∀ j, currentMass (S j) ≤ C ∧ currentMass (currentBoundary (S j)) ≤ C) →
      ∃ (φ : ℕ → ℕ) (T : AmbientCurrent N m), StrictMono φ ∧
        IsIntegralCurrent T ∧ currentSupport T ⊆ K ∧
        currentWeaklyConverges atTop (S ∘ φ) T ∧
        currentMass T ≤ liminf (fun j => currentMass (S (φ j))) atTop ∧
        currentMass (currentBoundary T) ≤
          liminf (fun j => currentMass (currentBoundary (S (φ j)))) atTop ∧
        ∃ J, IsChainBox J ∧ K ⊆ J ∧
          let realizes := fun (A : Chain N m) (U : AmbientCurrent N m) =>
            A ∈ inSet J m ∧ R m A = U ∧ mass A = currentMass U ∧
            boundary A ∈ inSet J (m-1) ∧ R (m-1) (boundary A) = currentBoundary U ∧
            mass (boundary A) = currentMass (currentBoundary U)
          ∃ (A : ℕ → Chain N m) (B : Chain N m),
            (∀ j, realizes (A j) (S j)) ∧ realizes B T ∧
            Tendsto (A ∘ φ) atTop (𝓝 B) ∧
            Tendsto (fun j => boundary (A (φ j))) atTop (𝓝 (boundary B))

end A056.Flat.Spec
