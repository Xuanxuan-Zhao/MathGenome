import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatTestAction
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open TopologicalSpace
open scoped ENNReal
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

def relaxation : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ N : ℕ, ∃ T : ∀ m : ℤ, Chain N m →+ Current (⊤ : Opens (E N)) m,
      ∀ m : ℤ,
        (∀ P : PolyhedralChain N m, T m (embed P) = P.val ∧
          mass (embed P) = polyhedralMass P) ∧
        (∀ α : IntegerFlatMetric.Test N m, Continuous (fun A => T m A α)) ∧
        LowerSemicontinuous (mass (N := N) (m := m)) ∧
        ∀ A : Chain N m,
          (∀ B, mass (A + B) ≤ mass A + mass B) ∧
          (mass A < ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ P : PolyhedralChain N m,
            norm (embed P - A) < ε ∧ polyhedralMass P < mass A + ε ∧
            mass A < polyhedralMass P + ε) ∧
          norm A ≤ mass A ∧ currentMass (T m A) ≤ mass A ∧
          T (m-1) (boundary A) = currentBoundary (T m A) ∧
          (normalMass A < ∞ → IsNormalCurrent (T m A))

end A056.Flat.Spec
