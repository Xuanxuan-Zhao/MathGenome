import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT

noncomputable section
open TopologicalSpace
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

def testAction : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ N : ℕ, ∃ T : ∀ m : ℤ, Chain N m →+ Current (⊤ : Opens (E N)) m,
      ∀ m : ℤ,
        (∀ A : Chain N m, boundary (boundary A) = 0 ∧
          norm (boundary A) ≤ norm A ∧ T (m-1) (boundary A) = currentBoundary (T m A)) ∧
        (∀ P : PolyhedralChain N m, T m (embed P) = P.val) ∧
        (∀ α : IntegerFlatMetric.Test N m, Continuous (fun A => T m A α) ∧
          ∀ A, |T m A α| ≤ (norm A).toReal * IntegerFlatMetric.testBound α) ∧
        ∀ K : Set (E N), IsChainBox K → ∀ A ∈ inSet K m, currentSupport (T m A) ⊆ K

end A056.Flat.Spec
