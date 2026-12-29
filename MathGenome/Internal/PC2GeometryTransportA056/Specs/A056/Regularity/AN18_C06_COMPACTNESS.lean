import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatTestAction

noncomputable section
open Filter Topology TopologicalSpace
open scoped ENNReal
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

/-- The sign condition makes negative real sublevels empty even though
the relaxed mass takes values in the extended nonnegative reals. -/
def compactness : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ T : ∀ m : ℤ, Chain N m →+ Current (⊤ : Opens (E N)) m,
    ∀ m : ℤ,
      (∀ P : PolyhedralChain N m, T m (embed P) = P.val) ∧
      (∀ K : Set (E N), IsChainBox K → ∀ b : ℝ,
        IsCompact {A : Chain N m | A ∈ inSet K m ∧ 0 ≤ b ∧ normalMass A ≤ ENNReal.ofReal b}) ∧
      ∀ (A : ℕ → Chain N m) (B : Chain N m), Tendsto A atTop (𝓝 B) →
        Tendsto (fun i => boundary (A i)) atTop (𝓝 (boundary B)) ∧
        ∀ α : IntegerFlatMetric.Test N m,
          Tendsto (fun i => T m (A i) α) atTop (𝓝 (T m B α))

end A056.Flat.Spec
