import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.PrimeWitness

/-! The prime-field witness at the cover of an irreducible stable congruence. -/

namespace TopicsUA.CSP.Bridges.WitnessAtCoverSpec

open UniversalAlgebra

universe u

/-- The intersection of the strict stable compatible extensions is itself such an
extension, and it is the exact pair projection of the prime-field witness. -/
def primeWitnessAtCoverType : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} (w : (Fin m → A) → A)
    (σ : Congruence (OperationIdentitiesSpec.algebra w))
    (R : Set ((A × A) × (A × A))),
    3 ≤ m →
    OperationIdentitiesSpec.specialWNU w →
    Spec.IsIrreducible σ →
    Spec.IsBridge σ σ R →
    Spec.HasFullDiagonal R →
    let σstar := ⋂₀ Spec.strictExtensions σ
    σstar ∈ Spec.strictExtensions σ ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
        let F := OperationIdentitiesSpec.algebra (fun x : Fin m → ZMod p => ∑ i, x i)
        ∃ Z : Set ((A × A) × ZMod p),
          AbsorptionSpec.compatible
            ((OperationIdentitiesSpec.algebra w).prod (OperationIdentitiesSpec.algebra w)) F Z ∧
          Spec.leftProjection Z = σstar ∧
          ∀ a b z, ((a, b), z) ∈ Z → (σ a b ↔ z = 0)

end TopicsUA.CSP.Bridges.WitnessAtCoverSpec
