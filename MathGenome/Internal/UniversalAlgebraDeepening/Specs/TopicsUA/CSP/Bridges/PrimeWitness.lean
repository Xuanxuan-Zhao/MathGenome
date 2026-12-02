import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! The prime-linear witness for a full-diagonal self-bridge. -/

namespace TopicsUA.CSP.Bridges.PrimeWitnessSpec

open UniversalAlgebra

universe u

def primeWitnessType : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} (w : (Fin m → A) → A)
    (σ : Congruence (OperationIdentitiesSpec.algebra w))
    (R : Set ((A × A) × (A × A))),
    3 ≤ m →
    OperationIdentitiesSpec.specialWNU w →
    Spec.IsBridge σ σ R →
    Spec.HasFullDiagonal R →
    Spec.IsMinimalExtension σ (Spec.leftProjection R) →
    ∃ p : ℕ, p.Prime ∧ m ≡ 1 [MOD p] ∧
      let F := OperationIdentitiesSpec.algebra (fun x : Fin m → ZMod p => ∑ i, x i)
      ∃ Z : Set ((A × A) × ZMod p),
        AbsorptionSpec.compatible
          ((OperationIdentitiesSpec.algebra w).prod (OperationIdentitiesSpec.algebra w)) F Z ∧
        Spec.leftProjection Z = Spec.leftProjection R ∧
        ∀ a b z, ((a, b), z) ∈ Z → (σ a b ↔ z = 0)

end TopicsUA.CSP.Bridges.PrimeWitnessSpec
