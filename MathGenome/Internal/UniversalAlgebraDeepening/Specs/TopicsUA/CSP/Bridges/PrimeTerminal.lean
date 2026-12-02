import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! The terminal case of the prime-linear bridge theorem, over the equality congruence. -/

namespace TopicsUA.CSP.Bridges.PrimeTerminalSpec

open UniversalAlgebra
open scoped BigOperators

universe u

def terminalType : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} (w : (Fin m → A) → A)
    (ω : Set (A × A)) (R : Set ((A × A) × (A × A))),
    3 ≤ m →
    OperationIdentitiesSpec.specialWNU w →
    Spec.IsMinimalExtension (⊥ : Congruence (OperationIdentitiesSpec.algebra w)) ω →
    Spec.IsBridge (⊥ : Congruence (OperationIdentitiesSpec.algebra w))
      (⊥ : Congruence (OperationIdentitiesSpec.algebra w)) R →
    Spec.leftProjection R = ω →
    Spec.rightProjection R = ω →
    Spec.HasFullDiagonal R →
    Spec.IsPairwiseReflexive R ω →
    (∀ U : Set A, IsSubuniverse (OperationIdentitiesSpec.algebra w) U →
      ∀ a b : A, a ∈ U → b ∈ U → (a, b) ∈ ω → a ≠ b → U = Set.univ) →
    ω = Set.univ ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
        let F := OperationIdentitiesSpec.algebra (fun x : Fin m → ZMod p => ∑ i, x i)
        Nonempty (AlgIso (OperationIdentitiesSpec.algebra w) F) ∧
          ∃ Z : Set ((A × A) × ZMod p),
            AbsorptionSpec.compatible
              ((OperationIdentitiesSpec.algebra w).prod (OperationIdentitiesSpec.algebra w)) F Z ∧
            Spec.leftProjection Z = ω ∧
            ∀ a b z, ((a, b), z) ∈ Z → (a = b ↔ z = 0)

end TopicsUA.CSP.Bridges.PrimeTerminalSpec
