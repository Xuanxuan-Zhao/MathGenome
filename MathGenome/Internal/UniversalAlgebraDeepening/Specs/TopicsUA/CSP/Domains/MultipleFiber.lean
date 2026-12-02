import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specification for DU02. -/

namespace TopicsUA.CSP.MultipleFiberSpec

open UniversalAlgebra

universe u

/-- Fullness of the projections deleting one coordinate suffices for every proper
coordinate projection to be full, since a proper subset omits some coordinate. -/
def multipleFiber : Prop :=
  ∀ {A : Type u} [Finite A] {m n : Nat} (w : (Fin m → A) → A)
    (R : Set (Fin n → A)),
    3 ≤ m → 2 ≤ n → (∀ a : A, w (fun _ => a) = a) →
    IsSubuniverse (Algebra.pi (fun _ : Fin n => OperationIdentitiesSpec.algebra w)) R →
    R ≠ Set.univ →
    (∀ (i : Fin n) (x : Fin n → A), ∃ y ∈ R, ∀ j ≠ i, y j = x j) →
    (∃ (i : Fin n) (x y : Fin n → A), x ∈ R ∧ y ∈ R ∧
      x i ≠ y i ∧ ∀ j ≠ i, x j = y j) →
    (∃ θ : Congruence (OperationIdentitiesSpec.algebra w), ⊥ < θ ∧ θ < ⊤) ∨
    (∃ B : Set (A × A), B ≠ Set.univ ∧
      AbsorptionSpec.compatible (OperationIdentitiesSpec.algebra w)
        (OperationIdentitiesSpec.algebra w) B ∧
      AbsorptionSpec.subdirect B ∧ (CentersSpec.fullRows B).Nonempty)

end TopicsUA.CSP.MultipleFiberSpec
