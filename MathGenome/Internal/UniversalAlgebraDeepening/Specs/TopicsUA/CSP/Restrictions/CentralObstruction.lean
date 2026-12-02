import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

namespace TopicsUA.CSP.CentralObstructionSpec

open UniversalAlgebra

universe i u

def essentialType :=
  ∀ {I : Type i} {A : I → Type u}, Set (∀ j, A j) → (∀ j, Set (A j)) → Prop

/-- A relation misses the fully restricted product and meets every product
in which a single restriction has been removed. -/
def essential : essentialType.{i, u} := fun R C =>
  (∀ a ∈ R, ¬ ∀ j, a j ∈ C j) ∧
    ∀ j, ∃ a ∈ R, ∀ l, l ≠ j → a l ∈ C l

/-- BR04 for a finite product of algebras with a common designated arity. -/
def notEssentialForCenters : Prop :=
  ∀ {k n : Nat} {A : Fin k → Type u} [∀ j, Finite (A j)]
    {w : ∀ j, (Fin n → A j) → A j} {C : ∀ j, Set (A j)}
    {R : Set (∀ j, A j)}, 3 ≤ k →
      IsSubuniverse (Algebra.pi (fun j => OperationIdentitiesSpec.algebra (w j))) R →
      (∀ j, CentersSpec.oneOperationCenter (w j) (C j)) →
      (∀ j, (C j).Nonempty) → ¬ essential R C

end TopicsUA.CSP.CentralObstructionSpec
