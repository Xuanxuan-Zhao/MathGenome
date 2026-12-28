import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TupleLists
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TreeEvaluation

namespace JointFoundations.FND01.C04_04
open UniversalAlgebra TupleLists

universe a b s x u

/-- Structural recursion on length-tagged tuples and finite ordered terms. -/
def StructuralRecursion : Prop :=
  (∀ (A : Type a) (l r : Tuple A), l.1 ≠ r.1 → l ≠ r) ∧
  TupleLists.Specs.correspondence.{a} ∧
  TupleLists.Specs.decomposition.{a} ∧
  TupleLists.Specs.recursion.{a,b} ∧
  Tree.TreeSpec.{s,x} ∧
  (∀ (B : Type u), ∃! _ : Fin 0 → B, True) ∧
  (∀ (S : Signature.{s}) (X : Type x) (B : Type u)
      (v : X → B) (β : (σ : S.Symbol) → (Fin (S.arity σ) → B) → B),
    ∃! f : Term S X → B, (∀ y, f (.var y) = v y) ∧
      ∀ σ c, f (.app σ c) = β σ (fun i => f (c i)))

end JointFoundations.FND01.C04_04
