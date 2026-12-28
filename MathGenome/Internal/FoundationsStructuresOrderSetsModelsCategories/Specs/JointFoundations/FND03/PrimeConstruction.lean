import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace
import Mathlib.ModelTheory.ElementarySubstructures

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def isolatedTypesDense_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    IsTotallyTranscendental_value L M → ∀ (B : Set M) (n : ℕ),
      Dense {p : TypesOver L B n | IsIsolatedType_value p}

def primeConstruction_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    L.card ≤ ℵ₀ → IsTotallyTranscendental_value L M → ∀ A : Set M,
    ∃ (S : L.ElementarySubstructure M) (I : Type w) (r : I → I → Prop) (a : I → M),
      A ⊆ (S : Set M) ∧ #S ≤ #A + ℵ₀ ∧ #I ≤ #A + ℵ₀ ∧ IsWellOrder I r ∧
      (S : Set M) = A ∪ Set.range a ∧
      ∀ i, IsIsolatedType_value (tupleTypeOver_value L
        (A ∪ a '' {j | r j i}) (fun _ : Fin 1 => a i))

end Specs.JointFoundations.FND03
