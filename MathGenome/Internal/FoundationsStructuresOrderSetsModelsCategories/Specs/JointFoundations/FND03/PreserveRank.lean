import Mathlib.Data.Set.Card
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Degree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C03_01

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set
open JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def preserveRank_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (p : TypesOver L A n) {α : Ordinal.{w}},
    HasTypeMorleyRank_value L p α →
    ∃ d : ℕ, IsLeast {k : ℕ | ∃ φ : L[[A]].Formula (Fin n),
      Formula.equivSentence φ ∈ p.toTheory ∧
      HasMorleyDegree_value L {x : Fin n → M | φ.Realize x} α k} d ∧
    ∀ (B : Set M) (h : A ⊆ B),
      let E := {q : TypesOver L B n | restrictParameters h q = p ∧
        HasTypeMorleyRank_value L q α}
      E.Nonempty ∧ E.Finite ∧ E.ncard ≤ d

end Specs.JointFoundations.FND03
