import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w

namespace Specs.JointFoundations.FND03

def treeBranches_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    {X : List Bool → Set (Fin n → M)}, IsDefinableBinaryTree_value L X →
    ∃ (A : Set M) (φ : List Bool → L[[A]].Formula (Fin n))
      (p : (ℕ → Bool) ↪ TypesOver L A n), A.Countable ∧
      (∀ s, X s = Set.ofPred (φ s).Realize) ∧
      ∀ b k, p b ∈ typeBasic (namedTheory L A) (φ (List.ofFn fun i : Fin k => b i.val))

def typesBoundOfTT_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    IsTotallyTranscendental_value L M →
    ∀ {κ : Cardinal.{max u v w}}, lift.{w} (tau_value L) ≤ κ →
    ∀ (B : Set M), lift.{max u v} (#B) ≤ κ → ∀ n, #(TypesOver L B n) ≤ κ

def ttIffOmegaStable_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T →
    L.card ≤ ℵ₀ →
    ((∀ M : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental_value L M) ↔
      OmegaStable_value T)

end Specs.JointFoundations.FND03
