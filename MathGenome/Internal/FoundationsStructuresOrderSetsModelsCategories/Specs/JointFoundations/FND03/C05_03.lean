import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TT
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeOver

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z
open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def c05_03_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T →
    L.card ≤ ℵ₀ →
    ((∀ P : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental_value L P) ↔
      OmegaStable_value T) ∧
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
      ((∀ P : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental_value L P) →
        IsTotallyTranscendental_value L M) ∧
      (IsTotallyTranscendental_value L M ↔
        ∀ (n : ℕ) (X : Set (Fin n → M)), (univ : Set M).Definable L X →
          X.Nonempty → ∃ α, HasMorleyRank_value L X α) ∧
      (IsTotallyTranscendental_value L M →
        (∀ (n : ℕ) (X : Set (Fin n → M)), (univ : Set M).Definable L X →
          X.Nonempty → ∃ α d, HasMorleyRank_value L X α ∧ 0 < d ∧ HasMorleyDegree_value L X α d) ∧
        ∀ A : Set M, ∃ (S : L.ElementarySubstructure M) (hA : A ⊆ (S : Set M)),
          #S ≤ #A + ℵ₀ ∧
          (∀ (N : Type z) [L.Structure N] [Nonempty N] (f : A → N),
            IsPartialElementary_value L A f →
            ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x) ∧
          (∀ n (b : Fin n → S), IsIsolatedType_value (tupleTypeOver_value L A (Subtype.val ∘ b))))

end Specs.JointFoundations.FND03
