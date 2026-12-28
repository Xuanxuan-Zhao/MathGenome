import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SmallSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D03_01

open FirstOrder FirstOrder.Language Cardinal Set JointFoundations.FND03
universe u v w r
namespace Specs.JointFoundations.FND03

def dimensionSaturation_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    (∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn_value T κ) →
    ∀ {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T], IsPrimeModel_value T P →
    ∀ {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → P}, StronglyMinimal_value δ c →
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], #M = ℵ₀ →
    ∀ b : Fin n → M, T.typeOf b = T.typeOf c →
    (HasDim_value δ b ℵ₀ ↔ IsSaturated_value L M (ℵ₀ : Cardinal.{0})) ∧
    (¬ CategoricalIn_value T (ℵ₀ : Cardinal.{max u v}) →
      ∀ A : Set M, A.Finite →
      (∀ (N : Type w) [L.Structure N] [Nonempty N] (f : A → N),
        IsPartialElementary_value L A f → ∃ e : M ↪ₑ[L] N, ∀ x : A, e x = f x) →
      ∃ k : ℕ, HasDim_value δ b k)

end Specs.JointFoundations.FND03
