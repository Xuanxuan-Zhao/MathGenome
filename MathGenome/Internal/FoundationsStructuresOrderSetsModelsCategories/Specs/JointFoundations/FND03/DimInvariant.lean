import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimSat

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w r
namespace Specs.JointFoundations.FND03

def dimInvariant_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    (∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn_value T κ) →
    ∀ {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T], IsPrimeModel_value T P →
    ∀ {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → P}, StronglyMinimal_value δ c →
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      (b d : Fin n → M), T.typeOf b = T.typeOf c → T.typeOf d = T.typeOf c →
      ∀ κ μ, HasDim_value δ b κ → HasDim_value δ d μ → κ = μ

end Specs.JointFoundations.FND03
