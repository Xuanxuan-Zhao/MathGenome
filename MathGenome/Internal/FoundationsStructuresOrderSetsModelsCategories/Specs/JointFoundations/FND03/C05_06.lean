import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimClass

open FirstOrder FirstOrder.Language Cardinal Set JointFoundations.FND03
universe u v w z r
namespace Specs.JointFoundations.FND03

/-- The witnessing cardinal and the cardinals of comparison may lie in different universes. -/
def morleyCategoricity_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    ((∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn_value T κ) ↔
      ∀ κ : Cardinal.{w}, ℵ₀ < κ → CategoricalIn_value T κ) ∧
    ((∀ κ : Cardinal.{w}, ℵ₀ < κ → CategoricalIn_value T κ) ↔
      UnidimensionalHyp.{u,v,w} T)

def morleyPointed_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T → UnidimensionalHyp.{u,v,w} T →
    (∃ (P : Type w) (_ : L.Structure P) (_ : Infinite P) (_ : P ⊨ T),
      IsPrimeModel_value T P ∧
      ∃ (n : ℕ) (δ : TupleFormula L (n+1)) (c : Fin n → P), StronglyMinimal_value δ c) ∧
    ∀ {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T], IsPrimeModel_value T P →
    ∀ {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → P}, StronglyMinimal_value δ c →
    IsIsolatedType_value (T.typeOf c) ∧
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
    (∃ b : Fin n → M, T.typeOf b = T.typeOf c) ∧
    ∀ b : Fin n → M, T.typeOf b = T.typeOf c →
    StronglyMinimal_value δ b ∧
    (let A := unarySolutions δ b ∪ range b
     ∀ (Y : Type z) [L.Structure Y] [Nonempty Y] (f : A → Y),
       IsPartialElementary_value L A f → ∃ e : M ↪ₑ[L] Y, ∀ x : A, e x = f x) ∧
    (ℵ₀ < #M → HasDim_value δ b (#M)) ∧
    ∀ (N : Type w) [L.Structure N] [Nonempty N] [N ⊨ T]
      (d : Fin n → N), T.typeOf d = T.typeOf c →
      ∀ κ, HasDim_value δ b κ → HasDim_value δ d κ →
        ∃ e : M ≃[L] N, ∀ i, e (b i) = d i

end Specs.JointFoundations.FND03
