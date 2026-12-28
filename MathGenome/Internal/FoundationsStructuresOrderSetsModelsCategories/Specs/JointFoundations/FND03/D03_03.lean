import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimInvariant

open FirstOrder FirstOrder.Language Cardinal Set JointFoundations.FND03
universe u v w r
namespace Specs.JointFoundations.FND03

variable {L : Language.{u,v}} {T : L.Theory} {n : ℕ}
  {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T]

def SpectrumDim (T : L.Theory) [P ⊨ T] (δ : TupleFormula L (n+1)) (c : Fin n → P)
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (κ : Cardinal.{w}) : Prop :=
  ∃ b : Fin n → M, T.typeOf b = T.typeOf c ∧ HasDim_value δ b κ

def SpectrumChain (T : L.Theory) [P ⊨ T] (δ : TupleFormula L (n+1)) (c : Fin n → P)
    (k : ℕ) : Prop :=
  ∃ (Y : Theory.ModelType.{u,v,w} T) (S : ℕ → L.ElementarySubstructure Y)
    (U : L.ElementarySubstructure Y),
    Nonempty (P ≃[L] S 0) ∧ StrictMono S ∧
    (∀ i, #(S i) = ℵ₀ ∧ SpectrumDim T δ c (S i) ↑(k+i)) ∧
    (U : Set Y) = ⋃ i, (S i : Set Y) ∧ #U = ℵ₀ ∧
    SpectrumDim T δ c U ℵ₀ ∧ IsSaturated_value L U (ℵ₀ : Cardinal.{0})

def baldwinLachlan_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    (∃ κ : Cardinal.{r}, ℵ₀ < κ ∧ CategoricalIn_value T κ) →
    ∀ {P : Type w} [L.Structure P] [Nonempty P] [P ⊨ T], IsPrimeModel_value T P →
    ∀ {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → P}, StronglyMinimal_value δ c →
    #P = ℵ₀ ∧
    (∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
      (∃ b : Fin n → M, T.typeOf b = T.typeOf c) ∧
      ∃ κ, (∀ b : Fin n → M, T.typeOf b = T.typeOf c →
        ∀ μ, HasDim_value δ b μ ↔ μ = κ) ∧
      (#M = ℵ₀ → (κ = ℵ₀ ↔ IsSaturated_value L M (ℵ₀ : Cardinal.{0})))) ∧
    (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      [L.Structure N] [Nonempty N] [N ⊨ T] (κ μ),
      SpectrumDim T δ c M κ → SpectrumDim T δ c N μ →
      (κ = μ ↔ Nonempty (M ≃[L] N))) ∧
    (∃ ρ, HasDim_value δ c ρ ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (κ),
        SpectrumDim T δ c M κ → ρ ≤ κ) ∧
      ((ρ = ℵ₀ ∧ CategoricalIn_value T (ℵ₀ : Cardinal.{max u v}) ∧
         IsSaturated_value L P (ℵ₀ : Cardinal.{0})) ∨
       ∃ k : ℕ, ρ = ↑k ∧ SpectrumChain T δ c k ∧
        ∀ κ : Cardinal.{w}, (∃ M : Theory.ModelType.{u,v,w} T,
          #M = ℵ₀ ∧ SpectrumDim T δ c M κ) ↔ ↑k ≤ κ ∧ κ ≤ ℵ₀))

end Specs.JointFoundations.FND03
