import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Minimal

open FirstOrder FirstOrder.Language Cardinal Set JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

def UnidimensionalHyp {L : Language.{u,v}} (T : L.Theory) : Prop :=
  T.IsComplete ∧ L.card ≤ ℵ₀ ∧
  (∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
    IsTotallyTranscendental_value L M) ∧
  (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
    [L.Structure N] [Nonempty N] [N ⊨ T] (e : M ↪ₑ[L] N)
    (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
    ¬ IsVaughtPair_value e δ b)

def primeMinimal_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, UnidimensionalHyp.{u,v,w} T →
  ∀ (X : Type w) [L.Structure X] [Infinite X] [X ⊨ T],
  ∃ (P : Type w) (_ : L.Structure P) (_ : Infinite P) (_ : P ⊨ T),
    IsPrimeModel_value T P ∧
    ∃ (n : ℕ) (δ : TupleFormula L (n+1)) (c : Fin n → P), StronglyMinimal_value δ c

def DBasis {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} (δ : TupleFormula L (n+1)) (b : Fin n → M) (B : Set M) :=
  ClBasis_value (fun X => acl_value L (X ∪ range b) ∩ unarySolutions δ b)
    (unarySolutions δ b) B

def dimensionClassification_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, UnidimensionalHyp.{u,v,w} T →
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
    ∀ (B : Set M) (C : Set N), DBasis δ b B → DBasis δ d C →
    ∀ f : B ≃ C, ∃ e : M ≃[L] N, (∀ i, e (b i) = d i) ∧ ∀ x : B, e x = f x

end Specs.JointFoundations.FND03
