import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PairOmega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Crowded
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Minimal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TT

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w z r
namespace Specs.JointFoundations.FND03

def vaughtModels_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    (∀ P : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental_value L P) →
    ∀ {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
      {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
      {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      IsVaughtPair_value e δ b →
      ∀ κ : Cardinal.{r}, ℵ₀ < κ →
        (∃ (C : Theory.ModelType.{u,v,r} T) (q : Fin m → C),
          #C = κ ∧ #(formulaFiber δ q) = ℵ₀ ∧ SameFiniteType L b q) ∧
        (∃ D : Theory.ModelType.{u,v,r} T, #D = κ ∧ IsCrowded_value L D)

def categoricalNoPair_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    ∀ κ : Cardinal.{r}, ℵ₀ < κ → CategoricalIn_value T κ →
    ∀ {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
      {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
      {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      ¬ IsVaughtPair_value e δ b

/-- The conclusion holds in every model, in particular each prime model. -/
def minimalOfNoPair_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    (∀ P : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental_value L P) →
    (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      [L.Structure N] [Nonempty N] [N ⊨ T] (e : M ↪ₑ[L] N)
      (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      ¬ IsVaughtPair_value e δ b) →
    ∀ (P : Type w) [L.Structure P] [Nonempty P] [P ⊨ T],
      ∃ (n : ℕ) (δ : TupleFormula L (n + 1)) (c : Fin n → P), StronglyMinimal_value δ c

end Specs.JointFoundations.FND03
