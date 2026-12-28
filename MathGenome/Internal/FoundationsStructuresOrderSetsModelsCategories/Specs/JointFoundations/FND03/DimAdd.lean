import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w z t
namespace Specs.JointFoundations.FND03

def dimAdd_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T → Stable_value T →
    ∀ {P : Type t} [L.Structure P] [Nonempty P] {n : ℕ}
      {δ : TupleFormula L (n+1)} {c : Fin n → P}, StronglyMinimal_value δ c →
    ∀ (M : Theory.ModelType.{u,v,w} T) {N : Type z} [L.Structure N] [Nonempty N]
      (e : M ↪ₑ[L] N) (b : Fin n → M), (∀ φ : TupleFormula L n, φ.Realize c ↔ φ.Realize b) →
    (∃ μ ν κ, HasDim_value δ b μ ∧ HasDimOver_value δ (e ∘ b) (Set.range e) ν ∧
      HasDim_value δ (e ∘ b) κ) ∧
    ∀ μ ν κ, HasDim_value δ b μ → HasDimOver_value δ (e ∘ b) (Set.range e) ν →
      HasDim_value δ (e ∘ b) κ → lift.{w} κ = lift.{z} μ + lift.{w} ν

end Specs.JointFoundations.FND03
