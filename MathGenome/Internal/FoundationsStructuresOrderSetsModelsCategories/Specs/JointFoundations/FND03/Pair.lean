import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language Cardinal
universe u v w z

namespace JointFoundations.FND03

/-- The fiber of δ(x;y) at b, with object slots on the left. -/
def formulaFiber {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M) : Set (Fin n → M) :=
  {a | δ.Realize (Sum.elim a b)}

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def IsVaughtPair_type :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M), Prop

def IsVaughtPair_value {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M) : Prop :=
  ¬ Function.Surjective e ∧ (formulaFiber δ b).Infinite ∧
    (fun a : Fin n → M => e ∘ a) '' formulaFiber δ b = formulaFiber δ (e ∘ b)

def IsCrowded_type :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M], Prop

def IsCrowded_value (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
    (formulaFiber δ b).Infinite → #(formulaFiber δ b) = #M

end Specs.JointFoundations.FND03
