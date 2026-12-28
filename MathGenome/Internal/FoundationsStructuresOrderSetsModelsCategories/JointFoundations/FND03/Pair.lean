import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pair

open FirstOrder FirstOrder.Language Cardinal
universe u v w z

namespace JointFoundations.FND03

/-- Identify M with its elementary image in N. The extension is proper
and adds no solutions to the infinite fiber of δ at b. -/
def IsVaughtPair {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M) : Prop :=
  ¬ Function.Surjective e ∧ (formulaFiber δ b).Infinite ∧
    (fun a : Fin n → M => e ∘ a) '' formulaFiber δ b = formulaFiber δ (e ∘ b)

/-- Every infinite set definable with parameters in any finite power of M
has cardinality equal to that of M. -/
def IsCrowded (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
    (formulaFiber δ b).Infinite → #(formulaFiber δ b) = #M

end JointFoundations.FND03
