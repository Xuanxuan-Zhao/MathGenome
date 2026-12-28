import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PairHomogeneous
import Mathlib.SetTheory.Cardinal.Aleph

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w z r

namespace Specs.JointFoundations.FND03

def pairOmega_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
    IsVaughtPair_value e δ b →
    ∃ (C : Theory.ModelType.{u,v,r} T) (q : Fin m → C),
      #C = ℵ₁ ∧ #(formulaFiber δ q) = ℵ₀ ∧ SameFiniteType L b q

end Specs.JointFoundations.FND03
