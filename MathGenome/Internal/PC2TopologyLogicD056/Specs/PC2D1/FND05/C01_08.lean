import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Acceptable
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND05.C01_08.Spec

/-- Rogers isomorphism, including the multiplicity of indices in both numberings. -/
def rogers : Prop :=
  ∀ {θ ψ : ℕ → ℕ → Part ℕ}, Acceptable θ → Acceptable ψ →
    (∃ p : Equiv.Perm ℕ, Computable p ∧ Computable p.symm ∧ ∀ i, θ i = ψ (p i)) ∧
    ¬ Function.Injective θ ∧ ¬ Function.Injective ψ ∧
    ∀ f : ℕ → Part ℕ, Partrec f →
      Set.Infinite {i | θ i = f} ∧ Set.Infinite {i | ψ i = f}

end PC2D1.FND05.C01_08.Spec
