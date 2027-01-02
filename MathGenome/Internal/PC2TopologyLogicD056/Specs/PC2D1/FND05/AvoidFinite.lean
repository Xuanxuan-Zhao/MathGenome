import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_07
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND05.AvoidFinite.Spec

def avoid : Prop :=
  ∀ {θ ψ : ℕ → ℕ → Part ℕ}, Acceptable θ → Acceptable ψ →
    ∃ t : ℕ → List ℕ → ℕ, Computable₂ t ∧
      ∀ e D, t e D ∉ D ∧ ψ (t e D) = θ e

def infiniteIndices : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∀ f : ℕ → Part ℕ, Partrec f → Set.Infinite {i | ψ i = f}

def injection : Prop :=
  ∀ {θ ψ : ℕ → ℕ → Part ℕ}, Acceptable θ → Acceptable ψ →
    ∃ t : ℕ → ℕ, Computable t ∧ Function.Injective t ∧ ∀ e, ψ (t e) = θ e

end PC2D1.FND05.AvoidFinite.Spec
