import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniformFamily
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_06

namespace PC2D1.FND05.C01_07.Spec
open Register

def registerTranslations : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∃ t u : ℕ → ℕ, Computable t ∧ Computable u ∧
      (∀ e, ψ (t e) = phi e) ∧ (∀ e, phi (u e) = ψ e)

def simultaneous : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∀ (k : ℕ → ℕ), Computable k →
    ∀ (G : ℕ → ℕ → List ℕ → ℕ → Part ℕ),
      Partrec (fun q : ℕ × ℕ × List ℕ × ℕ => G q.1 q.2.1 q.2.2.1 q.2.2.2) →
      ∃ p : ℕ → List ℕ, Computable p ∧
        (∀ a, (p a).length = k a) ∧ (∀ a, k a = 0 → p a = []) ∧
        ∀ a j, j < k a → ∀ x, ψ ((p a)[j]?.getD 0) x = G a j (p a) x

def fixedPoint : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∀ f : ℕ → ℕ, Computable f → ∃ i, ψ i = ψ (f i)

def successor : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∃ i, i ≠ i + 1 ∧ ψ i = ψ (i + 1)

end PC2D1.FND05.C01_07.Spec
