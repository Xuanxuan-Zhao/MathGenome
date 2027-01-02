import Mathlib.Computability.Partrec
import Mathlib.Logic.Function.Iterate

namespace PC2D1.FND05.Matching

/-- Component membership via all edge-invariant predicates on the two copies. -/
def Connected (f g : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ P Q : ℕ → Prop, (∀ i, P i ↔ Q (f i)) → (∀ j, Q j ↔ P (g j)) → (P x ↔ Q y)

/-- Either side may be named first. The finite matching is indexed by Fin k. -/
def orbitSpec : Prop :=
  ∀ (f g : ℕ → ℕ), Function.Injective f → Function.Injective g →
    ∀ {k : ℕ} (a b : Fin k → ℕ), Function.Injective a → Function.Injective b →
      (∀ i, Connected f g (a i) (b i)) →
      ∀ x, x ∉ Set.range a → ∃ n : ℕ, f ((g ∘ f)^[n] x) ∉ Set.range b

def matchingSpec : Prop :=
  ∀ (f g : ℕ → ℕ), Computable f → Computable g →
    Function.Injective f → Function.Injective g →
    ∃ e : Equiv.Perm ℕ, Computable e ∧ Computable e.symm ∧
      (∀ x, Connected f g x (e x)) ∧
      ∀ (α : Type) (L R : ℕ → α), (∀ i, L i = R (f i)) →
        (∀ j, R j = L (g j)) → ∀ x, L x = R (e x)

end PC2D1.FND05.Matching
