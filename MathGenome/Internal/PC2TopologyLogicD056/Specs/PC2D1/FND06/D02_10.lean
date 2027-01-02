import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Infinitary

namespace PC2D1.FND06.Infinitary.OrbitSpec
universe u v w z

def lopezEscobar : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ) [Countable R] [Countable F]
    (A : Set (Model a b ℕ)), (∀ M N, M ∈ A → ∀ g : ℕ ≃ ℕ, Iso g M N → N ∈ A) →
    (MeasurableSet A ↔ ∃ p : Sentence a b, ∀ M, M ∈ A ↔ Sat M p Fin.elim0)

def scott : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ) [Countable R] [Countable F]
    {D : Type w} [Countable D] (M : Model a b D),
    ∃ p : Sentence a b, ∀ {E : Type z} [Countable E] (N : Model a b E),
      Sat N p Fin.elim0 ↔ ∃ g : D ≃ E,
        (∀ r t, M.1 r t = N.1 r (g ∘ t)) ∧
        (∀ f t, g (M.2 f t) = N.2 f (g ∘ t))
end PC2D1.FND06.Infinitary.OrbitSpec
