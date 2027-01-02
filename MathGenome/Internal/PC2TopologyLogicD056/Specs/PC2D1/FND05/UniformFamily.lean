import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Acceptable

namespace PC2D1.FND05.UniformFamily.Spec

def indices : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∀ (G : ℕ → ℕ → Part ℕ), Partrec₂ G →
      ∃ e : ℕ → ℕ, Computable e ∧ ∀ a x, ψ (e a) x = G a x

def translation : Prop :=
  ∀ {ψ φ : ℕ → ℕ → Part ℕ}, Acceptable ψ → Acceptable φ →
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e x, ψ (t e) x = φ e x

def selfReference : Prop :=
  ∀ {ψ : ℕ → ℕ → Part ℕ}, Acceptable ψ →
    ∀ (F : ℕ → ℕ → ℕ → Part ℕ),
      Partrec (fun q : ℕ × ℕ × ℕ => F q.1 q.2.1 q.2.2) →
      ∃ p : ℕ → ℕ, Computable p ∧ ∀ a x, ψ (p a) x = F a (p a) x

end PC2D1.FND05.UniformFamily.Spec
