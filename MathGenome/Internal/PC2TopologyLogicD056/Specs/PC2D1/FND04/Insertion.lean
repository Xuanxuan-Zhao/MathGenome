import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

namespace PC2D1.FND04.Deductions.InsertionExpected
open FirstOrder PC2D1.FND04.FOL
universe u v

def weakening : Prop :=
  ∀ {L : Language.{u,v}} {e k : Bool} {Γ Δ : Context L e} {p A},
    Typed k Γ p A → Distinct Δ → (∀ h ∈ Γ, h ∈ Δ) →
    ∀ b : Nat, ∃ n ≥ b, Typed k Δ (p.splice Tree.hyp Language.Term.var n) A

def parameters : Prop :=
  ∀ {L : Language.{u,v}} {e k : Bool} {Γ : Context L e} {p A},
    Typed k Γ p A → ∀ (σ : Nat → Term L) (b : Nat), ∃ n ≥ b,
      Typed k (Γ.map fun h => (h.1, h.2.subst σ)) (p.splice Tree.hyp σ n) (A.subst σ)

/-- At the root of the body, the distinguished hypothesis is open.
Its position in the list is immaterial. Other labels may be reindexed
in the common target context. The inserted tree is freshened separately. -/
def insertion : Prop :=
  ∀ {L : Language.{u,v}} {e k : Bool} {Γ Θ Δ : Context L e} {p q A C i},
    Typed k Γ p C → (i,A) ∈ Γ → Typed k Θ q A → Distinct Δ →
    ∀ (f g : Nat → Nat),
    (∀ j B, (j,B) ∈ Γ → j ≠ i → (f j,B) ∈ Δ) →
    (∀ j B, (j,B) ∈ Θ → (g j,B) ∈ Δ) →
    ∀ b : Nat, ∃ n ≥ b, ∃ r : Nat, ∀ m ≥ r,
      Typed k Δ (p.splice (Function.update (Tree.hyp ∘ f) i
        (q.splice (Tree.hyp ∘ g) Language.Term.var m)) Language.Term.var n) C

end PC2D1.FND04.Deductions.InsertionExpected
