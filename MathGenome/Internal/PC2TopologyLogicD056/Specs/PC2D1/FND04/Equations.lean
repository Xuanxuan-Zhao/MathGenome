import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_01

namespace PC2D1.FND04.Evidence.Equations
universe u
variable {Atom : Type u} {Γ Δ : Ctx Atom} {A : Ty Atom}

abbrev Class (Γ : Ctx Atom) (A : Ty Atom) := Quotient (equationSetoid Γ A)
def cls (t : Tm Γ A) : Class Γ A := Quotient.mk _ t
abbrev Tuple (Δ Γ : Ctx Atom) :=
  ∀ x D, (x,D) ∈ Γ.entries → Class Δ D
def tuple (σ : Assignment Δ Γ) : Tuple Δ Γ := fun x D m => cls (σ x D m)
def vars (Γ : Ctx Atom) : Tuple Γ Γ := fun x _ m => cls (.var x m)

structure Action (Atom : Type u) where
  sub : ∀ {Γ Δ : Ctx Atom} {A : Ty Atom}, Tuple Δ Γ → Class Γ A → Class Δ A
  compute : ∀ {Γ Δ : Ctx Atom} {A : Ty Atom} (σ : Assignment Δ Γ)
    {s : Tm Γ A} {t : Tm Δ A}, Substitutes σ s t → sub (tuple σ) (cls s) = cls t
  lookup : ∀ {Γ Δ : Ctx Atom} (σ : Tuple Δ Γ) x D (m : (x,D) ∈ Γ.entries),
    sub σ (cls (.var x m)) = σ x D m
  identity : ∀ {Γ : Ctx Atom} {A : Ty Atom} (s : Class Γ A), sub (vars Γ) s = s
  assoc : ∀ {Γ Δ Θ : Ctx Atom} {A : Ty Atom} (σ : Tuple Δ Γ) (τ : Tuple Θ Δ)
    (s : Class Γ A), sub τ (sub σ s) = sub (fun x D m => sub τ (σ x D m)) s

namespace Expected
def stability : Prop := ∀ {Atom : Type u} {Γ Δ : Ctx Atom} {A : Ty Atom}
  {s t : Tm Γ A} {r q : Tm Δ A} (σ τ : Assignment Δ Γ),
  Equiv s t → (∀ x D m, Equiv (σ x D m) (τ x D m)) →
  Substitutes σ s r → Substitutes τ t q → Equiv r q

def classes : Prop := ∀ (Atom : Type u), Nonempty (Action Atom)
end Expected
end PC2D1.FND04.Evidence.Equations
