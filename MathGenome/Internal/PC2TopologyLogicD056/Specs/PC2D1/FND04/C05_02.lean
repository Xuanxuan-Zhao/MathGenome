import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ChosenCCC

namespace PC2D1.FND04.ChosenCCC.Data.EnvExpected
open CategoryTheory PC2D1.FND04.Evidence
universe u v w

def substitution : Prop := ∀ {Atom : Type u} {C : Type w} [Category.{v} C]
    (S : Data C) (ρ : Atom → C) {Γ Δ : Ctx Atom} {A : Ty Atom}
    (σ : Assignment Δ Γ) (t : Tm Γ A) (r : Tm Δ A),
    Substitutes σ t r → S.term ρ r = S.assignment ρ σ ≫ S.term ρ t

def identity : Prop := ∀ {Atom : Type u} {C : Type w} [Category.{v} C]
    (S : Data C) (ρ : Atom → C) (Γ : Ctx Atom),
    S.assignment ρ (Γ := Γ) (Δ := Γ) (fun x _ m => .var x m) = 𝟙 (S.context ρ Γ)

def composition : Prop := ∀ {Atom : Type u} {C : Type w} [Category.{v} C]
    (S : Data C) (ρ : Atom → C) {Γ Δ Θ : Ctx Atom}
    (σ : Assignment Δ Γ) (τ : Assignment Θ Δ),
    (∃ υ : Assignment Θ Γ, ∀ x A m, Substitutes τ (σ x A m) (υ x A m)) ∧
    ∀ υ : Assignment Θ Γ, (∀ x A m, Substitutes τ (σ x A m) (υ x A m)) →
      S.assignment ρ υ = S.assignment ρ τ ≫ S.assignment ρ σ

end PC2D1.FND04.ChosenCCC.Data.EnvExpected
