import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Nerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u v

/-- Constancy in the parameter at each prescribed vertex. -/
def FixedRows {T B X : SSet.{u}} (f : T ⊗ B ⟶ X) (x : (Δ[0] ⟶ B) → X _⦋0⦌) : Prop :=
  ∀ b : Δ[0] ⟶ B, T ◁ b ≫ f = SSet.const (x b)

/-- Adjoint horn lifting property of restriction between the constrained exponentials. -/
def fixedVerticesType : Prop :=
  ∀ {A B X : SSet.{u}} [Quasicategory X] (j : A ⟶ B) [Mono j]
    (x : (Δ[0] ⟶ B) → X _⦋0⦌) (n : ℕ) (k : Fin (n+2))
    (f : (Λ[n+1,k] : SSet) ⊗ B ⟶ X) (g : Δ[n+1] ⊗ A ⟶ X),
    (Λ[n+1,k] : SSet) ◁ j ≫ f = Λ[n+1,k].ι ▷ A ≫ g →
    FixedRows f x → FixedRows g (fun a => x (a ≫ j)) →
    ∃ z : Δ[n+1] ⊗ B ⟶ X, Λ[n+1,k].ι ▷ B ≫ z = f ∧ Δ[n+1] ◁ j ≫ z = g ∧ FixedRows z x

def fixedOverNerveType : Prop :=
  ∀ {C : Type u} [Category.{v} C] {A B X : SSet.{max u v}} [Quasicategory X]
    (p : X ⟶ Nerve C) (d : B ⟶ Nerve C) (j : A ⟶ B) [Mono j]
    (x : (Δ[0] ⟶ B) → X _⦋0⦌) (n : ℕ) (k : Fin (n+2))
    (f : (Λ[n+1,k] : SSet) ⊗ B ⟶ X) (g : Δ[n+1] ⊗ A ⟶ X),
    (Λ[n+1,k] : SSet) ◁ j ≫ f = Λ[n+1,k].ι ▷ A ≫ g →
    FixedRows f x → FixedRows g (fun a => x (a ≫ j)) →
    f ≫ p = snd _ _ ≫ d → g ≫ p = snd _ _ ≫ j ≫ d →
    ∃ z : Δ[n+1] ⊗ B ⟶ X, Λ[n+1,k].ι ▷ B ≫ z = f ∧ Δ[n+1] ◁ j ≫ z = g ∧
      FixedRows z x ∧ z ≫ p = snd _ _ ≫ d

/-- Last horns with both endpoint diagrams supplied, only the target constant. -/
def fixedTargetType : Prop :=
  ∀ {X : SSet.{u}} [Quasicategory X] (n : ℕ),
    let H := Λ[n+1,Fin.last (n+1)]
    ∀ (f : (H : SSet) ⊗ Δ[1] ⟶ X) (g : Δ[n+1] ⊗ (∂Δ[1] : SSet) ⟶ X)
      (y : X _⦋0⦌), (H : SSet) ◁ ∂Δ[1].ι ≫ f = H.ι ▷ _ ≫ g →
      ∀ b : Δ[0] ⟶ (∂Δ[1] : SSet), b ≫ ∂Δ[1].ι = stdSimplex.δ 0 →
      Δ[n+1] ◁ b ≫ g = SSet.const y →
      ∃ z : Δ[n+1] ⊗ Δ[1] ⟶ X, H.ι ▷ _ ≫ z = f ∧ Δ[n+1] ◁ ∂Δ[1].ι ≫ z = g

end Specs.JointFoundations.FND08
