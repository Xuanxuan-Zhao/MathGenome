import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PD
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProjectiveScale

namespace PC2D1.FND06.D01_12
open Projective ProjectiveScale Spaces
universe u v

def oddLevel (m : ℕ) : ℕ+ := ⟨2*m+1, Nat.succ_pos _⟩

def Properties (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (Γ : {Z : Type u} → [TopologicalSpace Z] → [PolishSpace Z] → Set Z → Prop)
    (Λ : {Z : Type (max u v)} → [TopologicalSpace Z] → [PolishSpace Z] → Set Z → Prop) :
    Prop :=
  (∀ A : Set X, Γ A →
    (∃ φ : ℕ → A → Ordinal.{u}, IsGammaScale Γ A φ) ∧
    ∃ ρ : A → Ordinal.{u},
      Γ {p : X × X | ∃ h : p.1 ∈ A, p.2 ∉ A ∨
        ∃ k : p.2 ∈ A, ρ ⟨p.1,h⟩ ≤ ρ ⟨p.2,k⟩} ∧
      Γ {p : X × X | ∃ h : p.1 ∈ A, p.2 ∉ A ∨
        ∃ k : p.2 ∈ A, ρ ⟨p.1,h⟩ < ρ ⟨p.2,k⟩}) ∧
  (∀ {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] (P : Set (X × Y)),
    Λ P → ∃ G, Λ G ∧ IsUniformization P G)

def Expected.periodicity : Prop :=
  PD → ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (m : ℕ),
    Properties.{u,v} X (fun A => pi (oddLevel m) A) (fun A => pi (oddLevel m) A) ∧
    Properties.{u,v} X (fun A => sigma (oddLevel m + 1) A)
      (fun A => sigma (oddLevel m + 1) A)

def Expected.projectiveUniformization : Prop :=
  PD → ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] (P : Set (X × Y)),
    projective P → ∃ G, projective G ∧ IsUniformization P G

end PC2D1.FND06.D01_12
