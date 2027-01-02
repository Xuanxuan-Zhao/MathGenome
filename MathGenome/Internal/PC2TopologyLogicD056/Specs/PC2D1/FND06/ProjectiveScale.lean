import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Projective
import Mathlib.SetTheory.Ordinal.Basic

namespace PC2D1.FND06.ProjectiveScale
open Filter

/-- The extended comparison, with the index as a coordinate. A point outside
B loses to every point of B, even for strict comparison. -/
def comparison.{u,v} {X : Type u} (B : Set X) (φ : ℕ → B → Ordinal.{v})
    (r : Ordinal.{v} → Ordinal.{v} → Prop) : Set (ℕ × X × X) :=
  {p | ∃ hu : p.2.1 ∈ B, p.2.2 ∉ B ∨
    ∃ hv : p.2.2 ∈ B, r (φ p.1 ⟨p.2.1, hu⟩) (φ p.1 ⟨p.2.2, hv⟩)}

/-- Stabilization is required separately for each norm. The limit is
taken in the ambient space, so its membership is part of the conclusion. -/
def IsScale.{u,v} {X : Type u} [TopologicalSpace X] (B : Set X)
    (φ : ℕ → B → Ordinal.{v}) : Prop :=
  ∀ (z : ℕ → B) (x : X) (a : ℕ → Ordinal.{v}),
    Tendsto (fun j => (z j : X)) atTop (nhds x) →
    (∀ i, ∀ᶠ j in atTop, φ i (z j) = a i) →
    ∃ hx : x ∈ B, ∀ i, φ i ⟨x, hx⟩ ≤ a i

/-- Supply the pointclass on the comparison space, e.g. Projective.pi n
or Projective.sigma n, for both uniform tests. -/
def IsGammaScale.{u,v} {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (Γ : Set (ℕ × X × X) → Prop) (B : Set X) (φ : ℕ → B → Ordinal.{v}) : Prop :=
  IsScale B φ ∧ Γ (comparison B φ (· ≤ ·)) ∧ Γ (comparison B φ (· < ·))

namespace Expected
def comparisonType.{u,v} := {X : Type u} → (B : Set X) → (ℕ → B → Ordinal.{v}) →
  (Ordinal.{v} → Ordinal.{v} → Prop) → Set (ℕ × X × X)
def IsScaleType.{u,v} := {X : Type u} → [TopologicalSpace X] → (B : Set X) →
  (ℕ → B → Ordinal.{v}) → Prop
def IsGammaScaleType.{u,v} := {X : Type u} → [TopologicalSpace X] → [PolishSpace X] →
  (Set (ℕ × X × X) → Prop) → (B : Set X) → (ℕ → B → Ordinal.{v}) → Prop
end Expected
end PC2D1.FND06.ProjectiveScale
