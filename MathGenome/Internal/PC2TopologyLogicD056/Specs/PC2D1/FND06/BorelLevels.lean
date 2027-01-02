import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.SetTheory.Cardinal.Regular

namespace PC2D1.FND06.BorelLevels
open Ordinal TopologicalSpace
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- The classes are used for positive countable ordinals. -/
def Additive (ξ : Ordinal.{0}) (s : Set X) : Prop :=
  (ξ = 1 ∧ IsOpen s) ∨
  (1 < ξ ∧ ∃ a : ℕ → Set X, (∀ n, ∃ η : Ordinal.{0}, 1 ≤ η ∧
    ∃ _ : η < ξ, Additive η (a n)ᶜ) ∧ (⋃ n, a n) = s)
termination_by ξ

def Multiplicative (ξ : Ordinal.{0}) (s : Set X) : Prop := Additive ξ sᶜ

def Ambiguous (ξ : Ordinal.{0}) (s : Set X) : Prop :=
  Additive ξ s ∧ Multiplicative ξ s

namespace Expected
def ClassType := {X : Type u} → [TopologicalSpace X] → Ordinal.{0} → Set X → Prop

def exhaustion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] (s : Set X),
    @MeasurableSet X (borel X) s ↔ ∃ ξ : Ordinal.{0}, 1 ≤ ξ ∧ ξ < ω₁ ∧ Additive ξ s

def higher : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {ξ η : Ordinal.{0}}
    {s : Set X}, 1 ≤ ξ → ξ < η → (Additive ξ s ∨ Multiplicative ξ s) → Ambiguous η s

def closure : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {ξ : Ordinal.{0}}, 1 ≤ ξ →
    (∀ a : ℕ → Set X, (∀ n, Additive ξ (a n)) → Additive ξ (⋃ n, a n)) ∧
    Additive ξ (Set.univ : Set X) ∧
    (∀ s t : Set X, Additive ξ s → Additive ξ t → Additive ξ (s ∩ t)) ∧
    (∀ a : ℕ → Set X, (∀ n, Multiplicative ξ (a n)) → Multiplicative ξ (⋂ n, a n)) ∧
    Multiplicative ξ (∅ : Set X) ∧
    (∀ s t : Set X, Multiplicative ξ s → Multiplicative ξ t → Multiplicative ξ (s ∪ t))

def traces : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (D : Set X) (s : Set D) (ξ : Ordinal.{0}),
    (Additive ξ s ↔ ∃ t : Set X, Additive ξ t ∧ Subtype.val ⁻¹' t = s) ∧
    (Multiplicative ξ s ↔ ∃ t : Set X, Multiplicative ξ t ∧ Subtype.val ⁻¹' t = s)

def preimages : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {f : X → Y}, Continuous f → ∀ (s : Set Y) (ξ : Ordinal.{0}),
    (Additive ξ s → Additive ξ (f ⁻¹' s)) ∧
    (Multiplicative ξ s → Multiplicative ξ (f ⁻¹' s)) ∧
    (Ambiguous ξ s → Ambiguous ξ (f ⁻¹' s))
end Expected
end PC2D1.FND06.BorelLevels
