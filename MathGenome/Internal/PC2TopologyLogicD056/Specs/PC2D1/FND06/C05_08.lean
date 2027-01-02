import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import Mathlib.SetTheory.Ordinal.Basic

namespace PC2D1.FND06.C05_08
open Analytic Filter Spaces
universe u v
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

def Comparison (A : Set X) (φ : ℕ → X → Ordinal.{1})
    (R : Ordinal.{1} → Ordinal.{1} → Prop) : Prop :=
  (∃ L : Set (ℕ × X × X), analytic L ∧
    ∀ n x y, y ∈ A → ((n,x,y) ∈ L ↔ x ∈ A ∧ R (φ n x) (φ n y))) ∧
  coanalytic {p : ℕ × X × X | p.2.1 ∈ A ∧
    (p.2.2 ∉ A ∨ R (φ p.1 p.2.1) (φ p.1 p.2.2))}

def IsScale (A : Set X) (φ : ℕ → X → Ordinal.{1}) : Prop :=
  Comparison A φ (· < ·) ∧ Comparison A φ (· ≤ ·) ∧
  ∀ (s : ℕ → X) (l : ℕ → Ordinal.{1}), (∀ i, s i ∈ A) →
    (∀ n, ∀ᶠ i in atTop, φ n (s i) = l n) →
    ∃ x ∈ A, Tendsto s atTop (nhds x) ∧ ∀ n, φ n x ≤ l n

namespace Expected
def scale : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    coanalytic A → ∃ φ, IsScale A φ

def uniformization : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] (P : Set (X × Y)),
    coanalytic P → ∃ G, coanalytic G ∧ IsUniformization P G

def borelUniformization : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] (P : Set (X × Y)),
    @MeasurableSet _ (borel (X × Y)) P → ∃ G, coanalytic G ∧ IsUniformization P G
end Expected
end PC2D1.FND06.C05_08
