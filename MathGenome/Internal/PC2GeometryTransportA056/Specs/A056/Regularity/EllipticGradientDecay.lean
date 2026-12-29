import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FrozenEllipticComparison

noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace
namespace A056.GradientDecay
open Frozen
variable {m : ℕ} {D : Disk m}

def U (w : D.Pair 1) (y : E m) (r : ℝ) :=
  ∫ x in ball y r, ‖grad w x‖ ^ 2 ∂euclideanVolume m

def osc (w : D.Pair 1) (y : E m) (r : ℝ) :=
  ⨅ b : E m, ∫ x in ball y r, ‖grad w x - b‖ ^ 2 ∂euclideanVolume m

def decay : Prop :=
  ∀ {m : ℕ} (D : Disk m) (A : E m → E m →L[ℝ] E m) (F : E m → E m)
    (w : D.Pair 1) (a B H σ β δ : ℝ),
    0 < a → 0 < B → 0 ≤ H → 0 < σ → σ < 1 → 0 < β → β < σ →
    0 < δ → δ < σ - β → δ < (m : ℝ) / 4 →
    (∀ x ∈ D.domain, ∀ u v, ⟪A x u, v⟫_ℝ = ⟪A x v, u⟫_ℝ) →
    (∀ x ∈ D.domain, ∀ u, a * ‖u‖ ^ 2 ≤ ⟪A x u, u⟫_ℝ) →
    (∀ x ∈ D.domain, ∀ u, ⟪A x u, u⟫_ℝ ≤ B * ‖u‖ ^ 2) →
    (∀ x ∈ D.domain, ∀ y ∈ D.domain, ‖A x - A y‖ ≤ H * dist x y ^ σ) →
    (∀ x ∈ D.domain, ∀ y ∈ D.domain, ‖F x - F y‖ ≤ H * dist x y ^ σ) →
    D.SolvesDiv A F w →
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ y : E m, ball y R ⊆ D.domain →
      ∀ r : ℝ, 0 < r → r ≤ R →
        U w y r ≤ C * r ^ ((m : ℝ) - 2 * δ) ∧
        osc w y r ≤ C * r ^ ((m : ℝ) + 2 * β)

end A056.GradientDecay
