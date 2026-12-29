import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

open MeasureTheory
open scoped InnerProductSpace NNReal
namespace A056.LinearHolderSpec

def linearHolder : Prop :=
  ∀ {m : ℕ} (D : Disk m) (A : E m → E m →L[ℝ] E m) (F : E m → E m)
    (w : D.Pair 1) (a B H σ : ℝ),
    0 < a → 0 < B → 0 ≤ H → 0 < σ → σ < 1 →
    (∀ x ∈ D.domain, ∀ u v, ⟪A x u, v⟫_ℝ = ⟪A x v, u⟫_ℝ) →
    (∀ x ∈ D.domain, ∀ u, a * ‖u‖ ^ 2 ≤ ⟪A x u, u⟫_ℝ) →
    (∀ x ∈ D.domain, ∀ u, ⟪A x u, u⟫_ℝ ≤ B * ‖u‖ ^ 2) →
    (∀ x ∈ D.domain, ∀ y ∈ D.domain, ‖A x - A y‖ ≤ H * dist x y ^ σ) →
    (∀ x ∈ D.domain, ∀ y ∈ D.domain, ‖F x - F y‖ ≤ H * dist x y ^ σ) →
    D.SolvesDiv A F w →
    ∃ u : E m → E 1, u =ᵐ[D.measure] w.fst ∧
      Disk.jacobian u =ᵐ[D.measure] w.snd ∧
      ∀ β : ℝ≥0, 0 < β → (β : ℝ) < σ → D.LocalHolder 1 β u

end A056.LinearHolderSpec
