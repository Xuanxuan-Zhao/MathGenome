import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRadialTransport
import Mathlib.MeasureTheory.Function.EssSup

open MeasureTheory Set
namespace A056.OT.Radial

def annulusModulusSpec : Prop :=
  ∀ {n : ℕ} {a b R : ℝ} {f g θ : ℝ → ℝ}, 2 ≤ n → 0 < a → a < b → 0 < R →
    Bounds f a b → Bounds g 0 R →
    IsProbabilityMeasure (law n f a b) → IsProbabilityMeasure (law n g 0 R) →
    Matches n f g a b R θ →
    (∀ s r : ℝ, a ≤ s → s ≤ r → r ≤ b →
      (θ r - θ s)^n ≤
        (n : ℝ) * essSup f (volume.restrict (Ioo a b)) * b^(n-1) * (r-s) /
          essInf g (volume.restrict (Ioo 0 R))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x y : E n, ‖x‖ ∈ Icc a b → ‖y‖ ∈ Icc a b →
      ‖transport θ x - transport θ y‖ ≤ C * ‖x - y‖ ^ (1 / (n : ℝ))) ∧
    (∀ c d : ℝ, (∀ᵐ t ∂volume.restrict (Ioo a b), f t = c) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 R), g t = d) →
      (∀ r ∈ Icc a b, θ r = R * ((r^n - a^n) / (b^n - a^n)) ^ (1 / (n : ℝ))) ∧
      ∀ u : E n, ‖u‖ = 1 → ∀ α : ℝ, 1 / (n : ℝ) < α →
        ∀ C δ : ℝ, 0 < C → 0 < δ → ∃ r ∈ Ioo a b, r - a < δ ∧
          C * ‖r • u - a • u‖ ^ α < ‖transport θ (r • u) - transport θ (a • u)‖)

end A056.OT.Radial
