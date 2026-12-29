import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

open MeasureTheory Metric
open scoped InnerProductSpace
namespace A056.HarmonicApproxSpec
open Disk

def approximation : Prop :=
  ∀ {m : ℕ} (q : ℕ) (D : Disk m), D.center = 0 →
    ∀ C₀ : ℝ, 0 < C₀ → ∀ τ : ℝ, 0 < τ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : D.Pair q, g ∈ D.W12 q → ‖g.snd‖ ^ 2 ≤ C₀ →
      (∀ φ : E m → E q, D.IsTest φ →
        |∫ x, ⟪jacobian φ x, g.snd x⟫_ℝ ∂D.measure| ≤
          ε * ⨆ x : D.domain, ‖jacobian φ x‖) →
      ∃ w : D.Pair q, w ∈ D.W12 q ∧
        (∃ u : E m → E q, D.IsHarmonic u ∧ w.fst =ᵐ[D.measure] u ∧
          w.snd =ᵐ[D.measure] jacobian u) ∧
        ‖w.snd‖ ^ 2 ≤ C₀ ∧ ‖g.fst - w.fst‖ ^ 2 ≤ τ

def estimates : Prop :=
  ∀ {m : ℕ} (q : ℕ) (D : Disk m), D.center = 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ u : E m → E q, D.IsHarmonic u →
      (MemLp u 2 D.measure → ‖u 0‖ ≤ C * Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂D.measure)) ∧
      (MemLp (jacobian u) 2 D.measure →
        ∀ ρ : ℝ, 0 < ρ → ρ < D.radius / 4 → ∀ y ∈ ball (0 : E m) ρ,
          ‖u y - u 0 - fderiv ℝ u 0 y‖ ≤
            C * ρ ^ 2 * Real.sqrt (∫ x, ‖jacobian u x‖ ^ 2 ∂D.measure))

end A056.HarmonicApproxSpec
