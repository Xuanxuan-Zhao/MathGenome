import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData

open Filter
open OrdinaryV89 (ArithmeticSequence)
open scoped Topology

namespace ComplexShiftLimits.Companion.TransferSpec

open ArrayDataSpec

/-- Companion Theorem 1.1. The lower-bound constant depends on the modulus
of the limiting correlation, and both constants are uniform in the rows,
the weight of the given period, and the window and prefix scales. -/
def transferStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (h : Fin k → ℤ) (d : ℕ+),
    Function.Injective h →
    ∃ (c₀ : ℝ → ℝ) (C₀ : ℝ), (∀ r > 0, 0 < c₀ r) ∧ 0 < C₀ ∧
      ∀ (N : ℕ → ℕ) (v : ℕ → Fin k → ArithmeticSequence)
        (α : Fin k → ShiftSpec.Phase) (ψ : PeriodicWeight d),
        ArrayHypothesis N v α →
        0 < limsup (fun l => ‖weightedCorrelation (N l) ψ h (v l)‖) atTop →
        ∃ (φ : ℕ → ℕ) (γ : ℂ) (L : ℕ → ℕ → ℝ),
          StrictMono φ ∧ γ ≠ 0 ∧
          Tendsto (fun l => weightedCorrelation (N (φ l)) ψ h (v (φ l)))
            atTop (𝓝 γ) ∧
          (∀ m B : ℕ, 1 ≤ m → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
            Tendsto (fun l => firstWindowAverage hk m B (N (φ l)) (v (φ l)))
              atTop (𝓝 (L m B))) ∧
          (∀ m B : ℕ, 1 ≤ m → 4 * m ≤ B → 64 ≤ B → (∃ b : ℕ, B = 2 ^ b) →
            c₀ ‖γ‖ ≤ L m B + C₀ * (m : ℝ) / (B : ℝ)) ∧
          ∃ (K : ℕ) (Bₘ : ℕ → ℕ), ∀ m : ℕ, 1 ≤ m →
            64 ≤ Bₘ m ∧ (∃ b : ℕ, Bₘ m = 2 ^ b) ∧
            m ≤ Bₘ m ∧ Bₘ m ≤ K * m ∧ c₀ ‖γ‖ / 2 ≤ L m (Bₘ m)

end ComplexShiftLimits.Companion.TransferSpec
