import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AArrayData

open Filter
open OrdinaryV89 (ArithmeticSequence)
open scoped Topology

namespace ArithmeticShiftLaws.A1TransferSpec

open AArrayDataSpec

/-- Local Gowers bounds from nonvanishing correlations at fixed shifts (Theorem MA.1). -/
def transferStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (h : Fin k → ℤ) (d : ℕ+),
    Function.Injective h →
    ∃ (c₀ : ℝ → ℝ) (C₀' : ℝ), (∀ r > 0, 0 < c₀ r) ∧ 0 < C₀' ∧
      ∀ (N : ℕ → ℕ) (v : ℕ → Fin k → ArithmeticSequence)
        (α : Fin k → CoreSpec.CompletePhase) (ψ : PeriodicWeight d),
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
            c₀ ‖γ‖ ≤ L m B + C₀' * (m : ℝ) / (B : ℝ)) ∧
          ∃ (K : ℕ) (Bₘ : ℕ → ℕ), 1 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
            64 ≤ Bₘ m ∧ (∃ b : ℕ, Bₘ m = 2 ^ b) ∧
            m ≤ Bₘ m ∧ Bₘ m ≤ K * m ∧ c₀ ‖γ‖ / 2 ≤ L m (Bₘ m)

end ArithmeticShiftLaws.A1TransferSpec
