import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData

open Filter
open scoped Topology

namespace ComplexShiftLimits.Companion.InverseSubsequenceSpec

open ArrayDataSpec

/-- Simultaneous extraction for the weighted inverse argument. The marked
site becomes site zero, and a new site can be placed at a nonnegative shift
so its constant phase contributes one at every sampled positive integer. -/
def extractStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (N : ℕ → ℕ) (h : Fin k → ℤ)
    (ψ : ℕ → PeriodicWeight d) (f : ℕ → Fin k → ShiftSpec.Phase)
    (mark : ℕ → Fin k) (δ : ℝ),
    (∀ l, 0 < N l) → Tendsto N atTop atTop → Function.Injective h → 0 < δ →
    (∀ l, δ ≤ ‖weightedCorrelation (N l) (ψ l) h
      (fun j => (f l j).toArithmeticSequence)‖) →
    ∃ (σ : ℕ → ℕ) (marked : Fin k) (e : Fin k ↪ Fin (max 2 k))
      (H : Fin (max 2 k) → ℤ) (g : ℕ → Fin (max 2 k) → ShiftSpec.Phase)
      (w : PeriodicWeight d) (α : Fin (max 2 k) → ShiftSpec.Phase) (γ : ℂ),
      StrictMono σ ∧ (∀ l, mark (σ l) = marked) ∧ (e marked).val = 0 ∧
      (∀ j, H (e j) = h j) ∧ (∀ l j, g l (e j) = f (σ l) j) ∧
      (∀ j, j ∉ Set.range e → 0 ≤ H j ∧ ∀ l, g l j = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ r,
        ‖(ψ (σ l) r : ℂ) - (w r : ℂ)‖ < ε) ∧
      (∀ j n, Tendsto (fun l => g l j n) atTop (𝓝 (α j n))) ∧
      TransferHypotheses (N ∘ σ) H (fun l j => (g l j).toArithmeticSequence) α ∧
      Tendsto (fun l => weightedCorrelation (N (σ l)) w H
        (fun j => (g l j).toArithmeticSequence) -
          weightedCorrelation (N (σ l)) (ψ (σ l)) h
            (fun j => (f (σ l) j).toArithmeticSequence)) atTop (𝓝 0) ∧
      δ ≤ ‖γ‖ ∧
      Tendsto (fun l => weightedCorrelation (N (σ l)) w H
        (fun j => (g l j).toArithmeticSequence)) atTop (𝓝 γ)

end ComplexShiftLimits.Companion.InverseSubsequenceSpec
