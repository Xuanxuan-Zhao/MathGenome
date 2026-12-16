import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredRecovery

open Filter
open scoped Topology

namespace ShiftLimits.CentredDenseSpec

open VaryingRecordsSpec (Model)
open CentredSpec (PredictionHypotheses correlation fullCorrelation blockMoment)
open OrdinaryV89.AffinePublicSpec (Prediction)

noncomputable section

/-- The large prime interval mean retains at least half the centred correlation. -/
def lowerCorrelationStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ) (hμ : ‖μ‖ ≤ 1),
    ∀ (h : Fin k → ℤ) (hh : Function.Injective h)
      (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0)
      (B : ℕ) (P J : ℕ → ℕ+) (D : ∀ n, Prediction A 1 B (P n) (J n)),
      PredictionHypotheses A B P J D →
      ‖correlation A μ h‖ / 2 ≤
        liminf (fun n => ‖fullCorrelation μ hμ h hh h₀ (D n).vector‖) atTop

/-- The block moment has a positive lower bound uniform in the prime-scale
separation. The normalization constant depends only on the shifts and order. -/
def denseStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0),
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Model k hk) (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (γ : ℂ),
        correlation A μ h = γ → γ ≠ 0 →
        ∀ (B : ℕ) (P J : ℕ → ℕ+) (D : ∀ n, Prediction A 1 B (P n) (J n)),
          PredictionHypotheses A B P J D →
          0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
            (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
              liminf (fun n => blockMoment μ hμ (D n).vector (2 ^ k)) atTop

end

end ShiftLimits.CentredDenseSpec
