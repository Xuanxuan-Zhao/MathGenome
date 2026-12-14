import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace LocalUniformity.LogChowlaSpec

/-- Logarithmic cancellation for mixed positive powers on distinct affine forms.
The number of forms is `k + 1`. The limit is uniform on the closed logarithmic
windows with `2 ≤ ω ≤ X` as `ω` tends to infinity. -/
def chowlaStatement : Prop :=
  ∀ (k : ℕ) (a b e : Fin (k + 1) → ℕ), (∀ i, 0 < a i) →
    Pairwise (fun i j => a i * b j ≠ a j * b i) →
    (∀ i, 0 < e i) → (∃ i, Odd (e i)) →
    ∀ (f : Fin (k + 1) → ArithmeticSequence), (∀ i, f i = liouville ∨ f i = moebius) →
    ∀ w : ArithmeticSequence, BoundedPeriodic w →
      UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
        (fun x => ‖logAverage x.1 x.2
          (fun n => w n * ∏ i, f i (a i * n + b i) ^ e i)‖)

end LocalUniformity.LogChowlaSpec
