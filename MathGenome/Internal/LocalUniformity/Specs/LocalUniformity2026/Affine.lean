import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

namespace LocalUniformity.AffineSpec

/-- The all-Liouville, exponent-one case of logarithmically averaged Chowla.
The number of forms is `k + 1`, so the family is nonempty. -/
def affineStatement : Prop :=
  ∀ (k : ℕ) (a b : Fin (k + 1) → ℕ), (∀ i, 0 < a i) →
    Pairwise (fun i j => a i * b j ≠ a j * b i) →
    ∀ w : ArithmeticSequence, BoundedPeriodic w →
      UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
        (fun x => ‖logAverage x.1 x.2 (fun n => w n * ∏ i, liouville (a i * n + b i))‖)

end LocalUniformity.AffineSpec
