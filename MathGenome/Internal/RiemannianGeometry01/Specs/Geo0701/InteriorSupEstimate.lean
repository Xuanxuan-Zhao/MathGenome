import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SobolevSpace

open Set Metric MeasureTheory
open scoped ContDiff BigOperators

namespace Geo0701.Specs

/-- A nonsharp interior bound for the classical derivatives of a smooth function
on a Euclidean ball. The function is represented by a total function, with
smoothness and the derivative norms restricted to the outer ball. -/
def InteriorSupEstimate : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (ℓ : ℕ) (a b : P102.U4.Space n) (R r : ℝ),
    0 < r → closure (ball b r) ⊆ ball a R →
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : P102.U4.Space n → ℝ), ContDiffOn ℝ ∞ v (ball a R) →
        (∀ β : P102.U4.SobolevIndex n (ℓ + n),
          MemLp (P102.U4.multiPartial v β.val) 2 (volume.restrict (ball a R))) →
        ∀ (α : P102.U4.SobolevIndex n ℓ) (x : P102.U4.Space n), x ∈ ball b r →
          ‖P102.U4.multiPartial v α.val x‖ ≤
            C * ∑ β : P102.U4.SobolevIndex n (ℓ + n),
              (eLpNorm (P102.U4.multiPartial v β.val) 2
                (volume.restrict (ball a R))).toReal

end Geo0701.Specs
