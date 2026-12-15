import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PredictionDefs

open Filter
open scoped Topology

namespace OrdinaryV89.NonmultiplicativeSpec

/-- A sign sequence on the positive integers. -/
def Signs (b : ArithmeticSequence) : Prop :=
  ∀ n : ℕ, 0 < n → b n = 1 ∨ b n = -1

/-- Ordinary cancellation for each nonempty family of distinct integer shifts. -/
def ShiftCancellation (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (h : Fin (k + 1) → ℤ), Function.Injective h →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ)
      (fun n => ∏ i, zeroExtend b ((n : ℤ) + h i))) atTop (𝓝 0)

/-- A nonmultiplicative target satisfying both cube tests and recovered from
the single permitted observation `g(n+1)`. -/
def counterexampleStatement : Prop :=
  ∃ g u : ArithmeticSequence,
    CompletelyMultiplicative g ∧ Signs g ∧ ShiftCancellation g ∧
    g 2 = 1 ∧ g 3 = 1 ∧ g 7 = -1 ∧
    (∀ n : ℕ, 0 < n → u n = g (n + 1)) ∧
    Signs u ∧ ShiftCancellation u ∧ U u ∧ C u ∧
    u 2 * u 3 ≠ u 6 ∧ ¬ Multiplicative u ∧
    (∀ n : ℕ, 0 < n → u n * g (n + 1) = 1) ∧
    (∃ F : ExternalObservations 1, (F.forms 0).a = 1 ∧ (F.forms 0).c = 1 ∧
      F.factors 0 = g ∧ ∀ n : ℕ, 0 < n → (F.point (n : ℤ) 0 : ℂ) = u n) ∧
    ¬ P u

end OrdinaryV89.NonmultiplicativeSpec
