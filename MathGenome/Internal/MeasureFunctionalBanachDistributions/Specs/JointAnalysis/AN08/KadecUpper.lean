import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
namespace Specs.JointAnalysis.AN08.KadecUpper
open SignLaw

/-- The same upper Khintchine constant works for every measure, in particular
Lebesgue measure restricted to the real unit interval. -/
def upperType : Prop :=
  ∀ p : ℝ, 2 < p → ∃ B : ℝ, 0 < B ∧
    (∀ (N : ℕ) (a : Fin N → ℝ),
      moment p (signSum a) ≤ B * Real.sqrt (∑ i, a i ^ 2)) ∧
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (N : ℕ)
      (v : Fin N → Lp ℝ (ENNReal.ofReal p) μ), (∀ i, ‖v i‖ = 1) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ (b : Fin N → ℝ) (ω : Fin N → Bool),
        ‖∑ i, (sign i ω * b i) • v i‖ ≤ C * ‖∑ i, b i • v i‖) →
      ∀ a : Fin N → ℝ, ‖∑ i, a i • v i‖ ≤ C * B * Real.sqrt (∑ i, a i ^ 2)

end Specs.JointAnalysis.AN08.KadecUpper
