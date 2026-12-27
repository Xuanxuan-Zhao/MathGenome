import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.IntegerBessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesselSquare

open MeasureTheory P102.Fractional
open scoped ENNReal
open P102.U2.CZLpData (Exponent)
open Specs.AN06.Fourier.Tempered (regularLp)
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
open Specs.JointAnalysis.AN11.Bessel (JValue)

namespace Specs.JointAnalysis.AN11

/-- Identify f with its regular distribution. The witness g represents J^s f,
so its norm is the Bessel norm. Both bounds apply when p = 2. -/
def weakDerivativesBessel : Prop :=
  integerBessel ∧
  ∀ (d : ℕ) (s : ℝ) (p : Exponent), 0 < s → s < 1 →
    ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
      (p.val ≤ 2 → ∀ f : EuclideanLp d p.val, seminorm Set.univ s p.val f < ∞ →
        ∃ g : EuclideanLp d p.val, regularLp g = JValue s (regularLp f) ∧
          ‖g‖ₑ ≤ A * (‖f‖ₑ + seminorm Set.univ s p.val f)) ∧
      (2 ≤ p.val → ∀ T : P102.Specs.U3.WeakTempered d, ∀ g : EuclideanLp d p.val,
        regularLp g = JValue s T →
        ∃ f : EuclideanLp d p.val, regularLp f = T ∧ seminorm Set.univ s p.val f < ∞ ∧
          ‖f‖ₑ + seminorm Set.univ s p.val f ≤ B * ‖g‖ₑ)

end Specs.JointAnalysis.AN11
