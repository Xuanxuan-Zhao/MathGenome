import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def segmentTaylor : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (U : Set E) (f : E → F) (x h : E),
    IsOpen U → ContDiffOn ℝ (↑(k+1 : ℕ)) f U →
    (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
    f (x+h) - taylorPolynomial k f x h =
      (k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k •
        differentialDiagonal (higherDifferential (k+1) f (x + t • h)) h) ∧
    ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖higherDifferential (k+1) f (x + t • h)‖ ≤ M) →
      ‖f (x+h) - taylorPolynomial k f x h‖ ≤ M * ‖h‖^(k+1) / ((k+1).factorial : ℝ)

end Specs.FourVolumeAnalysis.AN02
