import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_02

open Set Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def scalar_lagrange : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (U : Set E) (f : E → ℝ) (x h : E),
    IsOpen U → ContDiffOn ℝ (↑(k+1 : ℕ)) f U →
    (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) → h ≠ 0 →
    ∃ c ∈ Ioo (0 : ℝ) 1, f (x+h) - taylorPolynomial k f x h =
      differentialDiagonal (higherDifferential (k+1) f (x + c • h)) h /
        ((k+1).factorial : ℝ)

def vector_lagrange_failure : Prop :=
  let g := fun t : ℝ => (t^2, t^3)
  ContDiff ℝ 1 g ∧ g 1 - g 0 = (1, 1) ∧
    ¬ ∃ c ∈ Ioo (0 : ℝ) 1, g 1 - taylorPolynomial 0 g 0 1 =
      differentialDiagonal (higherDifferential 1 g c) 1

end Specs.FourVolumeAnalysis.AN02
