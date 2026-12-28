import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF

open MeasureTheory VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence VariationalNotes.Sobolev.Minors

namespace FourVolumeAnalysis.AN17

def MeanMinorsSpec : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (A : Gradient m n) (φ : VectorTest (unitCube n) m),
    (∫ x, allMinors (A + classicalGradient (φ : Domain n → State m) x)
      ∂domainMeasure (unitCube n)) = allMinors A ∧
    (∫ x, A + classicalGradient (φ : Domain n → State m) x
      ∂domainMeasure (unitCube n)) = A

end FourVolumeAnalysis.AN17
