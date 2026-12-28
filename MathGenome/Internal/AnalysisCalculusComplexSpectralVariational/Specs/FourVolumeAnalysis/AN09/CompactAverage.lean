import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ContinuousPart
import Mathlib.Analysis.Normed.Operator.Compact.Basic

open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone Filter MeasureTheory
namespace FourVolumeAnalysis.AN09
universe u

def CompactAverageSpec : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), SymmetricSpec.selfAdjoint A →
    ∀ U : UnitaryGroup H, StoneSpec.formula A U → ∀ x : H,
      x ∈ ContinuousPartSpec.continuousValue A ↔
      ∀ K : H →L[ℂ] H, IsCompactOperator K →
        Tendsto (fun T : ℝ => (∫ t in Set.Ioc 0 T, ‖K (U.operators (-t) x)‖ ^ 2) / T)
          atTop (nhds 0)

end FourVolumeAnalysis.AN09
