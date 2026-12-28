import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Filter Complex
namespace FourVolumeAnalysis.AN09

/-- Integration against ν is written using its density relative to |ν|.
The first conjunct verifies this representation on every measurable set. -/
def WienerAverageSpec : Prop :=
  ∀ (ν : ComplexMeasure ℝ) [IsFiniteMeasure ν.variation],
    (∀ s : ℝ, ν.variation {s} = 0) →
    (∀ S : Set ℝ, MeasurableSet S →
      (∫ s in S, ν.rnDeriv ν.variation s ∂ν.variation) = ν S) ∧
    Tendsto (fun T : ℝ => (∫ t in Set.Ioc 0 T,
      ‖∫ s, exp (↑t * (-(s : ℂ) * I)) * ν.rnDeriv ν.variation s ∂ν.variation‖ ^ 2) / T)
      atTop (nhds 0)

end FourVolumeAnalysis.AN09
