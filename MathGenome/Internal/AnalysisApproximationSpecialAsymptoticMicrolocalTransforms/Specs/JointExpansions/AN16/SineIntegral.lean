import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter MeasureTheory Real Topology
namespace Specs.JointExpansions.AN16

def dampedSineIntegral : Prop :=
  ∀ (a b : ℝ), 0 < a →
    (∫ w in Set.Ioi (0 : ℝ), exp (-a * w) * (sin (b * w) / w)) = arctan (b / a)

def sineIntegralTail : Prop :=
  ∀ (a B R : ℝ), 0 ≤ a → 0 < B → B ≤ R →
    |∫ w in B..R, exp (-a * w) * (sin w / w)| ≤ 3 / B

def tendsto_sineIntegral : Prop :=
  Tendsto (fun R : ℝ => ∫ w in (0 : ℝ)..R, sin w / w) atTop (𝓝 (π / 2))

end Specs.JointExpansions.AN16
