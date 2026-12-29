import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StrictOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Real
namespace FourVolumes.EQ02.C06_02Types

def comparison : Prop :=
  StrictOrderTypes.right ∧ StrictOrderTypes.rightStart ∧
  StrictOrderTypes.left ∧ StrictOrderTypes.leftStart

def lifetime : Prop :=
  let f := fun t y : ℝ => t ^ 2 + y ^ 2
  ∃ I y T, MaximalClassicalSolution univ f I y ∧ BasedAt I y 0 1 ∧
    (∀ J z, ClassicalIVP univ f J z 0 1 → ExtendsCurve J z I y) ∧
    IsLUB I T ∧ π / 4 < T ∧ T < 1

end FourVolumes.EQ02.C06_02Types
