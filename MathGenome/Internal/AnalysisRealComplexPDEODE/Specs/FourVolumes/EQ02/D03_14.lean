import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions

open Set
namespace FourVolumes.EQ02.D03_14

def MotionLost : Prop :=
  let F : ℝ → Set ℝ := fun _ => {-1, 1}
  let S := InclusionPathsFrom univ F 1 0
  CompactValuesOn univ F ∧ ¬ ConvexValuesOn univ F ∧
    (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ closure S ∧ 0 ∉ S ∧ ¬ IsClosed S

end FourVolumes.EQ02.D03_14
