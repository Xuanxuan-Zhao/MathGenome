import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Evolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_02
import MathGenome.Internal.LinearPDE.P201.Common.IntegratedMild

open ExpandedFA.Semigroups MeasureTheory Set
open scoped NNReal

namespace FourVolumes.EQ01.D02_02
open FourVolumes.EQ01.Evolution

theorem primitive_equation {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : C0Semigroup 𝕜 X) (b : ℝ≥0) (hb : 0 < (b : ℝ))
    (x : X) (f : ℝ → X) (hf : IntegrableOn f (Icc 0 (b : ℝ))) :
    IsIntegratedSolution S b x f (mildSolution S x f) ∧
      ∀ u : ℝ → X, IsIntegratedSolution S b x f u →
        EqOn u (mildSolution S x f) (Icc 0 (b : ℝ)) := by
  obtain ⟨_, _, hsol, hiff⟩ :=
    P201.Common.IntegratedMild.integrated_well_posedness S b hb x f hf
  exact ⟨hsol, fun u hu => ((hiff u).mp hu).2⟩

end FourVolumes.EQ01.D02_02
