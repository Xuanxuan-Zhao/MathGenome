import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CantorPath

open Set MeasureTheory FourVolumes.EQ02 Specs.FourVolumes.AN01

namespace Specs.FourVolumes.EQ02.D02_03
universe u

def iff_integralType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s : ℝ} {ξ : E},
    LocalCaratheodory U f → OrdConnected I → GraphIn U I x → s ∈ I →
    ((LocallyACOn I x ∧ (∀ᵐ t ∂volume.restrict I, HasDerivAt x (f t (x t)) t) ∧ x s = ξ) ↔
      ContinuousOn x I ∧ ∀ t ∈ I, x t = ξ + ∫ r in s..t, f r (x r))

def cantor_counterexampleType : Prop :=
  LocalCaratheodory (univ : Set (ℝ × ℝ)) (fun _ _ => 0) ∧
  ContinuousOn cantorPath (Icc 0 1) ∧ cantorPath 0 = 0 ∧
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt cantorPath 0 t) ∧
  (¬ (∀ t ∈ Icc (0 : ℝ) 1, cantorPath t = 0 + ∫ _r in (0 : ℝ)..t, (0 : ℝ))) ∧
  ¬ LocallyACOn (Icc 0 1) cantorPath

end Specs.FourVolumes.EQ02.D02_03
