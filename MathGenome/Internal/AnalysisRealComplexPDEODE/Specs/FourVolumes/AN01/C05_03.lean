import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Darboux
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Specs.FourVolumes.AN01.C05_03
open _root_.SingleVariableAnalysis.Riemann

def newtonLeibniz : Prop :=
  ∀ (F g : ℝ → ℝ) (a b : ℝ), a ≤ b →
    ContinuousOn F (Set.Icc a b) →
    (∀ x ∈ Set.Ioo a b, HasDerivAt F (g x) x) →
    ∀ hg : RealIntegrable g a b, realIntegral g hg = F b - F a

end Specs.FourVolumes.AN01.C05_03
