import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Fundamental
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction

namespace FourVolumes.EQ01.NonTemperedInverse.Spec

def statement : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
    ∃ E : Fundamental.Spec.WholeDist n ℂ,
      Fundamental.Spec.IsFundamentalSolution P E ∧
      E ∉ Set.range (P102.U4.restrictSchwartzStrong n ℂ)

end FourVolumes.EQ01.NonTemperedInverse.Spec
