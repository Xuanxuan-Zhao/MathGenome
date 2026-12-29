import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.OrdinarySheets

namespace FourVolumes.AN05.Expected

/-- The zero germ of every prime exists and has exactly that vanishing ideal. -/
def primeIdeal : Prop :=
  ∀ {n : ℕ} (P : Ideal (Rn n)) [P.IsPrime],
    ∃ S : AnalyticSetGerm (0 : Cn n), IsZeroGermOf P S ∧ germVanishingIdeal S = P

end FourVolumes.AN05.Expected
