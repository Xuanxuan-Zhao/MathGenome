import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.RingTheory.Noetherian.Defs

namespace FourVolumes.AN05.Expected

def germNoetherian : Prop := ∀ n : ℕ, ∀ I : Ideal (Rn n), I.FG

end FourVolumes.AN05.Expected
