import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

namespace FourVolumes.AN05.Specs

/-- The extended logarithm takes value bottom at every zero of g. -/
def logPSH : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {g : Cn n → ℂ}, IsOpen D → HolomorphicOn g D →
    IsPlurisubharmonicOn D (fun z => ENNReal.log (ENNReal.ofReal ‖g z‖))

end FourVolumes.AN05.Specs
