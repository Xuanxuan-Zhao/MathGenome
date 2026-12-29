import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

namespace FourVolumes.AN05.Expected

def hartogsSeparate : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ},
    SeparatelyHolomorphicOn f U → HolomorphicOn f U

end FourVolumes.AN05.Expected
