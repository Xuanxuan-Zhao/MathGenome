import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SmoothMax
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

namespace FourVolumes.AN05.Specs

def holomorphicPullback : Prop :=
  ∀ {m n : ℕ} {U : Set (Cn m)} {D : Set (Cn n)}
    {F : Cn m → Cn n} {u : Cn n → EReal},
    HolomorphicMapOn F U → Set.MapsTo F U D →
    IsPlurisubharmonicOn D u → IsPlurisubharmonicOn U (u ∘ F)

def pullbackAndSmoothMax : Prop := holomorphicPullback ∧ smoothMax

end FourVolumes.AN05.Specs
