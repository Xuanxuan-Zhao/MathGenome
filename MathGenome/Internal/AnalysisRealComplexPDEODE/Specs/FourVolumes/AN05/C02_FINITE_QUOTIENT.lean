import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FreeAnalyticQuotient
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace FourVolumes.AN05.Expected

def finiteQuotient : Prop := freeAnalyticQuotient
def germUFD : Prop := ∀ n : ℕ, UniqueFactorizationMonoid (Rn n)
def germIntegrallyClosed : Prop := ∀ n : ℕ, IsIntegrallyClosed (Rn n)

end FourVolumes.AN05.Expected
