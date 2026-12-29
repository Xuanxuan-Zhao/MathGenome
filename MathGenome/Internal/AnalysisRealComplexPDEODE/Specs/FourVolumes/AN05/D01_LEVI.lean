import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH

namespace FourVolumes.AN05.Expected

def leviProblem : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsDomain D →
    (IsPseudoconvex D ↔ IsHolomorphicallyConvex D) ∧
    (IsHolomorphicallyConvex D ↔ IsDomainOfHolomorphy D)

end FourVolumes.AN05.Expected
