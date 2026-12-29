import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull
import Mathlib.Analysis.Convex.Basic

namespace FourVolumes.AN05.Expected

/-- The convex-domain assertion of Example 3.5. -/
def convexDomainHolomorphicallyConvex : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsDomain D → Convex ℝ D → IsHolomorphicallyConvex D

end FourVolumes.AN05.Expected
