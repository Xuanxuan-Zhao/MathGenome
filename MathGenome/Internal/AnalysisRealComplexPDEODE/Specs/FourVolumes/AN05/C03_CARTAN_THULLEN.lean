import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull

namespace FourVolumes.AN05.Expected

def cartanThullen : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsDomain D →
    (IsDomainOfHolomorphy D ↔ IsHolomorphicallyConvex D)

def hullDistance : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomainOfHolomorphy D →
    K ⊆ D → K.Nonempty → IsCompact K →
    (⨅ z ∈ holomorphicHull D K, supComplementDistance D z) =
      ⨅ z ∈ K, supComplementDistance D z

end FourVolumes.AN05.Expected
