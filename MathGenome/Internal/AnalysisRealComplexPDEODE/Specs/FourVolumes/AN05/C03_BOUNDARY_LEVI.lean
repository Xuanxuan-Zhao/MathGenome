import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BoundarySuffices

namespace FourVolumes.AN05.Specs
open Collar

def boundaryLevi : Prop :=
  ∀ {n : ℕ} (D : Set (Cn n)) (ρ : Cn n → ℝ), IsDomain D →
    Bornology.IsBounded D → RegularDefining D ρ →
    (IsPseudoconvex D ↔
      ∀ p ∈ frontier D, ∀ v, dz ρ p v = 0 → 0 ≤ (leviForm ρ p v).re)

end FourVolumes.AN05.Specs
