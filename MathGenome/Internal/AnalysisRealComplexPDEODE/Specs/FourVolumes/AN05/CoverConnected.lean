import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.OrdinarySheets

namespace FourVolumes.AN05.Expected
open Sheets

/-- Connectedness holds on every adapted product, including any smaller
product on which the same ordinary sheet description holds. -/
def coverConnected : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    (c : Fin n → ℂ) {k : ℕ} (g : Fin k → Cn n → ℂ)
    (r : Trans n d → ℝ) (s : Polyradius d), Adapted a c g r s →
    let D := polydisc 0 s
    let O := {z | z ∈ D ∧ rep (projectionDelta a.Q) z ≠ 0}
    IsConnected O ∧ IsConnected ((base b ⁻¹' O ∩ tube b r) ∩ locus g)

end FourVolumes.AN05.Expected
