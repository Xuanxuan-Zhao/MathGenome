import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PrimeIdeal

open Filter Topology
namespace FourVolumes.AN05.Expected
open Sheets

/-- Inside an adapted representative, the two conclusions hold on every
sufficiently small product. In particular they persist on adapted shrinks. -/
def specialFibers : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b)
    (c : Fin n → ℂ) {k : ℕ} (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ),
    Ideal.span (Set.range G) = P →
    (∀ l, (G l).val = (g l : Germ (𝓝 (0 : Cn n)) ℂ)) →
    ∀ (r : Trans n d → ℝ) (s : Polyradius d), (∀ i, 0 < r i) → Adapted a c g r s →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r' : Trans n d → ℝ) (s' : Polyradius d),
      (∀ i, 0 < r' i ∧ r' i < ε) → (∀ j, s'.val j < ε) →
      let D := polydisc 0 s'
      let Z := (base b ⁻¹' D ∩ tube b r') ∩ locus g
      Z ⊆ closure {x ∈ Z | rep (projectionDelta a.Q) (base b x) ≠ 0} ∧
      ∀ z ∈ D, (Z ∩ base b ⁻¹' {z}).encard ≤ a.q

end FourVolumes.AN05.Expected
