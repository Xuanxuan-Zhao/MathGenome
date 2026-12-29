import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SpecialFibers
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CoverConnected

open Filter Topology
namespace FourVolumes.AN05.Expected
open Sheets

/-- Theorem 7.3. The base and transverse coordinates are those of the given
finite projection. Adapted includes properness, finite fibers and the local
description by disjoint holomorphic graphs indexed by Fin a.q. -/
def finiteLocalParametrization : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (a : ProjectionData b),
    ∃ X : AnalyticSetGerm (0 : Cn n), IsZeroGermOf P X ∧ germVanishingIdeal X = P ∧
    ∃ (c : Fin n → ℂ) (t : Rn n), Ideal.Quotient.mk P t = a.theta ∧
      t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ) ∧
    ∃ (k : ℕ) (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ),
      Ideal.span (Set.range G) = P ∧
      (∀ l, (G l).val = (g l : Germ (𝓝 (0 : Cn n)) ℂ)) ∧
      RepresentsGerm X (locus g) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ r : Trans n d → ℝ, (∀ i, 0 < r i ∧ r i < ε) →
        ∃ η : ℝ, 0 < η ∧ ∀ s : Polyradius d, (∀ j, s.val j < η) →
          let D := polydisc 0 s
          let δ := rep (projectionDelta a.Q)
          let O := {z | z ∈ D ∧ δ z ≠ 0}
          let Z := (base b ⁻¹' D ∩ tube b r) ∩ locus g
          let Y := (base b ⁻¹' O ∩ tube b r) ∩ locus g
          Adapted a c g r s ∧ IsConnected O ∧ IsConnected Y ∧
            Z ⊆ closure Y ∧ ∀ z ∈ D, (Z ∩ base b ⁻¹' {z}).encard ≤ a.q

end FourVolumes.AN05.Expected
