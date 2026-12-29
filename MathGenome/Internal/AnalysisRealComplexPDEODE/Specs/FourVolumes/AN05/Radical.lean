import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.OrdinarySheets
import Mathlib.RingTheory.Ideal.Operations

open Filter Topology
namespace FourVolumes.AN05.Expected

/-- The shared relation IsZeroGermOf defines V(J) uniquely. Every finite
generating family with any representatives gives that same germ. -/
def finiteZeroGerm : Prop :=
  ∀ {n : ℕ} (J : Ideal (Rn n)),
    (∃! S : AnalyticSetGerm (0 : Cn n), IsZeroGermOf J S) ∧
    ∀ S : AnalyticSetGerm (0 : Cn n), IsZeroGermOf J S →
      (∀ {k : ℕ} (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ),
        Ideal.span (Set.range G) = J →
        (∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ)) →
        RepresentsGerm S (Sheets.locus g)) ∧
      (J = ⊤ → RepresentsGerm S ∅)

/-- Local analytic Nullstellensatz, including the unit ideal. -/
def analyticRadical : Prop :=
  ∀ {n : ℕ} (J : Ideal (Rn n)) (S : AnalyticSetGerm (0 : Cn n)),
    IsZeroGermOf J S → germVanishingIdeal S = J.radical

end FourVolumes.AN05.Expected
