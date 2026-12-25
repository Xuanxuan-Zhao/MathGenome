import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs

universe u

namespace JointGeometry.StableHurewicz.CWComparison.Specs.Expected

/-- A sequential CW spectrum admits a strict span of stable equivalences
to a CW spectrum whose adjoint structure maps are weak equivalences. -/
def cwOmegaComparison : Prop :=
  ∀ E : Spectrum.{u}, HasCWStructure E →
    ∃ D C : Spectrum.{u}, ∃ p : D ⟶ E, ∃ q : D ⟶ C,
      HasCWStructure D ∧ HasCWStructure C ∧ IsOmegaSpectrum C ∧
        stableEquivalence p ∧ stableEquivalence q

end JointGeometry.StableHurewicz.CWComparison.Specs.Expected
