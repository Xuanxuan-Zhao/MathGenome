import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Blocks
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ManifoldForms
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Resolution

open CategoryTheory
namespace FourVolumes.AN05.BlockHolomorphic
open Godement ManifoldForms
noncomputable abbrev ambient (n : ℕ) := TopCat.of (Cn n)
noncomputable abbrev coord (n : ℕ) : OpenPartialHomeomorph (ambient n) (Cn n) :=
  OpenPartialHomeomorph.refl (Cn n)

/-- Holomorphic zero-forms on standard complex affine space. -/
def Expected : Prop :=
  ∀ n : ℕ, (∃ A : ComplexAtlas (ambient n), coord n ∈ A.charts n) ∧
    ∀ A : ComplexAtlas (ambient n), coord n ∈ A.charts n →
      ∀ C : Dolbeault A 0,
        (∀ Q : Block n, Acyclic (inverseImage (X := ambient n) (blockSet Q) C.omega.sheaf)) ∧
        (∀ Q : PlanarBlock n, Acyclic (inverseImage (X := ambient n) (planarBlockSet Q) C.omega.sheaf))
end FourVolumes.AN05.BlockHolomorphic
