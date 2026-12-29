import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_DENSITY

namespace FourVolumes.AN05
open PolyhedronLift SectionTopology

/-- Cartan B in all positive degrees. -/
def Expected.cartanB : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ F : Modules A.ring, coherent F → Godement.Acyclic (underlying F)

/-- Global approximation for every stage of any coordinate-retaining exhaustion. -/
def Expected.globalDensity : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ s : ℕ → PolyhedralStage A, (⋃ j, (s j).W) = Set.univ →
    (∀ j, (s j).Extends (s (j+1))) →
    ∀ F : Modules A.ring, coherent F → ∀ j : ℕ,
      letI := canonical A F (stageOpen (s j))
      DenseRange (restrict F (le_top : stageOpen (s j) ≤ ⊤))

end FourVolumes.AN05
