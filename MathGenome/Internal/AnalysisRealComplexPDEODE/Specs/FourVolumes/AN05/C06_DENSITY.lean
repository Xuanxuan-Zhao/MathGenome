import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PolyhedronLift

noncomputable section
namespace FourVolumes.AN05
open PolyhedronLift SectionTopology

/-- Density for each consecutive pair of the coordinate-retaining exhaustion. -/
def Expected.density : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ s : ℕ → PolyhedralStage A, (⋃ j, (s j).W) = Set.univ →
    ∀ h : ∀ j, (s j).Extends (s (j+1)),
    ∀ F : Modules A.ring, coherent F → ∀ j : ℕ,
      let i : stageOpen (s j) ≤ stageOpen (s (j+1)) :=
        fun _ hx => (h j).1 (subset_closure hx)
      letI := canonical A F (stageOpen (s j))
      DenseRange (restrict F i)

end FourVolumes.AN05
