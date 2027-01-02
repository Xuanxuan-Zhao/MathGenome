import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TreeBound

noncomputable section
namespace IndexGeometry.AN10.C04.FreeGroupExample
open MeasureTheory TreeBound.Spec Haar.Spec GroupCstar

variable [TopologicalSpace G] [DiscreteTopology G]
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

/-- The four one-letter words are the generators and their inverses. -/
def steps : Finset G := Finset.univ.image (fun a : Letter => FreeGroup.mk [a])

def kernel (g : G) : ℂ := if g ∈ steps then 1 / 4 else 0

def Spec.norms : Prop :=
  ∀ [t : TopologicalSpace G] [d : DiscreteTopology G],
  ∃ k : ScalarLp (Measure.count : Measure G) 1,
    (⇑k =ᵐ[Measure.count] kernel) ∧ full Measure.count k = 1 ∧
    ∃ T : H →L[ℂ] H, Evaluates Measure.count (leftRegular Measure.count
      (D11.Ch21.EuclideanDiscreteHaarExamples.count_twoSidedHaar (G := G)).1) k T ∧
      ‖T‖ ≤ Real.sqrt 3 / 2

end IndexGeometry.AN10.C04.FreeGroupExample
