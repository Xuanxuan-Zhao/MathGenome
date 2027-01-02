import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar
import MathGenome.Internal.RealAnalysis.D11.Ch21.EuclideanDiscreteHaarExamples
import Mathlib.GroupTheory.FreeGroup.Reduce

noncomputable section
namespace IndexGeometry.AN10.TreeBound.Spec
open MeasureTheory
abbrev G := FreeGroup (Fin 2)
abbrev Letter := Fin 2 × Bool

variable [TopologicalSpace G] [DiscreteTopology G]
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

abbrev H := Lp ℂ 2 (Measure.count : Measure G)
def shift (a : Letter) : H ≃ₗᵢ[ℂ] H :=
  Haar.Spec.leftRegular Measure.count
    (D11.Ch21.EuclideanDiscreteHaarExamples.count_twoSidedHaar (G := G)).1
    (FreeGroup.mk [a])

def adjacency : H →L[ℂ] H := ∑ a : Letter, (shift a).toContinuousLinearEquiv.toContinuousLinearMap

def normBound : Prop := ∀ [t : TopologicalSpace G] [d : DiscreteTopology G],
  ‖@adjacency t d‖ ≤ 2 * Real.sqrt 3

end IndexGeometry.AN10.TreeBound.Spec
