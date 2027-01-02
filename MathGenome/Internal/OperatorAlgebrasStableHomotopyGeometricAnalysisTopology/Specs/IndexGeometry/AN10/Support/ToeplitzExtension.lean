import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Compacts
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Shift
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace IndexGeometry.AN10.ToeplitzExtension.Spec
open Compacts.Spec
abbrev Op := SequenceSpace →L[ℂ] SequenceSpace
abbrev S : Op := FourVolumeAnalysis.AN09.forwardShift
abbrev T := StarAlgebra.elemental ℂ S
def generator : T := ⟨S, StarAlgebra.elemental.self_mem ℂ S⟩
def z : C(Circle, ℂ) := ⟨fun w => w.val, continuous_subtype_val⟩

def extension : Prop :=
  star S * S = 1 ∧ 1 - S * star S = e11 ∧
  (∀ i j : ℕ, ∀ x : SequenceSpace,
    (S ^ i * (show Op from e11) * star S ^ j) x = (lp.single 2 i (x j) : SequenceSpace)) ∧
  (∀ k : Op, IsCompactOperator k → k ∈ T) ∧
  ∃ π : T →⋆ₐ[ℂ] C(Circle, ℂ), Function.Surjective π ∧
    (∀ a : T, π a = 0 ↔ IsCompactOperator a.val) ∧
    π generator = z ∧ spectrum ℂ (π generator) = Metric.sphere (0 : ℂ) 1

end IndexGeometry.AN10.ToeplitzExtension.Spec
