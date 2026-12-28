import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Momentum
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.IntervalDerivativeExtensions

open Set MeasureTheory ExpandedFA.Unbounded ExpandedFA.Unbounded.IntervalDerivative
open ExpandedFA.Sobolev.OneDimensional
namespace FourVolumeAnalysis.AN09.BoundarySpec

def admissible (v : L2) (f : ℝ → ℂ) : Prop :=
  lineFunction v =ᵐ[volume.restrict (Ioo 0 1)] f ∧
  AbsolutelyContinuousOnInterval f 0 1 ∧
  MemLp (deriv f) 2 (volume.restrict (Ioo 0 1))

def firstDerivative : Prop :=
  IntervalACSpec.unique ∧ MomentumSpec.properties ∧ MomentumSpec.lines ∧
  (∀ v : L2, v ∈ minimal.domain ↔
    ∃ f, admissible v f ∧ f 0 = 0 ∧ f 1 = 0) ∧
  (∀ v : L2, v ∈ maximal.domain ↔ ∃ f, admissible v f) ∧
  (∀ (v w : L2) (f : ℝ → ℂ), admissible v f → (v,w) ∈ maximal.graph →
    lineFunction w =ᵐ[volume.restrict (Ioo 0 1)] fun t => -Complex.I * deriv f t) ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    minimal ≤ phaseOperator z ∧ phaseOperator z ≤ maximal ∧
    SymmetricSpec.selfAdjoint (phaseOperator z) ∧
    ∀ v : L2, v ∈ (phaseOperator z).domain ↔
      ∃ f, admissible v f ∧ f 1 = z * f 0) ∧
  (∀ T : Operator ℂ L2 L2, (minimal ≤ T ∧ SymmetricSpec.selfAdjoint T) ↔
    ∃ z : ℂ, ‖z‖ = 1 ∧ T = phaseOperator z)

end FourVolumeAnalysis.AN09.BoundarySpec
