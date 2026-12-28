import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IntervalAC
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric

open Set MeasureTheory ExpandedFA.Unbounded ExpandedFA.Unbounded.IntervalDerivative
open ExpandedFA.Sobolev.OneDimensional
namespace FourVolumeAnalysis.AN09.MomentumSpec

def properties : Prop :=
  minimal.IsClosed ∧ Dense (minimal.domain : Set L2) ∧
  SymmetricSpec.symmetric minimal ∧ HilbertAdjointSpec.adjointValue minimal = maximal ∧
  minimal.graph = minimalGraph ∧ maximal.graph = maximalGraph

def lines : Prop :=
  ∃ p m : L2,
    (lineFunction p =ᵐ[volume.restrict (Ioo 0 1)] fun t : ℝ => Complex.exp (-(t : ℂ))) ∧
    (lineFunction m =ᵐ[volume.restrict (Ioo 0 1)] fun t : ℝ => Complex.exp (t : ℂ)) ∧
    SymmetricSpec.deficiencyPlus minimal = Submodule.span ℂ {p} ∧
    SymmetricSpec.deficiencyMinus minimal = Submodule.span ℂ {m}

end FourVolumeAnalysis.AN09.MomentumSpec
