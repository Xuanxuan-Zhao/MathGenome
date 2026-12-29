import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselReality
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ZeroIndex

open Complex Set
namespace JointExpansions.AN14.Specs

def jZero_interlace : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ k : ℕ, 1 ≤ k →
    jZero ν k < jZero (ν + 1) k ∧ jZero (ν + 1) k < jZero ν (k + 1)

def cylinder_zeros : Prop :=
  (∀ ν : ℝ, -1 < ν →
    AnalyticOnNhd ℂ (cylinderCore (-1) ν) univ ∧
    Function.Even (cylinderCore (-1) ν) ∧
    ∀ z ∈ slitPlane, besselJ ν z = (z / 2) ^ (ν : ℂ) * cylinderCore (-1) ν z) ∧
  besselReality ∧ jZero_enum ∧ jZero_interlace ∧ zeroIndex ∧
  cylinder_simple ∧ cylinder_gap

end JointExpansions.AN14.Specs
