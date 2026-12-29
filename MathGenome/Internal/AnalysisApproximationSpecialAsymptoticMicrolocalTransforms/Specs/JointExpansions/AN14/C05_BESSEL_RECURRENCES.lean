import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_SECOND

open Complex
namespace JointExpansions.AN14.Specs

def adjacentOrders (C : ℂ → ℂ → ℂ) (σ τ : ℂ) : Prop :=
  ∀ ν z : ℂ, z ∈ slitPlane →
    HasDerivAt (fun w : ℂ => w ^ (-ν) * C ν w) (σ * z ^ (-ν) * C (ν+1) z) z ∧
    HasDerivAt (fun w : ℂ => w ^ ν * C ν w) (τ * z ^ ν * C (ν-1) z) z ∧
    2 * deriv (C ν) z = σ * C (ν+1) z + τ * C (ν-1) z ∧
    2 * ν * C ν z / z = τ * C (ν-1) z - σ * C (ν+1) z

def bessel_recurrences : Prop :=
  adjacentOrders besselJ (-1) 1 ∧ adjacentOrders besselY (-1) 1 ∧
  adjacentOrders hankelH1 (-1) 1 ∧ adjacentOrders hankelH2 (-1) 1 ∧
  adjacentOrders besselI 1 1 ∧ adjacentOrders besselK (-1) (-1)

end JointExpansions.AN14.Specs
