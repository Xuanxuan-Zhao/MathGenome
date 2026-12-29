import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_FIRST

open Complex Filter
open scoped Topology Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN14

def orderSin (ν : ℂ) := sin (π * ν)
def yNum (ν z : ℂ) := cos (π * ν) * besselJ ν z - besselJ (-ν) z
def kNum (ν z : ℂ) := (π / 2 : ℂ) * (besselI (-ν) z - besselI ν z)

def orderQuot (N : ℂ → ℂ → ℂ) (ν z : ℂ) :=
  if orderSin ν = 0 then deriv (fun w => N w z) ν / deriv orderSin ν
  else N ν z / orderSin ν

def besselY := orderQuot yNum
def besselK := orderQuot kNum

namespace Specs

def second_formula : Prop :=
  ∀ ν z : ℂ, z ∈ slitPlane → (∀ n : ℤ, ν ≠ n) →
    besselY ν z = yNum ν z / orderSin ν ∧ besselK ν z = kNum ν z / orderSin ν

def second_limits : Prop :=
  ∀ (n : ℤ) (z : ℂ), z ∈ slitPlane →
    Tendsto (fun ν => yNum ν z / orderSin ν) (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z)) ∧
    Tendsto (fun ν => kNum ν z / orderSin ν) (𝓝[≠] (n : ℂ)) (𝓝 (besselK n z))

def second_joint : Prop :=
  ∀ p : ℂ × ℂ, p.2 ∈ slitPlane →
    DifferentiableAt ℂ (fun q : ℂ × ℂ => besselY q.1 q.2) p ∧
    DifferentiableAt ℂ (fun q : ℂ × ℂ => besselK q.1 q.2) p

def second_ode : Prop :=
  ∀ ν z : ℂ, z ∈ slitPlane →
    z^2 * deriv (deriv (besselY ν)) z + z * deriv (besselY ν) z +
      (z^2 - ν^2) * besselY ν z = 0 ∧
    z^2 * deriv (deriv (besselK ν)) z + z * deriv (besselK ν) z -
      (z^2 + ν^2) * besselK ν z = 0

def second_even : Prop := ∀ ν z : ℂ, z ∈ slitPlane → besselK (-ν) z = besselK ν z

def second_real : Prop :=
  ∀ ν x : ℝ, 0 < x → conj (besselY ν x) = besselY ν x ∧ conj (besselK ν x) = besselK ν x

end Specs
end JointExpansions.AN14
