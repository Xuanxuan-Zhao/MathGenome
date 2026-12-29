import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderSeries

open Complex Filter Asymptotics
open scoped Topology
namespace JointExpansions.AN14.Specs

def first_series : Prop :=
  ∀ ν z : ℂ, z ∈ slitPlane →
    HasSum (fun k => cylinderTerm (-1) ν k z) (besselJ ν z) ∧
    HasSum (fun k => cylinderTerm 1 ν k z) (besselI ν z)

def first_joint : Prop :=
  ∀ p : ℂ × ℂ, p.2 ∈ slitPlane →
    DifferentiableAt ℂ (fun q : ℂ × ℂ => besselJ q.1 q.2) p ∧
    DifferentiableAt ℂ (fun q : ℂ × ℂ => besselI q.1 q.2) p

def first_ode : Prop :=
  ∀ ν z : ℂ, z ∈ slitPlane →
    z^2 * deriv (deriv (besselJ ν)) z + z * deriv (besselJ ν) z +
      (z^2 - ν^2) * besselJ ν z = 0 ∧
    z^2 * deriv (deriv (besselI ν)) z + z * deriv (besselI ν) z -
      (z^2 + ν^2) * besselI ν z = 0

def first_relative : Prop :=
  ∀ ν : ℂ, (∀ n : ℕ, ν ≠ -((n : ℂ) + 1)) →
    (fun z : ℂ => besselJ ν z / ((z/2)^ν / Gamma (1+ν)) - 1)
      =O[𝓝[slitPlane] 0] (fun z => z^2) ∧
    (fun z : ℂ => besselI ν z / ((z/2)^ν / Gamma (1+ν)) - 1)
      =O[𝓝[slitPlane] 0] (fun z => z^2)

def first_negative : Prop :=
  ∀ (n : ℕ) (z : ℂ), z ∈ slitPlane →
    besselJ (-↑n) z = (-1)^n * besselJ n z ∧ besselI (-↑n) z = besselI n z

end JointExpansions.AN14.Specs
