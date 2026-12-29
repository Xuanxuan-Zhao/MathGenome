import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Complex Set
noncomputable section
namespace JointExpansions.AN14

def cylinderCore (s ν z : ℂ) :=
  regularizedHGFun 0 {ν + 1} (s * (z / 2)^2)

def besselI (ν z : ℂ) := (z / 2)^ν * cylinderCore 1 ν z

def cylinderTerm (s ν : ℂ) (k : ℕ) (z : ℂ) :=
  s^k * (z / 2)^((↑(2*k) : ℂ) + ν) / (k.factorial * Gamma (k + ν + 1))

def coreTerm (s ν : ℂ) (k : ℕ) (z : ℂ) :=
  s^k * (z / 2)^(2*k) / (k.factorial * Gamma (k + ν + 1))

namespace Specs

def cylinder_expansion : Prop :=
  ∀ ν z : ℂ, z ∈ slitPlane →
    (besselJ ν z = (z / 2)^ν * cylinderCore (-1) ν z) ∧
    (HasSum (fun k => cylinderTerm (-1) ν k z) (besselJ ν z)) ∧
    HasSum (fun k => cylinderTerm 1 ν k z) (besselI ν z)

def cylinder_normal : Prop :=
  ∀ (s : ℂ) (d : ℕ) (K : Set (ℂ × ℂ)), IsCompact K → (∀ p ∈ K, p.2 ∈ slitPlane) →
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ k, ∀ p ∈ K,
      ‖iteratedDeriv d (cylinderTerm s p.1 k) p.2‖ ≤ M k

def cylinder_core : Prop :=
  ∀ s ν : ℂ, AnalyticOnNhd ℂ (cylinderCore s ν) univ ∧
    cylinderCore s ν 0 = 1 / Gamma (1 + ν) ∧
    ∀ z, HasSum (fun k => coreTerm s ν k z) (cylinderCore s ν z)

def cylinder_remainder : Prop :=
  ∀ (s : ℂ) (K : Set ℂ), IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ν ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖cylinderCore s ν z - 1 / Gamma (1 + ν)‖ ≤ C * ‖z‖^2

end Specs
end JointExpansions.AN14
