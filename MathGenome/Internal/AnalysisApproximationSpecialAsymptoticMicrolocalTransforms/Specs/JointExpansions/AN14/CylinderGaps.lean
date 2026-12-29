import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_SECOND

open Complex Set
noncomputable section
namespace JointExpansions.AN14

def EnumeratesJ (ν : ℝ) (j : ℕ → ℝ) : Prop :=
  StrictMonoOn j (Ici 1) ∧ ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ k ≥ 1, j k = x

/-- One-based numbering, specified for ν > -1 and k ≥ 1. -/
def jZero (ν : ℝ) : ℕ → ℝ := Classical.epsilon (EnumeratesJ ν)

namespace Specs

def cylinder_simple : Prop :=
  ∀ ν x : ℝ, 0 < x →
    (besselJ ν x = 0 → deriv (besselJ ν) x ≠ 0) ∧
    (besselY ν x = 0 → deriv (besselY ν) x ≠ 0)

def cylinder_unbounded : Prop :=
  ∀ ν R : ℝ, (∃ x : ℝ, R < x ∧ 0 < x ∧ besselJ ν x = 0) ∧
    (∃ x : ℝ, R < x ∧ 0 < x ∧ besselY ν x = 0)

def cylinder_gap : Prop :=
  ∀ ν a b : ℝ, 0 < a → a < b → besselJ ν a = 0 → besselJ ν b = 0 →
    (∀ x ∈ Ioo a b, besselJ ν x ≠ 0) →
    ∃! x : ℝ, x ∈ Ioo a b ∧ besselY ν x = 0

def jZero_enum : Prop := ∀ ν : ℝ, -1 < ν → EnumeratesJ ν (jZero ν)

end Specs
end JointExpansions.AN14
