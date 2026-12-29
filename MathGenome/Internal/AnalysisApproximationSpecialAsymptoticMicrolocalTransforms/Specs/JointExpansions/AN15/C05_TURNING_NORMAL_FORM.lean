import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.TurningChart

open Set Filter Topology
namespace JointExpansions.AN15

def TurningNormalFormStatement : Prop :=
  ∀ (q : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ 5 q a → q a = 0 → 0 < deriv q a →
    let z := turningCoordinate q a
    let m := fun x => deriv z x ^ (-(1/2 : ℝ))
    ∃ (l r : ℝ) (R : ℝ → ℝ), l < a ∧ a < r ∧ z a = 0 ∧
      StrictMonoOn z (Icc l r) ∧
      ContinuousOn R (z '' Icc l r) ∧
      (∃ B : ℝ, ∀ t ∈ z '' Icc l r, |R t| ≤ B) ∧
      ∀ x ∈ Icc l r, ContDiffAt ℝ 4 z x ∧ 0 < deriv z x ∧
        z x * deriv z x ^ 2 = q x ∧
        R (z x) = -deriv (deriv m) x / (m x * deriv z x ^ 2) ∧
        2 * deriv m x * deriv z x + m x * deriv (deriv z) x = 0 ∧
        ∀ (h : ℝ), 0 < h →
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (W : ℝ → E),
          (∀ᶠ t in 𝓝 (z x), DifferentiableAt ℝ W t) →
          DifferentiableAt ℝ (deriv W) (z x) →
          let u := fun y => m y • W (z y)
          let k := h ^ (2/3 : ℝ)
          let w := fun s => W (k * s)
          let s := z x / k
          (h^2 • deriv (deriv u) x = q x • u x ↔
            h^2 • deriv (deriv W) (z x) = (z x + h^2 * R (z x)) • W (z x)) ∧
          (h^2 • deriv (deriv W) (z x) = (z x + h^2 * R (z x)) • W (z x) ↔
            deriv (deriv w) s = (s + h ^ (4/3 : ℝ) * R (k*s)) • w s)

end JointExpansions.AN15
