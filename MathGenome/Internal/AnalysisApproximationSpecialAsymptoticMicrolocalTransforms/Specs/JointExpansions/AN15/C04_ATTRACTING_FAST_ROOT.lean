import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FastDeviation

namespace JointExpansions.AN15.Fast

open Set
universe u

def attractingExpected : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E × ℝ × ℝ → E) (g : E × ℝ × ℝ → ℝ) (m : E → ℝ) (X : ℝ → E)
    (T ρ R e₀ c C₀ : ℝ), 0 ≤ T → 0 < ρ → 0 < R → 0 < e₀ → 0 < c →
    ODE.C1OnInterval 0 T X (fun t => f (X t, m (X t), 0)) →
    let K := (fun p : ℝ × E => X p.1 + p.2) '' (Icc 0 T ×ˢ Metric.closedBall 0 ρ)
    let D := region K m R e₀
    (∀ x ∈ K, ContDiffAt ℝ 1 m x) →
    (∀ x ∈ K, g (x, m x, 0) = 0) →
    (∀ p ∈ D, ContDiffAt ℝ 1 f p) →
    (∀ p ∈ D, ContDiffAt ℝ 1 g p) →
    (∀ p ∈ D, fderiv ℝ g p (0, 1, 0) ≤ -c) →
    ∃ δ C A H : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ H ∧
      ∀ e : ℝ, 0 < e → e ≤ δ → ∀ x₀ : E, ∀ y₀ : ℝ,
      ‖x₀ - X 0‖ ≤ C₀ * e → |y₀ - m x₀| ≤ R / 2 →
      ∃ (x : ℝ → E) (y : ℝ → ℝ), x 0 = x₀ ∧ y 0 = y₀ ∧
        ODE.C1OnInterval 0 T x (fun t => f (x t, y t, e)) ∧
        ODE.C1OnInterval 0 T y (fun t => g (x t, y t, e) / e) ∧
        ODE.uniformErrorLE 0 T x X (A * e) ∧
        ∀ t ∈ Icc 0 T,
          |y t - m (x t)| ≤ |y 0 - m (x 0)| * Real.exp (-c * t / e) + C * e ∧
          (e / c * Real.log (1 / e) ≤ t → |y t - m (X t)| ≤ H * e)

end JointExpansions.AN15.Fast
