import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComplexBranches
import Mathlib.Analysis.Analytic.Basic

namespace JointGeometry.Specs

open Set JointGeometry.ComplexBranches

/-- A continuous real branch of a polynomial equation on a positive radius
becomes real analytic through the center after a positive integral power
substitution. The original equation holds on both sides of the center. -/
def arcExtension : Prop :=
  ∀ (ε : ℝ) (f : ℝ → ℝ) (P : Equation),
    0 < ε → ContinuousOn f (Ico 0 ε) → P ≠ 0 →
    (∀ t ∈ Ioo 0 ε, (specialize (RingHom.id ℝ) t P).eval (f t) = 0) →
    ∃ (m : ℕ) (δ : ℝ) (g : ℝ → ℝ),
      0 < m ∧ 0 < δ ∧ δ ^ m ≤ ε ∧
      AnalyticOnNhd ℝ g (Ioo (-δ) δ) ∧ g 0 = f 0 ∧
      (∀ s ∈ Ioo 0 δ, g s = f (s ^ m)) ∧
      ∀ s ∈ Ioo (-δ) δ, (specialize (RingHom.id ℝ) (s ^ m) P).eval (g s) = 0

end JointGeometry.Specs
