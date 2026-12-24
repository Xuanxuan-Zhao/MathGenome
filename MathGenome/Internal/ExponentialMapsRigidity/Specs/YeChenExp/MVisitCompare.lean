import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MObstruction
import Mathlib.Analysis.Convex.Segment

open Function Set
open scoped ENNReal

namespace Specs.YeChenExp.MVisitCompare

/-- Uniform distortion from the center of the last inverse disk to its
obstruction point, and a point giving the half-plane lift at a small record. -/
def compare_obstructed_visits_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∃ s₀ ε L C : ℝ, 0 < s₀ ∧ 0 < ε ∧ 0 < L ∧ 0 < C ∧
      ∀ s : ℝ, 0 < s → s < s₀ →
        ∃ p₀ : ℕ, 1 ≤ p₀ ∧ (∀ n < p₀, ENNReal.ofReal s < Exp.b c n) ∧
          let r := (Exp.b c p₀).toReal
          r = ‖Exp.a c p₀‖ ∧ L * s ≤ r ∧ r ≤ s ∧
          (‖Exp.D c p₀‖ < ε →
            ∃ p d : ℕ, 1 ≤ d ∧ d < p ∧ p ≤ p₀ ∧
              let k := p - d
              let y := Exp.a c (p - 1)
              let v := Exp.a c (k - 1)
              ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ L * ‖Exp.D c p‖ ≤ δ ∧
                δ ≤ C * ‖Exp.D c p‖ ∧
                MInverseRadius.inverseRadius c (p - 1) 0 = ENNReal.ofReal δ ∧
                ∃ g₀ g : ℂ → ℂ,
                  MInverseRadius.IsMarkedInverseBranch c (p - 1) 0 δ g₀ ∧
                  let U := Base.disk y δ ∪ Base.disk v (L * ‖Exp.D c k‖)
                  Base.UnivalentOn U g ∧ RightInvOn g ((Exp.f c)^[k - 1]) U ∧
                  EqOn g ((Exp.f c)^[d] ∘ g₀) (Base.disk y δ) ∧
                  g v = 0 ∧ v ∈ Metric.sphere y δ ∧
                  (∀ w ∈ segment ℝ v y,
                    L * ‖deriv g y‖ ≤ ‖deriv g w‖ ∧ ‖deriv g w‖ ≤ C * ‖deriv g y‖) ∧
                  r ≤ (Exp.b c d).toReal ∧ (Exp.b c d).toReal ≤ ‖Exp.a c d‖ ∧
                  ‖Exp.a c d‖ = ‖g y - g v‖ ∧
                  ‖Exp.a c d‖ ≤ C * (δ * ‖deriv g y‖) ∧
                  L * (δ * ‖deriv g y‖) ≤ δ * ‖deriv g v‖ ∧
                  δ * ‖deriv g v‖ ≤ C * (δ * ‖deriv g y‖) ∧
                  δ * ‖deriv g v‖ = δ * ‖Exp.a c k‖ / ‖Exp.D c k‖ ∧
                  δ * ‖deriv g v‖ ≤ C * r ∧
                  ‖Exp.a c d‖ ≤ C * r ∧
                  L ≤ ‖Exp.D c d‖ ∧ ‖Exp.D c d‖ ≤ C ∧
                  Base.UnivalentOn (Base.disk 0 (L * r)) ((Exp.f c)^[d]) ∧
                  ∃ z ∈ segment ℝ v y, z ∈ Base.disk y δ ∧
                    ‖g z‖ = r / 2 ∧ L * δ ≤ ‖z - v‖ ∧
                    let ξ := g₀ z
                    ‖ξ‖ ≤ C * r ∧ ‖(Exp.f c)^[d] ξ‖ = r / 2 ∧
                    L * r ≤ ‖deriv ((Exp.f c)^[d - 1]) ξ‖⁻¹ ∧
                    ‖deriv ((Exp.f c)^[d - 1]) ξ‖⁻¹ ≤ C * r)

end Specs.YeChenExp.MVisitCompare
