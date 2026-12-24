import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLastRadius

open scoped ENNReal
open Function

namespace Specs.YeChenExp.MObstruction

/-- At a small-derivative first record, a visit maximizing the weighted margin
has a last inverse disk whose boundary gives a quantitatively comparable visit. -/
def earlier_visit_from_obstruction_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∃ s₀ ε L C C₄ : ℝ, 0 < s₀ ∧ 0 < ε ∧ 0 < L ∧ 0 < C ∧ 0 < C₄ ∧
      ∀ s : ℝ, 0 < s → s < s₀ →
        ∃ p₀ : ℕ, 1 ≤ p₀ ∧ (∀ n < p₀, ENNReal.ofReal s < Exp.b c n) ∧
          let r := (Exp.b c p₀).toReal
          r = ‖Exp.a c p₀‖ ∧ L * s ≤ r ∧ r ≤ s ∧
          (‖Exp.D c p₀‖ < ε →
            ∃ p d : ℕ, 1 ≤ p ∧ p ≤ p₀ ∧ 1 ≤ d ∧ d < p ∧
              let m : ℕ → ℝ := fun j => 2 * r - ‖Exp.a c j‖
              let k := p - d
              let y := Exp.a c (p - 1)
              (∀ j, 1 ≤ j → j ≤ p₀ → m j / ‖Exp.D c j‖ ≤ m p / ‖Exp.D c p‖) ∧
              0 < m p ∧ ‖Exp.D c p‖ ≤ ‖Exp.D c p₀‖ ∧
              r ≤ (Exp.b c p).toReal ∧ (Exp.b c p).toReal ≤ ‖Exp.a c p‖ ∧
              ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ L * ‖Exp.D c p‖ ≤ δ ∧ δ ≤ C * ‖Exp.D c p‖ ∧
                MInverseRadius.inverseRadius c (p - 1) 0 = ENNReal.ofReal δ ∧
                ∃ (g₀ G : ℂ → ℂ) (t : ℝ) (v : ℂ), δ < t ∧
                  MInverseRadius.IsMarkedInverseBranch c (p - 1) 0 δ g₀ ∧
                  MInverseRadius.IsMarkedInverseBranch c (k - 1) (Exp.a c d) t G ∧
                  Set.EqOn G ((Exp.f c)^[d] ∘ g₀) (Base.disk y δ) ∧
                  v ∈ Metric.sphere y δ ∧ G v = 0 ∧ v = Exp.a c (k - 1) ∧
                  ‖Exp.a c k - Exp.a c p‖ ≤ C₄ * r * ‖Exp.D c p‖ ∧
                  1 - C₄ * ‖Exp.D c p₀‖ ≤ ‖Exp.D c k‖ / ‖Exp.D c p‖ ∧
                  1 / 2 ≤ 1 - C₄ * ‖Exp.D c p₀‖ ∧
                  0 < m k ∧ r ≤ (Exp.b c k).toReal ∧
                  (Exp.b c k).toReal ≤ ‖Exp.a c k‖)

end Specs.YeChenExp.MObstruction
