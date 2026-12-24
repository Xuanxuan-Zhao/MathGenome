import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Function Set

namespace Specs.YeChenExp.M142

/-- Proposition 14.2. The same constants and compact set work for all small scales. -/
def return_with_halfPlaneLift_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∃ s₀ L C : ℝ, 0 < s₀ ∧ 0 < L ∧ 0 < C ∧
      ∃ K : Set ℂ, IsCompact K ∧ K ⊆ {w : ℂ | w.re < 0} ∧
        ∀ s : ℝ, 0 < s → s < s₀ →
          ∃ p₀ d : ℕ, MRegime.StrictRecord c p₀ ∧ 1 ≤ d ∧ d ≤ p₀ ∧
            let r := ‖Exp.a c p₀‖
            L * s ≤ r ∧ r ≤ C * s ∧
            r ≤ (Exp.b c d).toReal ∧ (Exp.b c d).toReal ≤ ‖Exp.a c d‖ ∧
            ‖Exp.a c d‖ ≤ C * r ∧ L ≤ ‖Exp.D c d‖ ∧ ‖Exp.D c d‖ ≤ C ∧
            Base.UnivalentOn (Base.disk 0 (L * r)) ((Exp.f c)^[d]) ∧
            ∃ (Ψ : ℂ → ℂ) (w₀ : ℂ),
              Base.UnivalentOn {w : ℂ | w.re < 0} Ψ ∧
              (∀ w : ℂ, w.re < 0 → Ψ w ≠ 0) ∧
              (∀ w : ℂ, w.re < 0 →
                (Exp.f c)^[d] ((r : ℂ) * Ψ w) = (r : ℂ) * Complex.exp w) ∧
              w₀ ∈ K ∧ ‖Ψ w₀‖ ≤ C ∧ L ≤ ‖deriv Ψ w₀‖ ∧ ‖deriv Ψ w₀‖ ≤ C

end Specs.YeChenExp.M142
