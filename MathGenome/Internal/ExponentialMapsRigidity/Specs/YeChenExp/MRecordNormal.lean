import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Function Metric

namespace Specs.YeChenExp.MRecordNormal

/-- The normalized positive iterates at strict record scales are uniformly
within one half of their common value at zero on a disk of fixed radius. -/
def record_normal_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ (p : ℕ), MRegime.StrictRecord c p →
        ∀ (j : ℕ), 1 ≤ j → j ≤ p →
          ∀ z ∈ ball (0 : ℂ) η,
            ‖(Exp.f c)^[j] ((↑(δ * (Exp.b c p).toReal) : ℂ) * z) / Exp.a c j - 1‖ <
              1 / 2

end Specs.YeChenExp.MRecordNormal
