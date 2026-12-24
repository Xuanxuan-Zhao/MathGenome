import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Filter Set

namespace Specs.YeChenExp.MNoConstantLimit

/-- The constant-field exclusion for positive real scales in Proposition 14.3. -/
def no_constant_limit_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∀ (s : ℕ → ℝ) (ω : ℂ), (∀ n, 0 < s n) →
      Tendsto s atTop (nhds 0) → ‖ω‖ = 1 →
      ¬ Field.LocallyL1ConvergesOn atTop (fun _ => univ) univ
        (fun n z => μ ((s n : ℂ) * z)) (fun _ => ω)

end Specs.YeChenExp.MNoConstantLimit
