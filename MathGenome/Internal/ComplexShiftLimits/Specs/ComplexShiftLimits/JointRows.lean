import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidualRounding

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.JointRowsSpec

open ShiftLimits.ProcessSpec (iid)

noncomputable section

/-- Every ordinary weak limit of the varying residual vectors is the product
of copies of its joint site-zero marginal. The rows and the growing cutoffs
are indexed by the same arbitrary sequence. -/
def independenceStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ShiftSpec.Positive)
    (r : ℕ → Fin k → ShiftSpec.Positive → ℂ)
    (μ : ShiftSpec.ProcessLaw (Fin k → ℂ)),
    (∀ j i, ShiftSpec.IsCompletelyMultiplicative (r j i)) →
    (∀ j i n, ‖r j i n‖ ≤ 1) →
    (∀ i (p : ShiftSpec.Positive), (p : ℕ).Prime →
      Tendsto (fun j => r j i p) atTop (𝓝 1)) →
    (∀ i, ∃ C : ℝ, ∀ j, ResidualRoundingSpec.distanceToOne (N j : ℕ) (r j i) ≤ C) →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.jointRow (r j)) N μ →
    μ = iid (μ.map (fun x => x (0 : ℤ)))

/-- The phase-valued specialization, with the law on the torus path space. -/
def circleIndependenceStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ShiftSpec.Positive)
    (r : ℕ → Fin k → ShiftSpec.Positive → Circle)
    (μ : ShiftSpec.ProcessLaw (Fin k → Circle)),
    (∀ j i, ShiftSpec.IsCompletelyMultiplicative (r j i)) →
    (∀ i (p : ShiftSpec.Positive), (p : ℕ).Prime →
      Tendsto (fun j => r j i p) atTop (𝓝 1)) →
    (∀ i, ∃ C : ℝ, ∀ j,
      ResidualRoundingSpec.distanceToOne (N j : ℕ) (fun n => (r j i n : ℂ)) ≤ C) →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.jointRow (r j)) N μ →
    μ = iid (μ.map (fun x => x (0 : ℤ)))

end
end ComplexShiftLimits.JointRowsSpec
