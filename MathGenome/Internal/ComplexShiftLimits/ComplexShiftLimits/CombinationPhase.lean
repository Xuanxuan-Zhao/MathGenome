import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationPhase

namespace ComplexShiftLimits

/-- The common real phase for the affine and joint Taylor expansions. -/
noncomputable def combinationPhase (K : ℕ) (Λ : Fin (K + 1) → ℝ) (x : ℝ) : ℝ :=
  Specs.combinationPhaseValue K Λ x

/-- The oscillatory integral of the common phase on the unit interval. -/
noncomputable def combinationIntegral (K : ℕ) (Λ : Fin (K + 1) → ℝ) : ℂ :=
  Specs.combinationIntegralValue K Λ

end ComplexShiftLimits
