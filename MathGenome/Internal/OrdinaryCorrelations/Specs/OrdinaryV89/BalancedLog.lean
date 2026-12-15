import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter

namespace OrdinaryV89

/-- Cancellation in all moving logarithmic windows for the distinct-vertex cube products. -/
def BalancedLogCancellation (b : ArithmeticSequence) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ h : Fin s → ℤ, DistinctCubeShifts h →
    UniformLogConvergence (cubeCorrelation b h) 0

namespace BalancedLogSpec

def balancedLogCancellationType := ArithmeticSequence → Prop

/-- The upper limit in the scale is taken after the upper limit at fixed scale. -/
def limsupBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ K : ℝ, 0 < K ∧ ∀ (b : ArithmeticSequence),
    OneBounded b → BalancedLogCancellation b → ∀ m : ℕ, 0 < m →
      limsup (Q s m b) atTop ≤ K * (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)

def logTestStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → BalancedLogCancellation b → C b

end BalancedLogSpec
end OrdinaryV89
