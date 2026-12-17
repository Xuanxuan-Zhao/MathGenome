import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CollapseTransform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.SmoothNumbers

open scoped BigOperators

namespace ComplexShiftLimits.CollapseExpansionSpec

open ShiftSpec CollapseTransformSpec

noncomputable section

/-- The log-radius phase, with zero coefficient at missing observations. -/
def livePhase (s : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp ((s : ℂ) * (Real.log ‖z‖ : ℂ) * Complex.I)

/-- A Dirichlet coefficient with the zero natural excluded. -/
def coefficient (f : Positive → ℂ) (s v : ℝ) (n : ℕ) : ℂ :=
  if hn : 0 < n then
    livePhase s (f ⟨n, hn⟩) * (n : ℂ) ^ (-(1 + (v : ℂ) * Complex.I))
  else 0

def absoluteEulerExpansion : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → IsMultiplicative f →
    ∀ (N : Positive) (s v : ℝ),
      Summable (fun n : ((N : ℕ) + 1).smoothNumbers => ‖coefficient f s v n‖) ∧
      HasSum (fun n : ((N : ℕ) + 1).smoothNumbers => coefficient f s v n)
        (collapseEulerProduct f N s v)

def weightedSumIdentity : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → IsMultiplicative f →
    ∀ (W : ℝ → ℝ), IsCollapseWeight W →
      ∀ (N : Positive) (s : ℝ),
        collapseTransform f W N s =
          (((N : ℕ) : ℂ)⁻¹) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => f n ≠ 0),
              (W ((n : ℕ) / ((N : ℕ) : ℝ)) : ℂ) * livePhase s (f n)

def geometricEulerProduct : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → IsCompletelyMultiplicative f →
    ∀ (N : Positive) (s v : ℝ),
      collapseEulerProduct f N s v =
        ∏ p ∈ (Finset.Icc 1 N).filter
            (fun (p : Positive) => Nat.Prime (p : ℕ) ∧ f p ≠ 0),
          (1 - livePhase s (f p) *
            ((p : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)))⁻¹

/-- The example weight in the paper, extended by zero off the open interval. -/
def admissibleWeight : Prop :=
  IsCollapseWeight (fun x => expNegInvGlue (x * (1 - x)))

end
end ComplexShiftLimits.CollapseExpansionSpec
