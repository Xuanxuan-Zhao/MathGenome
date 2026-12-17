import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.LiminfLimsup

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.TailCriteriaSpec

noncomputable section

/-- Dirichlet convolution with the divisor variable restricted to `d ≤ D`. -/
def truncatedConvolution (J f : ℕ → ℂ) (D n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (· ≤ D), J d * f (n / d)

/-- The full convolution minus the truncated convolution. -/
def truncationError (J f : ℕ → ℂ) (D n : ℕ) : ℂ :=
  CoreSpec.dirichletConvolution J f n - truncatedConvolution J f D n

/-- The absolute kernel mass in the divisor tail at a positive argument. -/
def absoluteDivisorTail (J : ℕ → ℂ) (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (D < ·), ‖J d‖

/-- Probability of an event for the common uniform sample on `[1,N]`.
The value at cutoff zero is a default outside the positive-cutoff domain. -/
def prefixEventProbability (N : ℕ) (E : Set ℕ) : ℝ :=
  if hN : 0 < N then (CoreSpec.uniformPrefix N hN : Measure ℕ).real E else 0

/-- Tail events vanish in the successive limits, first in the row index and
then in the divisor cutoff. The event arguments are the row and divisor cutoff. -/
def TailEventsNegligible (N : ℕ → ℕ) (E : ℕ → ℕ → Set ℕ) : Prop :=
  Tendsto (fun D : ℕ => limsup (fun j : ℕ => prefixEventProbability (N j) (E j D))
    atTop) atTop (𝓝 0)

/-- Signed tail negligibility for rows indexed by `j` at the cutoffs `N j`. -/
def TailNegligible (N : ℕ → ℕ) (J : ℕ → ℂ) (f : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    TailEventsNegligible N (fun j D => {n | ε < ‖truncationError J (f j) D n‖})

/-- Absolute tail negligibility (condition (ii) uses `N := id`). -/
def AbsoluteTailNegligible (N : ℕ → ℕ) (J : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    TailEventsNegligible N (fun _ D => {n | ε < absoluteDivisorTail J D n})

/-- The rare-divisor upper probability, using all positive integral cutoffs. -/
def rareDivisorDelta (𝒟 : Set ℕ) (D : ℕ) : ℝ :=
  limsup (fun N : ℕ => prefixEventProbability N {n | ∃ d ∈ 𝒟, D < d ∧ d ∣ n}) atTop

/-- Summability of the clipped prime weights (condition (i)). -/
def PrimeTailCriterion (J : ℕ → ℂ) : Prop :=
  Summable (fun p : Nat.Primes => min (1 : ℝ) ‖J (p : ℕ)‖ / (p : ℝ))

abbrev truncatedConvolutionType := type_of% @truncatedConvolution
abbrev truncationErrorType := type_of% @truncationError
abbrev absoluteDivisorTailType := type_of% @absoluteDivisorTail
abbrev prefixEventProbabilityType := type_of% @prefixEventProbability
abbrev TailEventsNegligibleType := type_of% @TailEventsNegligible
abbrev TailNegligibleType := type_of% @TailNegligible
abbrev AbsoluteTailNegligibleType := type_of% @AbsoluteTailNegligible
abbrev rareDivisorDeltaType := type_of% @rareDivisorDelta
abbrev PrimeTailCriterionType := type_of% @PrimeTailCriterion

end
end ArithmeticShiftLaws.TailCriteriaSpec
