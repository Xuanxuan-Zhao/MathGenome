import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WindowConvergence

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.ShiftLawsSpec

open ShiftSpec
open ShiftLimits.ProcessSpec (finiteMarginal Stationary)

def finiteWindowTests : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (rows : ℕ → Path E) (N : ℕ → Positive) (μ : ProcessLaw E),
    IsShiftLimitAlong rows N μ ↔
      Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
      ∀ (H : Finset ℤ) (g : BoundedContinuousFunction (H → E) ℝ),
        Tendsto (fun j => ∫ x, g x ∂(finiteMarginal H (empiricalLaw (rows j) (N j)) : Measure (H → E)))
          atTop (𝓝 (∫ x, g x ∂(finiteMarginal H μ : Measure (H → E))))

def stationary : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (rows : ℕ → Path E) (N : ℕ → Positive) (μ : ProcessLaw E),
    IsShiftLimitAlong rows N μ → Stationary μ

def shiftTestBound : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (a : Path E) (N : Positive) (g : BoundedContinuousFunction (Path E) ℝ),
    ‖(∫ x, g (shift x) ∂(empiricalLaw a N : Measure (Path E))) -
      (∫ x, g x ∂(empiricalLaw a N : Measure (Path E)))‖ ≤ 2 * ‖g‖ / (N : ℕ)

def nonpositiveConvention : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (rows rows' : ℕ → Path E) (N : ℕ → Positive) (μ : ProcessLaw E),
    (∀ j i, 0 < i → rows j i = rows' j i) →
    (IsShiftLimitAlong rows N μ ↔ IsShiftLimitAlong rows' N μ)

/-- The supremum is the largest nonnegative backward shift, or zero for the empty window.
The functions are the factors actually multiplied, so powers may be taken on the
positive integers before choosing the boundary value. -/
def productConventionBound : Prop :=
  ∀ (H : Finset ℤ) (N : Positive) (v : ℤ → Positive → ℂ) (w : ℕ → ℂ),
    (∀ h ∈ H, ∀ n, ‖v h n‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 (N : ℕ), ‖w n‖ ≤ 1) →
    let A (c : ℂ) :=
      (∑ n ∈ Finset.Icc 1 (N : ℕ), w n * ∏ h ∈ H,
        (if hp : 0 < (n : ℤ) + h then v h ⟨((n : ℤ) + h).toNat, by omega⟩ else c)) /
        ((N : ℕ) : ℂ)
    ‖A 0 - A 1‖ ≤ 2 * ((H.sup fun h => (-h).toNat : ℕ) : ℝ) / (N : ℕ)

/-- Signed powers of phases are formed before either boundary convention is applied. -/
def circlePowerConventionBound : Prop :=
  ∀ (H : Finset ℤ) (N : Positive) (a : ℤ → Positive → Circle) (k : ℤ → ℤ) (w : ℕ → ℂ),
    (∀ n ∈ Finset.Icc 1 (N : ℕ), ‖w n‖ ≤ 1) →
    let A (c : ℂ) := ShiftLimits.Phase.mean (N : ℕ) fun n =>
      w n * ∏ h ∈ H, (if hp : 0 < (n : ℤ) + h then
        ((a h ⟨((n : ℤ) + h).toNat, by omega⟩ ^ k h : Circle) : ℂ) else c)
    ‖A 0 - A 1‖ ≤ 2 * ((H.sup fun h => (-h).toNat : ℕ) : ℝ) / (N : ℕ)

def natCastCompletelyMultiplicative : Prop :=
  IsCompletelyMultiplicative (fun n : Positive => ((n : ℕ) : ℂ))

def natCastNoShiftLimit : Prop :=
  ∀ (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    ¬ IsOrdinaryShiftLimitAlong (fun n => ((n : ℕ) : ℂ)) N μ

end ComplexShiftLimits.ShiftLawsSpec
