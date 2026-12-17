import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Int.Interval

open MeasureTheory
open scoped BigOperators NNReal

namespace ComplexShiftLimits.MaskAdmissibilitySpec
noncomputable section

open ShiftSpec ResidueSpec AbstractMaskSpec TopCoordinatesSpec

/-- Use the same bound for the cross-comparison and for both self-comparisons. -/
def maskComparisonDegree (k₁ k₂ : ℕ) : ℕ := max k₁ k₂

/-- If a model has smaller degree than the comparison bound, its top at that
bound is one. -/
def maskTopAtDegree (degree bound : ℕ) (t : Circle) : Circle :=
  if degree < bound then 1 else t

/-- At almost every residue, a single polynomial matches all live sites. -/
def maskAdmissible (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle) : Prop :=
  (∀ᵐ z ∂residueHaar, M₁.radius z = M₂.radius (z + a)) ∧
    (∀ᵐ z ∂residueHaar, ∃ Q ∈ phasePolynomialFiber k t,
      ∀ h : ℤ, 0 < M₁.radius (translate h z) →
        maskPhase M₁ (translate h z) = maskPhase M₂ (translate h (z + a)) * Q h)

/-- The possible top ratios, obtained by projecting admissible pairs. -/
def maskLeadingSet (k : ℕ) (M₁ M₂ : ResidueMask) : Set Circle :=
  {t | ∃ a, maskAdmissible k M₁ M₂ a t}

/-- Sum the complex absolute discrepancies over the live sites in `[-n,n]`. -/
def maskWindowError (M₁ M₂ : ResidueMask) (a : ProfiniteInt)
    (n : ℕ) (z : ProfiniteInt) (Q : Path Circle) : ℝ :=
  open Classical in
  ∑ h ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    if 0 < M₁.radius (translate h z) then
      ‖(maskPhase M₁ (translate h z) : ℂ) -
        ((maskPhase M₂ (translate h (z + a)) * Q h : Circle) : ℂ)‖
    else 0

/-- Minimize over the lower coefficients with the top fixed. -/
def maskWindowMinimum (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle)
    (n : ℕ) (z : ProfiniteInt) : ℝ :=
  ⨅ lower : Fin k → Circle, maskWindowError M₁ M₂ a n z (maskedPolynomial t lower)

/-- The finite cost is the Haar integral of the pointwise minimum. -/
def maskFiniteCost (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle)
    (n : ℕ) : ℝ :=
  ∫ z, maskWindowMinimum k M₁ M₂ a t n z ∂residueHaar

abbrev maskComparisonDegreeType := type_of% @maskComparisonDegree
abbrev maskTopAtDegreeType := type_of% @maskTopAtDegree
abbrev maskAdmissibleType := type_of% @maskAdmissible
abbrev maskLeadingSetType := type_of% @maskLeadingSet
abbrev maskWindowErrorType := type_of% @maskWindowError
abbrev maskWindowMinimumType := type_of% @maskWindowMinimum
abbrev maskFiniteCostType := type_of% @maskFiniteCost

def maskPolynomialFiberPaddedStatement : Prop :=
  ∀ {degree bound : ℕ} (_h : degree ≤ bound) (t : Circle),
    phasePolynomialFiber degree t ⊆ phasePolynomialFiber bound (maskTopAtDegree degree bound t)

def maskWindowMinimumLeastStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle) (n : ℕ) (z : ProfiniteInt),
    IsLeast (maskWindowError M₁ M₂ a n z '' phasePolynomialFiber k t)
      (maskWindowMinimum k M₁ M₂ a t n z)

def maskWindowMinimumCountableStatement : Prop :=
  ∀ (k : ℕ) (s : Set (Fin k → Circle)), s.Countable → Dense s →
    ∀ (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle) (n : ℕ) (z : ProfiniteInt),
      maskWindowMinimum k M₁ M₂ a t n z =
        ⨅ lower : s, maskWindowError M₁ M₂ a n z (maskedPolynomial t lower.val)

def measurable_maskWindowMinimumStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle) (n : ℕ),
    Measurable (maskWindowMinimum k M₁ M₂ a t n)

def integrable_maskWindowMinimumStatement : Prop :=
  ∀ (k : ℕ) (M₁ M₂ : ResidueMask) (a : ProfiniteInt) (t : Circle) (n : ℕ),
    Integrable (maskWindowMinimum k M₁ M₂ a t n) residueHaar

end
end ComplexShiftLimits.MaskAdmissibilitySpec
