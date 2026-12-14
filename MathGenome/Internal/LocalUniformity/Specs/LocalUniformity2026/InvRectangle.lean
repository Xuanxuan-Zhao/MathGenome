import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

open scoped BigOperators

namespace LocalUniformity.InvRectangleSpec

noncomputable section
open Classical

/-- The integer points of the paper's `[N]`. -/
def interval (N : ℕ) : Finset ℤ := Finset.Icc 1 (N : ℤ)

abbrev ShiftQuadruple := ℤ × ℤ × ℤ × ℤ

def additiveQuadruples (H : Finset ℤ) : Finset ShiftQuadruple :=
  (H ×ˢ H ×ˢ H ×ˢ H).filter
    (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)

def correlation (N : ℕ) (f : IntegerSequence) (B : ℤ → IntegerSequence) (h : ℤ) : ℂ :=
  (∑ n ∈ interval N, f (n + h) * conjugate (f n) * B h n) / (N : ℂ)

def rectangleSum (N : ℕ) (B : ℤ → IntegerSequence) (q : ShiftQuadruple) : ℂ :=
  let (h₁, h₂, h₃, h₄) := q
  let x := h₁ - h₄
  ∑ n ∈ (interval N).filter (fun n => n + x ∈ interval N),
    B h₁ n * B h₂ (n + x) * conjugate (B h₃ n * B h₄ (n + x))

/-- The four-shift calculation (i-quad), with the permitted change of
exponent in the common size bound. The ordered quadruples may repeat shifts. -/
def fourShiftStatement : Prop :=
  ∀ C : ℕ, ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → InvSizeSpec.LongEnough A L N →
    ∀ (f : IntegerSequence) (H : Finset ℤ) (B : ℤ → IntegerSequence),
      OneBoundedOnIntegers f →
      (∀ n, n ∉ interval N → f n = 0) →
      H ⊆ interval N →
      InvSizeSpec.Dense A C H.card N →
      (∀ h ∈ H, ∀ n ∈ interval N, ‖B h n‖ ≤ InvSizeSpec.Q A C) →
      (∀ h ∈ H, InvSizeSpec.LargeMean A C (correlation N f B h)) →
      (N : ℝ)^3 / InvSizeSpec.Q A D ≤
        (((additiveQuadruples H).filter
          (fun q => (N : ℝ) / InvSizeSpec.Q A D ≤ ‖rectangleSum N B q‖)).card : ℝ)

end

end LocalUniformity.InvRectangleSpec
