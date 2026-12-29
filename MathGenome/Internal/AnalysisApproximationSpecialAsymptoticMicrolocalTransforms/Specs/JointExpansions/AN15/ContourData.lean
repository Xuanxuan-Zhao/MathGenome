import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Filter MeasureTheory
open scoped Topology Real

namespace JointExpansions.AN15.Watson

def angle (β : ℝ) : ℝ := π / 2 + β

def direction (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

def point (r θ : ℝ) : ℂ := (r : ℂ) * direction θ

/-- Pullback of f(w) dw along the ray at angle θ, with signed bounds
determining the orientation. -/
def rayForm (θ : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  f (point t θ) * direction θ

/-- Pullback along the circle of radius L with increasing argument. -/
def arcForm (L : ℝ) (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  f (point L θ) * (Complex.I * point L θ)

def IntegralRelation := ℝ → ℝ → (ℂ → ℂ) → ℂ → Prop

/-- Γ_L acts on f(w) dw by two independent improper integrals and
a finite circular arc. No inverse-transform normalization is included. -/
def HasIntegral : IntegralRelation := fun β L f z =>
  let α := angle β
  let lower := rayForm (-α) f
  let upper := rayForm α f
  let arc := arcForm L f
  0 < β ∧ β < π / 2 ∧ 0 < L ∧
  (∀ R : ℝ, L ≤ R → IntervalIntegrable lower volume R L) ∧
  IntervalIntegrable arc volume (-α) α ∧
  (∀ R : ℝ, L ≤ R → IntervalIntegrable upper volume L R) ∧
  ∃ a b : ℂ,
    Tendsto (fun R : ℝ => ∫ t in R..L, lower t) atTop (𝓝 a) ∧
    Tendsto (fun R : ℝ => ∫ t in L..R, upper t) atTop (𝓝 b) ∧
    z = a + (∫ θ in (-α)..α, arc θ) + b

def IntegralFunction := ℝ → ℝ → (ℂ → ℂ) → ℂ

/-- Totalized contour integral. Use HasIntegral to assert convergence. -/
def integral : IntegralFunction := by
  classical
  exact fun β L f => if h : ∃ z, HasIntegral β L f z then h.choose else 0

end JointExpansions.AN15.Watson
