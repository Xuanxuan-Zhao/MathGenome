import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Real Legendre integrals in AN14, Theorem 4.1.
The parameter is m = k². The formulas are used for 0 < m < 1, n < 1 and
arbitrary real amplitude. Total functions allow endpoint evaluations and limits.
No convergence outside the stated range is implied by totalization. -/

noncomputable section
namespace Specs.JointExpansions.AN14.Legendre

def unary : Type := ℝ → ℝ
def binary : Type := ℝ → ℝ → ℝ
def ternary : Type := ℝ → ℝ → ℝ → ℝ

/-- Positive square root on the stated parameter range. -/
def weight (m θ : ℝ) : ℝ := Real.sqrt (1 - m * Real.sin θ ^ 2)

def F (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, 1 / weight m θ

def E (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, weight m θ

def Pi (n φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, 1 / ((1 - n * Real.sin θ ^ 2) * weight m θ)

def K (m : ℝ) : ℝ := F (Real.pi / 2) m

def completeE (m : ℝ) : ℝ := E (Real.pi / 2) m

def completePi (n m : ℝ) : ℝ := Pi n (Real.pi / 2) m

end Specs.JointExpansions.AN14.Legendre
