import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.OrderDivisorDefinitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open D12Complex.OrderDivisorDefinitions
namespace FourVolumeAnalysis.AN04.HalfGrowth

def F (z : ℂ) : ℂ := ∑' n : ℕ, (-1 : ℂ)^n * z^n / (2*n).factorial

namespace Specs

def series : Prop := ∀ z : ℂ,
  HasSum (fun n : ℕ => (-1 : ℂ)^n * z^n / (2*n).factorial) (F z)

def entire : Prop := Differentiable ℂ F

def square : Prop := ∀ w : ℂ, F (w^2) = Complex.cos w

def maximum : Prop := ∀ r : ℝ, 0 ≤ r →
  F (-(r : ℂ)) = (Real.cosh (Real.sqrt r) : ℂ) ∧
  maximumModulus F r = Real.cosh (Real.sqrt r)

def halfOrder : Prop := ∃ f : NonzeroEntireFunction,
  f.toFun = F ∧ order f = ENNReal.ofReal (1 / 2)
end Specs
end FourVolumeAnalysis.AN04.HalfGrowth
