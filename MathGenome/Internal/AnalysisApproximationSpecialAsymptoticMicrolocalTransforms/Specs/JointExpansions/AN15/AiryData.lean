import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Complex
noncomputable section

namespace JointExpansions.AN15.Airy

def omega : ℂ := exp (2 * Real.pi * I / 3)

def uPlus : ℂ := exp (I * Real.pi / 3)

def uMinus : ℂ := exp (-I * Real.pi / 3)

def kernel (t z : ℂ) : ℂ := exp (t ^ 3 / 3 - z * t)

/-- Both radii increase in the integral, so the inward lower ray is subtracted. -/
def Ai (z : ℂ) : ℂ :=
  (∫ r : ℝ in Set.Ioi 0,
    uPlus * kernel (r * uPlus) z - uMinus * kernel (r * uMinus) z) /
    (2 * Real.pi * I)

def Bi (z : ℂ) : ℂ :=
  exp (-I * Real.pi / 6) * Ai (omega ^ 2 * z) +
  exp (I * Real.pi / 6) * Ai (omega * z)

def AiReal (x : ℝ) : ℝ := (Ai x).re

def BiReal (x : ℝ) : ℝ := (Bi x).re

namespace Expected

def constantType := ℂ
def kernelType := ℂ → ℂ → ℂ
def complexType := ℂ → ℂ
def realType := ℝ → ℝ

end Expected
end JointExpansions.AN15.Airy
