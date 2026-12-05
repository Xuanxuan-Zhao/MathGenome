import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The scalar masks and frequency symbols in the Meyer construction of AN06-D04-11. -/

open scoped ContDiff Matrix Topology

namespace FourierAN06.Meyer

noncomputable section

namespace Spec

def realMaskType : Type := ℝ → ℝ

def complexMaskType : Type := ℝ → ℂ

def filterMatrixType : Type := ℝ → Matrix (Fin 2) (Fin 2) ℂ

def cutoffValue : realMaskType := Real.smoothTransition

def bValue : realMaskType :=
  fun t => Real.cos ((Real.pi / 2) * cutoffValue (3 * |t| - 1))

def m₀Value : realMaskType :=
  fun t => bValue (2 * toIcoMod (p := (1 : ℝ)) zero_lt_one (-(1 / 2 : ℝ)) t)

def m₁Value : complexMaskType :=
  fun t => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I) *
    star (↑(m₀Value (t + 1 / 2)) : ℂ)

def filterMatrixValue : filterMatrixType :=
  fun t => !![(m₀Value t : ℂ), (m₀Value (t + 1 / 2) : ℂ); m₁Value t, m₁Value (t + 1 / 2)]

def scalingSymbolValue : complexMaskType := fun t => (bValue t : ℂ)

def waveletSymbolValue : complexMaskType :=
  fun t => m₁Value (t / 2) * scalingSymbolValue (t / 2)

def cutoffSmooth : Prop := ContDiff ℝ ∞ cutoffValue

def cutoffZero : Prop := ∀ t : ℝ, t ≤ 0 → cutoffValue t = 0

def cutoffOne : Prop := ∀ t : ℝ, 1 ≤ t → cutoffValue t = 1

def cutoffSymmetric : Prop := ∀ t : ℝ, cutoffValue t + cutoffValue (1 - t) = 1

def bSmooth : Prop := ContDiff ℝ ∞ bValue

def bEven : Prop := Function.Even bValue

def bOne : Prop := ∀ t : ℝ, |t| ≤ 1 / 3 → bValue t = 1

def bZero : Prop := ∀ t : ℝ, 2 / 3 ≤ |t| → bValue t = 0

def bPeriodization : Prop :=
  ∀ t : ℝ, (∑' n : ℤ, |bValue (t + n)| ^ 2) = 1

def m₀Smooth : Prop := ContDiff ℝ ∞ m₀Value

def m₀Periodic : Prop := Function.Periodic m₀Value 1

def m₀OnInterval : Prop :=
  ∀ t : ℝ, t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) → m₀Value t = bValue (2 * t)

def m₁Smooth : Prop := ContDiff ℝ ∞ m₁Value

def m₁Periodic : Prop := Function.Periodic m₁Value 1

def refinement : Prop := ∀ t : ℝ, bValue (2 * t) = m₀Value t * bValue t

def filterNorm : Prop := ∀ t : ℝ, |m₀Value t| ^ 2 + |m₀Value (t + 1 / 2)| ^ 2 = 1

def filtersUnitary : Prop := ∀ t : ℝ, filterMatrixValue t ∈ Matrix.unitaryGroup (Fin 2) ℂ

def scalingSymbolSmooth : Prop := ContDiff ℝ ∞ scalingSymbolValue

def scalingSymbolCompact : Prop := HasCompactSupport scalingSymbolValue

def scalingSymbolSymmetric : Prop := ∀ t : ℝ, scalingSymbolValue (-t) = star (scalingSymbolValue t)

def waveletSymbolSmooth : Prop := ContDiff ℝ ∞ waveletSymbolValue

def waveletSymbolCompact : Prop := HasCompactSupport waveletSymbolValue

def waveletSymbolSymmetric : Prop := ∀ t : ℝ, waveletSymbolValue (-t) = star (waveletSymbolValue t)

def waveletSymbolVanishingNearZero : Prop := waveletSymbolValue =ᶠ[𝓝 0] 0

end Spec

end

end FourierAN06.Meyer
