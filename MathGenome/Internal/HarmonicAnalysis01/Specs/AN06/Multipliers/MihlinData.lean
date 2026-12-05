import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Shared data for the dyadic kernels and the Mihlin multiplier theorem. -/

open MeasureTheory
open scoped ContDiff

namespace Specs.AN06.Multipliers.Mihlin

open Specs.AN06.Fourier (Euclidean L2 coordinateBasis integralFourierInv l2Fourier)

noncomputable section

def orderType : Type := ℕ → ℕ

/-- The derivative count is the least integer strictly above half the dimension. -/
def order : orderType := fun d => d / 2 + 1

def scaleType : Type := ℤ → ℝ

def scale : scaleType := fun j => (2 : ℝ) ^ j

def symbolBoundType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → ℝ → Prop

/-- An ordered word of length `n` records the coordinate directions of a
derivative of total order `n`. The empty word gives the symbol bound itself. -/
def SymbolBound : symbolBoundType := fun {d} m A =>
  ContDiffOn ℝ (order d) m ({0}ᶜ : Set (Euclidean d)) ∧
  ∀ (n : ℕ), n ≤ order d → ∀ (β : Fin n → Fin d) (ξ : Euclidean d), ξ ≠ 0 →
    ‖iteratedFDeriv ℝ n m ξ (fun k => coordinateBasis d (β k))‖ ≤
      A * ‖ξ‖ ^ (-(n : ℤ))

def hasL2SymbolType : Type := ∀ {d : ℕ}, (L2 d →L[ℂ] L2 d) → (Euclidean d → ℂ) → Prop

/-- Fourier-side action on every input in the canonical Plancherel space. -/
def HasL2Symbol : hasL2SymbolType := fun {d} T m =>
  ∀ f : L2 d,
    (l2Fourier d (T f) : Euclidean d → ℂ) =ᵐ[volume]
      fun ξ => m ξ * l2Fourier d f ξ

def isCutoffType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) → Prop

/-- The cutoff in the dyadic kernel lemma, with its values on the two ball
boundaries included. -/
def IsCutoff : isCutoffType := fun χ =>
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
  (∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 1) ∧
  (∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 0)

def annulusType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) → Euclidean d → ℝ

def annulus : annulusType := fun χ ξ => χ ξ - χ ((2 : ℝ) • ξ)

def annularSymbolType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℤ → Euclidean d → ℂ

def annularSymbol : annularSymbolType := fun χ m j ξ =>
  m (scale j • ξ) * (annulus χ ξ : ℂ)

def inverseKernelType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℤ → Euclidean d → ℂ

def inverseKernel : inverseKernelType := fun χ m j =>
  integralFourierInv (annularSymbol χ m j)

def gradientType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → Euclidean d → EuclideanSpace ℂ (Fin d)

/-- The real coordinate derivatives of a complex-valued kernel, with the
Euclidean norm on the resulting vector. -/
def gradient : gradientType := fun {d} f x =>
  WithLp.toLp 2 (fun k => fderiv ℝ f x (coordinateBasis d k))

def dilatedKernelType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℤ → Euclidean d → ℂ

def dilatedKernel : dilatedKernelType := fun {d} χ m j x =>
  (scale j ^ d : ℝ) • inverseKernel χ m j (scale j • x)

def finiteKernelType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → Finset ℤ → Euclidean d → ℂ

def finiteKernel : finiteKernelType := fun χ m J x =>
  ∑ j ∈ J, dilatedKernel χ m j x

end

end Specs.AN06.Multipliers.Mihlin
