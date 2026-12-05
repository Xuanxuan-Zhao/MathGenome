import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The filters and scaling construction of AN06-C06-05 on the real line. -/

open MeasureTheory Filter Set
open scoped FourierTransform Convolution Topology

namespace Specs.AN06.Wavelets.Daubechies

noncomputable section

def phase (t : ℝ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

def m₀ : ℝ → ℂ := fun t =>
  ((1 + (Real.sqrt 3 : ℂ)) + (3 + (Real.sqrt 3 : ℂ)) * phase t +
    (3 - (Real.sqrt 3 : ℂ)) * phase (2 * t) +
    (1 - (Real.sqrt 3 : ℂ)) * phase (3 * t)) / 8

def m₁ : ℝ → ℂ := fun t => phase (3 * t) * star (m₀ (t + 1 / 2))

def a : ℝ := (1 + Real.sqrt 3) / 2

def b : ℝ := (1 - Real.sqrt 3) / 2

def lowPassFactor (t : ℝ) : ℂ := a + (b : ℂ) * phase t

def averagingFactor (t : ℝ) : ℂ := (1 + phase t) / 2

def decayExponent : ℝ := 2 - Real.log (Real.sqrt 3) / Real.log 2

/-- The mesh after n halvings, so factor j starts with mesh (j+1). -/
def mesh (n : ℕ) : ℝ := (1 / 2) ^ n

def box : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => 1)

/-- The triangle obtained by convolving the box with itself. -/
def triangle : ℝ → ℝ := box ⋆[ContinuousLinearMap.mul ℝ ℝ] box

/-- Convolution with a δ₀ + b δ_(mesh (n+1)) at the successor step. -/
def cascade : ℕ → ℝ → ℝ
  | 0 => triangle
  | n + 1 => fun x => a * cascade n x + b * cascade n (x - mesh (n + 1))

def transform (f : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun x => (f x : ℂ))

def partialProduct (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ∏ j ∈ Finset.range n, f (mesh (j + 1) * t)

def m₀Type : Type := ℝ → ℂ
def m₁Type : Type := ℝ → ℂ
def decayExponentType : Type := ℝ
def cascadeType : Type := ℕ → ℝ → ℝ
def transformType : Type := (ℝ → ℝ) → ℝ → ℂ

def factorizationType : Prop := ∀ t, m₀ t = averagingFactor t ^ 2 * lowPassFactor t

def cascadeTransformType : Prop := ∀ n t,
  transform (cascade n) t = transform box t ^ 2 * partialProduct lowPassFactor n t

def cascadeBoundType : Prop :=
  1 < decayExponent ∧ ∃ C : ℝ, 0 < C ∧ ∀ n t,
    ‖transform (cascade n) t‖ ≤ C * (1 + |t|) ^ (-decayExponent)

/-- The real continuous scaling function and its Fourier properties. -/
def IsScalingFunction (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ Function.support φ ⊆ Icc 0 3 ∧
  Integrable φ ∧ MemLp φ 2 volume ∧ (∫ x, φ x) = 1 ∧
  TendstoUniformly cascade φ atTop ∧
  TendstoLocallyUniformly (partialProduct m₀) (transform φ) atTop ∧
  (∀ t, transform φ (2 * t) = m₀ t * transform φ t) ∧
  (∀ k : ℤ, k ≠ 0 → transform φ k = 0) ∧
  1 < decayExponent ∧ ∃ C : ℝ, 0 < C ∧ ∀ t,
    ‖transform φ t‖ ≤ C * (1 + |t|) ^ (-decayExponent)

def scalingExistsType : Prop := ∃ φ : ℝ → ℝ, IsScalingFunction φ

end

end Specs.AN06.Wavelets.Daubechies
