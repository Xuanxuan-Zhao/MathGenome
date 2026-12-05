import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.ConvolutionData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-variable kernels and radial truncations

The data of AN-06, Theorem 2.4, and the radial cutoffs of Theorems 2.2
and 2.4. The kernel and integral formulas use native Euclidean volume.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

noncomputable section

def kernelType : Type 1 := ℕ → Type

/-- The first argument is the output point and the second is the integration variable. -/
abbrev Kernel : kernelType := fun d => Euclidean d → Euclidean d → ℂ

def kernelMeasurableType : Type := ∀ {d : ℕ}, Kernel d → Prop

/-- Joint Borel measurability on the complement of the diagonal. -/
def KernelMeasurable : kernelMeasurableType := fun {d} K =>
  Measurable (fun z : {z : Euclidean d × Euclidean d // z.1 ≠ z.2} =>
    K z.val.1 z.val.2)

def zeroDiagonalType : Type := ∀ {d : ℕ}, Kernel d → Kernel d

/-- A convention for extending the off-diagonal values across the diagonal. -/
def zeroDiagonal : zeroDiagonalType := fun K x y =>
  if x = y then 0 else K x y

def offSupportType : Type := ∀ {d : ℕ}, Operator d → Kernel d → Prop

/-- Off each compact a.e. support, the initial L² action has the kernel
representation almost everywhere. -/
def OffSupport : offSupportType := fun {d} T K =>
  ∀ (f : Euclidean d → ℂ) (h2 : MemLp f 2 volume) (S : Set (Euclidean d)),
    IsCompact S → (∀ᵐ y ∂volume, y ∉ S → f y = 0) →
    ∀ᵐ x ∂volume, x ∉ S → T (h2.toLp f) x = ∫ y, K x y * f y ∂volume

def kernelSizeType : Type := ∀ {d : ℕ}, Kernel d → ℝ≥0 → Prop

/-- The pointwise size estimate at all distinct points. -/
def KernelSize : kernelSizeType := fun {d} K A =>
  ∀ x y, x ≠ y → ‖K x y‖ ≤ (A : ℝ) / ‖x - y‖ ^ (d : ℕ)

def kernelRegularityType : Type := ∀ {d : ℕ}, Kernel d → ℝ → ℝ≥0 → Prop

/-- The Hölder estimate for changing the output point. -/
def KernelFirstRegularity : kernelRegularityType := fun {d} K α A =>
  ∀ x y x', x ≠ y → 2 * ‖x - x'‖ ≤ ‖x - y‖ →
    ‖K x y - K x' y‖ ≤ (A : ℝ) * ‖x - x'‖ ^ α / ‖x - y‖ ^ ((d : ℝ) + α)

/-- The Hölder estimate for changing the integration variable. -/
def KernelSecondRegularity : kernelRegularityType := fun {d} K α A =>
  ∀ x y y', x ≠ y → 2 * ‖y - y'‖ ≤ ‖x - y‖ →
    ‖K x y - K x y'‖ ≤ (A : ℝ) * ‖y - y'‖ ^ α / ‖x - y‖ ^ ((d : ℝ) + α)

def standardKernelType : Type := ∀ {d : ℕ}, Operator d → Kernel d → ℝ → ℝ≥0 → Prop

/-- The standard-kernel assumptions with the same finite constant in all
three estimates. -/
structure StandardKernel {d : ℕ} (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0) :
    Prop where
  measurable : KernelMeasurable K
  offSupport : OffSupport T K
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  size : KernelSize K A
  firstRegularity : KernelFirstRegularity K α A
  secondRegularity : KernelSecondRegularity K α A

abbrev standardKernelValue : standardKernelType := @StandardKernel

def radialTruncationType : Type :=
  ∀ {d : ℕ}, Kernel d → (Euclidean d → ℂ) → ℝ → Euclidean d → ℂ

/-- The integral with strict radial cutoff in the integration variable.
Absolute integrability on the relevant input spaces is a separate result. -/
def radialTruncation : radialTruncationType := fun K f ε x =>
  ∫ y in {y | ε < ‖x - y‖}, K x y * f y ∂volume

def maximalTruncationType : Type :=
  ∀ {d : ℕ}, Kernel d → (Euclidean d → ℂ) → Euclidean d → ℝ≥0∞

/-- The supremum over every real radius greater than zero, with extended values. -/
def maximalTruncation : maximalTruncationType := fun K f x =>
  ⨆ (ε : ℝ) (_ : 0 < ε), ‖radialTruncation K f ε x‖ₑ

def convolutionKernelType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → Kernel d

/-- The two-variable kernel induced by a convolution kernel, in particular
by the homogeneous convolution of Theorem 2.2. -/
def convolutionKernel : convolutionKernelType := fun k x y => k (x - y)

def kernelMeasurableIffType : Prop :=
  ∀ {d : ℕ} (K : Kernel d),
    KernelMeasurable K ↔ Measurable (Function.uncurry (zeroDiagonal K))

def offSupportCongrType : Prop :=
  ∀ {d : ℕ} (T : Operator d) {K L : Kernel d},
    (∀ x y, x ≠ y → K x y = L x y) → (OffSupport T K ↔ OffSupport T L)

def radialTruncationCongrType : Prop :=
  ∀ {d : ℕ} {K L : Kernel d}, (∀ x y, x ≠ y → K x y = L x y) →
    ∀ (f : Euclidean d → ℂ) (ε : ℝ), 0 < ε → ∀ x,
      radialTruncation K f ε x = radialTruncation L f ε x

def maximalTruncationCongrType : Prop :=
  ∀ {d : ℕ} {K L : Kernel d}, (∀ x y, x ≠ y → K x y = L x y) →
    ∀ (f : Euclidean d → ℂ) (x : Euclidean d),
      maximalTruncation K f x = maximalTruncation L f x

end

end Specs.AN06.SingularIntegrals
