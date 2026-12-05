import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions
import MathGenome.Internal.FourierSobolev.Specs.P102.U3.LittlewoodPaleyUpper

open MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Specs.AN06.Fourier.HomogeneousProjections

open Specs.AN06.Fourier (Euclidean Schwartz integralFourierInv schwartzFourier)
open Specs.AN06.Convolution (convolution convolutionExistsAt)
open P102.U3.Mihlin (IsCutoff IsPartition annulus block)
open P102.U3.LittlewoodPaley (projection)
open P102.U2.CZLpData (Exponent)

noncomputable section

def cutoffType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) → Prop

/-- The paper's smooth real, radially nonincreasing cutoff. -/
def Cutoff : cutoffType := fun χ =>
  ContDiff ℝ ∞ χ ∧
  (∀ x y, ‖x‖ ≤ ‖y‖ → χ y ≤ χ x) ∧
  (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
  (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧
  (∀ x, 2 ≤ ‖x‖ → χ x = 0)

def blockKernelType : Type := ∀ {d : ℕ}, (Euclidean d → ℝ) → ℤ → Euclidean d → ℂ

/-- The inverse integral Fourier transform of the rescaled annular symbol. -/
def blockKernel : blockKernelType := fun χ j =>
  integralFourierInv (fun ξ => (block χ j ξ : ℂ))

/-- The dyadic partition has strict annular support, sum one away from zero,
and finite support in the scale index, with at most two active scales. -/
def cutoffPartitionType : Prop := ∀ {d : ℕ}, 0 < d → ∀ χ : Euclidean d → ℝ,
  Cutoff χ → IsCutoff χ ∧ IsPartition χ

/-- Off the origin, the same finite set of indices works in a neighborhood. -/
def locallyFiniteBlocksType : Prop := ∀ {d : ℕ}, 0 < d →
  ∀ χ : Euclidean d → ℝ, Cutoff χ → ∀ ξ : Euclidean d, ξ ≠ 0 →
    ∃ J : Finset ℤ, ∀ᶠ ζ in 𝓝 ξ, ∀ j ∉ J, block χ j ζ = 0

def smoothCompactSymbolType : Prop := ∀ {d : ℕ}, 0 < d →
  ∀ χ : Euclidean d → ℝ, Cutoff χ → ∀ j : ℤ,
    ContDiff ℝ ∞ (fun ξ => (block χ j ξ : ℂ)) ∧
    HasCompactSupport (fun ξ => (block χ j ξ : ℂ))

def schwartzBlockKernelType : Prop := ∀ {d : ℕ}, 0 < d →
  ∀ χ : Euclidean d → ℝ, Cutoff χ → ∀ j : ℤ,
    Integrable (blockKernel χ j) volume ∧
    ∃ K : Schwartz d, (K : Euclidean d → ℂ) = blockKernel χ j ∧
      ∀ ξ, schwartzFourier d K ξ = (block χ j ξ : ℂ)

/-- The released multiplier equals the paper's integral convolution on every
interior Lᵖ space. The integral is absolutely convergent almost everywhere. -/
def projectionEqConvolutionType : Prop := ∀ {d : ℕ}, 0 < d →
  ∀ χ : Euclidean d → ℝ, Cutoff χ → ∀ (p : Exponent) (j : ℤ)
    (f : Euclidean d → ℂ) (hf : MemLp f p.val volume),
    (∀ᵐ x ∂volume, convolutionExistsAt (blockKernel χ j) f x) ∧
    (projection p (annulus χ) j (hf.toLp f) : Euclidean d → ℂ)
      =ᵐ[volume] convolution (blockKernel χ j) f

end

end Specs.AN06.Fourier.HomogeneousProjections
