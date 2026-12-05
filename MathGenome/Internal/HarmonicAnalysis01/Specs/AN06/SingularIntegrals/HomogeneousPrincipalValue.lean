import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.FourierSobolev.Specs.P102.U2.MaximalTruncation

/-!
# Smooth homogeneous principal-value convolution

The kernel hypotheses are exactly off-origin (C^1) regularity, positive
homogeneity of degree (-d), and cancellation for Euclidean surface measure.
The value at the origin is arbitrary.
-/

open MeasureTheory Set Metric Filter
open scoped NNReal Topology

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)
open P102.U2.MaximalTruncationData (Tests KernelRegularity)
open ExpandedFA.SingularIntegrals.StandardConvolution (testL2)

noncomputable section

def homogeneousKernelType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → Prop

structure HomogeneousKernel {d : ℕ} (k : Euclidean d → ℂ) : Prop where
  contDiff : ContDiffOn ℝ 1 k ({0}ᶜ : Set (Euclidean d))
  homogeneous : ∀ (r : ℝ), 0 < r → ∀ z : Euclidean d, z ≠ 0 →
    k (r • z) = ((r ^ d)⁻¹ : ℝ) • k z
  sphereMeanZero :
    (∫ z : sphere (0 : Euclidean d) 1, k z ∂(volume : Measure (Euclidean d)).toSphere) = 0

abbrev homogeneousKernelValue : homogeneousKernelType := @HomogeneousKernel

def principalValueType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → Tests d → Euclidean d → ℂ

/-- The candidate value for the limit through all positive radii. -/
def principalValue : principalValueType := fun k φ x =>
  limUnder (𝓝[>] (0 : ℝ)) (fun ε => radialTruncation (convolutionKernel k) φ ε x)

def smoothL2ActionType : Type := ∀ {d : ℕ}, Operator d → (Euclidean d → ℂ) → Prop

/-- Agreement with the test principal values as Lebesgue a.e. classes. -/
def SmoothL2Action : smoothL2ActionType := fun {d} T k =>
  ∀ φ : Tests d,
    (T (testL2 φ) : Euclidean d → ℂ) =ᵐ[volume] principalValue k φ

/-- A finite common constant for the kernel size and Euclidean coordinate
gradient bounds, with the latter recorded in `KernelRegularity`. -/
def homogeneousKernelBoundsType : Prop :=
  ∀ {d : ℕ} (k : Euclidean d → ℂ), HomogeneousKernel k →
    ∃ B : ℝ≥0, KernelRegularity k B ∧ KernelSize (convolutionKernel k) B

def homogeneousAnnularCancellationType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (k : Euclidean d → ℂ), HomogeneousKernel k →
    ∀ ε R : ℝ, 0 < ε →
      (∫ z in {z : Euclidean d | ε < ‖z‖ ∧ ‖z‖ < R}, k z ∂volume) = 0

/-- Absolute existence of the positive-radius truncations and pointwise
convergence on every smooth compactly supported input. -/
def homogeneousSmoothPrincipalValueType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (k : Euclidean d → ℂ), HomogeneousKernel k →
    ∀ (φ : Tests d) (x : Euclidean d),
      (∀ ε : ℝ, 0 < ε →
        IntegrableOn (fun y => k (x - y) * φ y) {y | ε < ‖x - y‖} volume) ∧
      Tendsto (fun ε => radialTruncation (convolutionKernel k) φ ε x)
        (𝓝[>] 0) (𝓝 (principalValue k φ x))

/-- The smooth-input extension yields both kernel formulations for all
compactly supported (L^2) inputs. The integral exists at every off-support
point, while equality with the operator holds almost everywhere there. -/
def homogeneousKernelRepresentationType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (k : Euclidean d → ℂ) (T : Operator d),
    HomogeneousKernel k → SmoothL2Action T k →
      (∃ A : ℝ≥0, KernelHypotheses T k A) ∧
      (∃ A : ℝ≥0, StandardKernel T (convolutionKernel k) 1 A) ∧
      (∀ (f : Euclidean d → ℂ), MemLp f 2 volume → ∀ S : Set (Euclidean d),
        IsCompact S → (∀ᵐ y ∂volume, y ∉ S → f y = 0) →
        ∀ x ∉ S, Integrable (fun y => k (x - y) * f y) volume)

end

end Specs.AN06.SingularIntegrals
