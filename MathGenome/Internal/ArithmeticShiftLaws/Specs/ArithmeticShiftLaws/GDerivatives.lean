import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GColumnKernels
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace ArithmeticShiftLaws.GDerivativesSpec

open LocalUniformity.Eisenstein ComplexShiftLimits.Companion Set
open SeparationSpec (Joint)
open scoped ContDiff

/-- Weighted ordinary derivatives of the NT-LU Fourier profile on the positive half-line. -/
def weightedProfileStatement : Prop :=
  ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    FirstPoissonSpec.BandlimitedMajorant Φ f CΦ →
    ∀ a : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x →
      x ^ a * ‖iteratedDeriv a (RadialSpec.profile (fourier f)) x‖ ≤ B

/-- One bound through order `n` on the two enlarged boxes for all row parameters
and all second-column changes of scale. -/
def profileBoundsStatement : Prop :=
  ∀ (I : CompactRatios) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    FirstPoissonSpec.BandlimitedMajorant Φ f CΦ →
    ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 ≤ A →
      HasCjBound n
        (WithLp.ofLp ⁻¹' (Icc (I.lower / 2) (2 * I.upper) ×ˢ
          Icc (I.lower / 2) (2 * I.upper)))
        (fun z : Joint ℝ ℝ => RadialSpec.profile (fourier f) (A / (z.fst * z.snd))) K ∧
      ∀ scale ∈ Ico (1 : ℝ) 4,
        HasCjBound n
          (WithLp.ofLp ⁻¹' (Icc (I.lower / 16) (4 * I.upper) ×ˢ
            Icc (I.lower / 16) (4 * I.upper)))
          (fun w : Joint ℝ ℝ => RadialSpec.profile (fourier f)
            (A / (scale ^ 2 * w.fst * w.snd))) K

/-- Global derivative bounds for both zero-extended kernels, quadratic in the
derivative bound of the supported test. -/
def kernelBoundsStatement : Prop :=
  ∀ (I : CompactRatios) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    FirstPoissonSpec.BandlimitedMajorant Φ f CΦ →
    ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧
      (∀ A : ℝ, 0 ≤ A → ∀ (W : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ W → Function.support W ⊆ Icc I.lower I.upper →
        0 ≤ B → HasCjBound n univ W B →
        HasCjBound n univ (GColumnKernelsSpec.firstKernelValue f W A) (K * B ^ 2)) ∧
      (∀ A : ℝ, 0 ≤ A → ∀ scale ∈ Ico (1 : ℝ) 4, ∀ (U : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        0 ≤ B → HasCjBound n univ U B →
        HasCjBound n univ (GColumnKernelsSpec.secondKernelValue f U A scale) (K * B ^ 2))

end ArithmeticShiftLaws.GDerivativesSpec
