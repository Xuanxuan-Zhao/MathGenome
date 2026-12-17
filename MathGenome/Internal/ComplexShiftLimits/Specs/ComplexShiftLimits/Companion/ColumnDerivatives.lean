import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnKernels
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace ComplexShiftLimits.Companion.ColumnDerivativesSpec

open LocalUniformity.Eisenstein Set
open SeparationSpec (Joint)
open scoped ContDiff

/-- The logarithmically weighted ordinary derivatives on the positive half-line. -/
def weightedProfileStatement : Prop :=
  ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    FirstPoissonSpec.BandlimitedMajorant Φ f CΦ →
    ∀ a : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x →
      x ^ a * ‖iteratedDeriv a (RadialSpec.profile (fourier f)) x‖ ≤ B

/-- The respective closed boxes for the two periodic expansions. -/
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

/-- Quadratic bounds for the actual zero-extended kernels with the common
C^n derivative-ball convention of the upstream separation theorem. -/
def kernelBoundsStatement : Prop :=
  ∀ (I : CompactRatios) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    FirstPoissonSpec.BandlimitedMajorant Φ f CΦ →
    ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧
      (∀ (A : ℝ), 0 ≤ A → ∀ (W : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ W → Function.support W ⊆ Icc I.lower I.upper →
        0 ≤ B → HasCjBound n univ W B →
        HasCjBound n univ (ColumnKernelsSpec.firstKernelValue f W A) (K * B ^ 2)) ∧
      (∀ (A : ℝ), 0 ≤ A → ∀ scale ∈ Ico (1 : ℝ) 4, ∀ (U : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        0 ≤ B → HasCjBound n univ U B →
        HasCjBound n univ (ColumnKernelsSpec.secondKernelValue f U A scale) (K * B ^ 2))

end ComplexShiftLimits.Companion.ColumnDerivativesSpec
