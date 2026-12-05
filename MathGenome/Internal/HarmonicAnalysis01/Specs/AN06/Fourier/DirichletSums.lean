import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Torus

/-! The symmetric Fourier sums and Dirichlet kernels in AN-06, Theorem 8.1. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace AN06.Fourier.DirichletSumsSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def DirichletKernelType := ℕ → AddCircle (1 : ℝ) → ℂ

def dirichletKernel (N : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k x

def PartialSumType := ℕ → (AddCircle (1 : ℝ) → ℂ) → AddCircle (1 : ℝ) → ℂ

def partialSum (N : ℕ) (f : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), P102.Periodic.Expected.coefficient 1 f k * fourier k x

def DirichletKernelEvalOne : Prop :=
  ∀ (N : ℕ) (x : TorusSpec.Torus 1 1),
    dirichletKernel N (TorusSpec.evalOne 1 x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), TorusSpec.mode 1 1 (fun _ => k) x

def PartialSumEvalOne : Prop :=
  ∀ (N : ℕ) (f : AddCircle (1 : ℝ) → ℂ) (x : TorusSpec.Torus 1 1),
    partialSum N f (TorusSpec.evalOne 1 x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        TorusSpec.coefficient 1 1 (f ∘ TorusSpec.evalOne 1) (fun _ => k) *
          TorusSpec.mode 1 1 (fun _ => k) x

def DirichletConvolutionExists : Prop :=
  ∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f (AddCircle.haarAddCircle (T := 1)) →
    ∀ (N : ℕ) (x : AddCircle (1 : ℝ)),
      Integrable (fun y => f (x - y) * dirichletKernel N y) AddCircle.haarAddCircle

def PartialSumEqConvolution : Prop :=
  ∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f (AddCircle.haarAddCircle (T := 1)) →
    ∀ (N : ℕ) (x : AddCircle (1 : ℝ)),
      partialSum N f x = P102.Periodic.Expected.convolution 1 f (dirichletKernel N) x

def DirichletKernelSineQuotient : Prop :=
  ∀ (N : ℕ) (t : ℝ), t ∉ Set.range ((↑) : ℤ → ℝ) →
    dirichletKernel N (t : AddCircle (1 : ℝ)) =
      ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)

end AN06.Fourier.DirichletSumsSpec
