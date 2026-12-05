import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Torus

/-! Fejér kernels on the period-one circle and their products in AN-06. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace AN06.Fourier.FejerKernelSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def FejerKernelType := ℕ → AddCircle (1 : ℝ) → ℂ

/-- The nonnegative norm-square kernel, cast to the scalar field of Fourier modes. -/
def fejerKernel (N : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ((N + 1 : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (N + 1), fourier (j : ℤ) t‖ ^ 2 : ℝ)

def FejerProductType := ∀ d : ℕ, ℕ → TorusSpec.Torus 1 d → ℂ

/-- The tensor product with the same Fejér order in each coordinate. -/
def fejerProduct (d N : ℕ) (x : TorusSpec.Torus 1 d) : ℂ :=
  ∏ j, fejerKernel N (x j)

def FejerKernelNonnegative : Prop :=
  ∀ (N : ℕ) (t : AddCircle (1 : ℝ)),
    (fejerKernel N t).im = 0 ∧ 0 ≤ (fejerKernel N t).re

def FejerKernelMass : Prop :=
  ∀ N : ℕ, (∫ t, fejerKernel N t ∂AddCircle.haarAddCircle) = 1

def FejerKernelPolynomial : Prop :=
  ∀ N : ℕ, ∃ K : C(AddCircle (1 : ℝ), ℂ),
    K ∈ P102.Periodic.Expected.complexTrigPolynomials 1 ∧
    ∀ t, K t = fejerKernel N t

def FejerKernelBoundOffNeighborhood : Prop :=
  ∀ U : Set (AddCircle (1 : ℝ)), U ∈ 𝓝 (0 : AddCircle (1 : ℝ)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (t : AddCircle (1 : ℝ)), t ∉ U →
      (fejerKernel N t).re ≤ (N + 1 : ℝ)⁻¹ * C

def FejerProductNonnegative : Prop :=
  ∀ (d N : ℕ) (x : TorusSpec.Torus 1 d),
    (fejerProduct d N x).im = 0 ∧ 0 ≤ (fejerProduct d N x).re

def FejerProductMass : Prop :=
  ∀ d N : ℕ, (∫ x, fejerProduct d N x ∂TorusSpec.haar 1 d) = 1

def FejerProductPolynomial : Prop :=
  ∀ d N : ℕ, ∃ K : C(TorusSpec.Torus 1 d, ℂ),
    K ∈ TorusSpec.trigPolynomials 1 d ∧ ∀ x, K x = fejerProduct d N x

def FejerProductConcentration : Prop :=
  ∀ (d : ℕ) (U : Set (TorusSpec.Torus 1 d)), U ∈ 𝓝 (0 : TorusSpec.Torus 1 d) →
    Tendsto (fun N : ℕ => ∫ x in Uᶜ, (fejerProduct d N x).re ∂TorusSpec.haar 1 d)
      atTop (𝓝 0)

def FejerConvolutionPolynomial : Prop :=
  ∀ (d N : ℕ) (f : TorusSpec.Torus 1 d → ℂ), Integrable f (TorusSpec.haar 1 d) →
    (∀ x, Integrable (fun y => f (x - y) * fejerProduct d N y) (TorusSpec.haar 1 d)) ∧
    ∃ P : C(TorusSpec.Torus 1 d, ℂ), P ∈ TorusSpec.trigPolynomials 1 d ∧
      ∀ x, P x = TorusSpec.convolution 1 d f (fejerProduct d N) x

end AN06.Fourier.FejerKernelSpec
