import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.DirichletSums
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerKernel
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Poisson kernels and Abel and Cesàro means on the circle of period one. -/

noncomputable section

open Filter MeasureTheory

namespace AN06.Fourier.PoissonKernelSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def PoissonKernelType := ℝ → AddCircle (1 : ℝ) → ℝ

/-- The rational kernel, with the cosine descended to the quotient via mode one. -/
def poissonKernel (r : ℝ) (t : AddCircle (1 : ℝ)) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * (fourier (1 : ℤ) t).re + r ^ 2)

def AbelMeanType := ℝ → (AddCircle (1 : ℝ) → ℂ) → AddCircle (1 : ℝ) → ℂ

/-- The symmetric Abel weights use natural exponents, including exponent zero. -/
def abelMean (r : ℝ) (f : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑' k : ℤ, (r ^ k.natAbs : ℂ) * P102.Periodic.Expected.coefficient 1 f k * fourier k x

def PoissonKernelFormula : Prop :=
  ∀ r t : ℝ, poissonKernel r (t : AddCircle (1 : ℝ)) =
    (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2)

def PoissonKernelNonnegative : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ t : AddCircle (1 : ℝ), 0 ≤ poissonKernel r t

def PoissonKernelMass : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    Integrable (poissonKernel r) AddCircle.haarAddCircle ∧
    (∫ t, poissonKernel r t ∂AddCircle.haarAddCircle) = 1

def PoissonKernelSeries : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    (∀ t : AddCircle (1 : ℝ), Summable (fun k : ℤ => ‖(r ^ k.natAbs : ℂ) * fourier k t‖)) ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun t : AddCircle (1 : ℝ) => ∑ k ∈ s, ‖(r ^ k.natAbs : ℂ) * fourier k t‖)
      (fun t => ∑' k : ℤ, ‖(r ^ k.natAbs : ℂ) * fourier k t‖) atTop ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun t : AddCircle (1 : ℝ) => ∑ k ∈ s, (r ^ k.natAbs : ℂ) * fourier k t)
      (fun t => (poissonKernel r t : ℂ)) atTop

def PoissonKernelCoefficient : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ k : ℤ,
    P102.Periodic.Expected.coefficient 1 (fun t => (poissonKernel r t : ℂ)) k =
      (r ^ k.natAbs : ℂ)

def AbelMeanSeries : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ f : AddCircle (1 : ℝ) → ℂ,
    Integrable f AddCircle.haarAddCircle →
    (∀ x : AddCircle (1 : ℝ), Summable (fun k : ℤ =>
      ‖(r ^ k.natAbs : ℂ) * P102.Periodic.Expected.coefficient 1 f k * fourier k x‖)) ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun x : AddCircle (1 : ℝ) =>
        ∑ k ∈ s, ‖(r ^ k.natAbs : ℂ) * P102.Periodic.Expected.coefficient 1 f k * fourier k x‖)
      (fun x => ∑' k : ℤ, ‖(r ^ k.natAbs : ℂ) * P102.Periodic.Expected.coefficient 1 f k * fourier k x‖)
      atTop ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun x : AddCircle (1 : ℝ) =>
        ∑ k ∈ s, (r ^ k.natAbs : ℂ) * P102.Periodic.Expected.coefficient 1 f k * fourier k x)
      (abelMean r f) atTop

def AbelMeanEqConvolution : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ f : AddCircle (1 : ℝ) → ℂ,
    Integrable f AddCircle.haarAddCircle → ∀ x : AddCircle (1 : ℝ),
      Integrable (fun t => f (x - t) * (poissonKernel r t : ℂ)) AddCircle.haarAddCircle ∧
      abelMean r f x = P102.Periodic.Expected.convolution 1 f (fun t => (poissonKernel r t : ℂ)) x

def FejerCesaroEqConvolution : Prop :=
  ∀ f : AddCircle (1 : ℝ) → ℂ, Integrable f AddCircle.haarAddCircle →
    ∀ (N : ℕ) (x : AddCircle (1 : ℝ)),
      Integrable (fun t => f (x - t) * FejerKernelSpec.fejerKernel N t) AddCircle.haarAddCircle ∧
      (N + 1 : ℂ)⁻¹ * (∑ j ∈ Finset.range (N + 1), DirichletSumsSpec.partialSum j f x) =
        P102.Periodic.Expected.convolution 1 f (FejerKernelSpec.fejerKernel N) x

end AN06.Fourier.PoissonKernelSpec
