import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerKernel
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TorusNormalization

/-! Fejér recovery for normalized Haar measure on the product torus. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AN06.Fourier.FejerRecoverySpec

open TorusSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def PeriodFejerProductType :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], ℕ → Torus T d → ℂ

/-- The product kernel pulled back along the coordinatewise division by the period. -/
def periodFejerProduct (T : ℝ) (d : ℕ) [Fact (0 < T)] (N : ℕ) : Torus T d → ℂ :=
  FejerKernelSpec.fejerProduct d N ∘ TorusNormalizationSpec.rescale T 1 d

def FejerUniform : Prop :=
  ∀ (d : ℕ) (f : C(Torus 1 d, ℂ)),
    TendstoUniformly (fun N => convolution 1 d f (FejerKernelSpec.fejerProduct d N)) f atTop

def FejerLp : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
    ∀ (f : Torus 1 d → ℂ), MemLp f p (haar 1 d) →
    (∀ N, MemLp (convolution 1 d f (FejerKernelSpec.fejerProduct d N)) p (haar 1 d)) ∧
    Tendsto (fun N => eLpNorm
      (fun x => convolution 1 d f (FejerKernelSpec.fejerProduct d N) x - f x) p (haar 1 d))
      atTop (𝓝 0)

def PeriodFejerMass : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (N : ℕ),
    (∫ x, periodFejerProduct T d N x ∂haar T d) = 1

def PeriodFejerConvolutionPolynomial : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (N : ℕ) (f : Torus T d → ℂ),
    Integrable f (haar T d) →
    (∀ x, Integrable (fun y => f (x - y) * periodFejerProduct T d N y) (haar T d)) ∧
    ∃ P : C(Torus T d, ℂ), P ∈ trigPolynomials T d ∧
      ∀ x, P x = convolution T d f (periodFejerProduct T d N) x

def PeriodFejerUniform : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (f : C(Torus T d, ℂ)),
    TendstoUniformly (fun N => convolution T d f (periodFejerProduct T d N)) f atTop

def PeriodFejerLp : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
    ∀ (f : Torus T d → ℂ), MemLp f p (haar T d) →
    (∀ N, MemLp (convolution T d f (periodFejerProduct T d N)) p (haar T d)) ∧
    Tendsto (fun N => eLpNorm
      (fun x => convolution T d f (periodFejerProduct T d N) x - f x) p (haar T d))
      atTop (𝓝 0)

end AN06.Fourier.FejerRecoverySpec
