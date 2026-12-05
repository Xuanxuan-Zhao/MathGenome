import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.CircleKernelDomination

/-! Fejér and Poisson recovery on the probability circle, AN-06 Proposition 8.2
and its following norm-recovery remark. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AN06.Fourier.FejerPoissonLebesgueRecoverySpec

open CircleKernelDominationSpec (μ CircleLebesgueValue)

local notation "UnitCircle" => CircleKernelDominationSpec.Circle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def AECircleLebesguePoints : Prop :=
  ∀ (f : UnitCircle → ℂ), Integrable f μ → ∀ᵐ x ∂μ, CircleLebesgueValue f x (f x)

def AbelRadialLebesgueRecovery : Prop :=
  ∀ (f : UnitCircle → ℂ), Integrable f μ → ∀ (x : UnitCircle) (L : ℂ),
    CircleLebesgueValue f x L →
    Tendsto (fun r : ℝ => PoissonKernelSpec.abelMean r f x) (𝓝[<] 1) (𝓝 L)

def AEFejerPoissonRecovery : Prop :=
  ∀ (f : UnitCircle → ℂ), Integrable f μ → ∀ᵐ x ∂μ,
    Tendsto (fun N : ℕ =>
      (N + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (N + 1), DirichletSumsSpec.partialSum j f x)
        atTop (𝓝 (f x)) ∧
    Tendsto (fun r : ℝ => PoissonKernelSpec.abelMean r f x) (𝓝[<] 1) (𝓝 (f x))

/-- Norm convergence for each finite exponent, including the endpoint `p = 1`. -/
def AbelLpRecovery : Prop :=
  ∀ (p : ℝ≥0∞), 1 ≤ p → p < ∞ → ∀ (f : UnitCircle → ℂ), MemLp f p μ →
    (∀ r : ℝ, 0 ≤ r → r < 1 → MemLp (PoissonKernelSpec.abelMean r f) p μ) ∧
    Tendsto (fun r => eLpNorm (fun x => PoissonKernelSpec.abelMean r f x - f x) p μ)
      (𝓝[<] 1) (𝓝 0)

def AbelUniformRecovery : Prop :=
  ∀ (f : UnitCircle → ℂ), Continuous f →
    TendstoUniformly (fun r => PoissonKernelSpec.abelMean r f) f (𝓝[<] 1)

/-- Cesàro and Abel convolution, radial and nontangential convergence at
Lebesgue points, almost-everywhere recovery, and the maximal estimates. -/
def FejerPoissonLebesgueRecovery : Prop :=
  PoissonKernelSpec.FejerCesaroEqConvolution ∧
  PoissonKernelSpec.PoissonKernelFormula ∧
  PoissonKernelSpec.AbelMeanEqConvolution ∧
  CircleKernelDominationSpec.FejerLebesgueRecovery ∧
  AbelRadialLebesgueRecovery ∧
  AEFejerPoissonRecovery ∧
  CircleKernelDominationSpec.CircleSummationMaximalBound ∧
  CircleKernelDominationSpec.AbelNontangentialRecovery ∧
  AbelLpRecovery ∧ AbelUniformRecovery

end AN06.Fourier.FejerPoissonLebesgueRecoverySpec
