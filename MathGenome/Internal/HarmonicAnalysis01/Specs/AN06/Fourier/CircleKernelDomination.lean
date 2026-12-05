import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.PoissonKernel
import Mathlib.MeasureTheory.Group.AddCircle

/-! Centered maximal estimates and Lebesgue-point recovery on the period-one circle. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace AN06.Fourier.CircleKernelDominationSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Circle := AddCircle (1 : ℝ)
abbrev μ : Measure Circle := AddCircle.haarAddCircle

def CircleMaximalType := (Circle → ℂ) → Circle → ℝ≥0∞

/-- The centered Hardy–Littlewood maximal function for Haar probability.
Balls of radius greater than one half are the whole circle. -/
def circleMaximal (f : Circle → ℂ) (x : Circle) : ℝ≥0∞ :=
  ⨆ ρ : {ρ : ℝ // 0 < ρ},
    (∫⁻ y in closedBall x ρ.1, ENNReal.ofReal ‖f y‖ ∂μ) / μ (closedBall x ρ.1)

def CircleLebesgueValueType := (Circle → ℂ) → Circle → ℂ → Prop

/-- The centered averages of the absolute error tend to zero at the indicated value. -/
def CircleLebesgueValue (f : Circle → ℂ) (x : Circle) (L : ℂ) : Prop :=
  Tendsto (fun ρ : ℝ =>
    (∫ y in closedBall x ρ, ‖f y - L‖ ∂μ) / μ.real (closedBall x ρ)) (𝓝[>] 0) (𝓝 0)

def CircleKernelEnvelopeType := ℝ → ℝ → (Circle → ℝ) → Prop

def CircleKernelEnvelope (C s : ℝ) (K : Circle → ℝ) : Prop :=
  ∀ u, 0 ≤ K u ∧ K u ≤ C * s / (s + dist u 0) ^ 2

def FejerKernelEnvelope : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    CircleKernelEnvelope C (N + 1 : ℝ)⁻¹ (fun u => (FejerKernelSpec.fejerKernel N u).re)

def PoissonKernelEnvelope : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
    CircleKernelEnvelope C (1 - r) (PoissonKernelSpec.poissonKernel r)

def PoissonKernelShiftedEnvelope : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ h : Circle, dist h 0 ≤ A * (1 - r) →
      CircleKernelEnvelope C (1 - r) (fun u => PoissonKernelSpec.poissonKernel r (u - h))

/-- Domination even without assuming that the kernel has mass one. -/
def CircleKernelMaximalBound : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (C s : ℝ), 0 ≤ C → 0 < s →
    ∀ K : Circle → ℝ, Integrable K μ → CircleKernelEnvelope C s K →
    ∀ f : Circle → ℂ, Integrable f μ → ∀ x : Circle,
      ENNReal.ofReal ‖P102.Periodic.Expected.convolution 1 f (fun u => (K u : ℂ)) x‖ ≤
        ENNReal.ofReal (B * C) * circleMaximal f x

/-- At a Lebesgue value the error tends to zero uniformly over all mass-one
kernels with the prescribed envelope and scale. -/
def CircleKernelLebesgueRecovery : Prop :=
  ∀ (C : ℝ), 0 ≤ C → ∀ (f : Circle → ℂ), Integrable f μ →
  ∀ (x : Circle) (L : ℂ), CircleLebesgueValue f x L →
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (s : ℝ), 0 < s → s < δ → ∀ K : Circle → ℝ,
      Integrable K μ → (∫ u, K u ∂μ) = 1 → CircleKernelEnvelope C s K →
      ‖P102.Periodic.Expected.convolution 1 f (fun u => (K u : ℂ)) x - L‖ < ε

def CircleSummationMaximalBound : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (f : Circle → ℂ), Integrable f μ → ∀ x : Circle,
    (⨆ N : ℕ, ENNReal.ofReal
      ‖(N + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (N + 1), DirichletSumsSpec.partialSum j f x‖) ≤
      ENNReal.ofReal B * circleMaximal f x ∧
    (⨆ r : {r : ℝ // 0 ≤ r ∧ r < 1}, ENNReal.ofReal ‖PoissonKernelSpec.abelMean r.1 f x‖) ≤
      ENNReal.ofReal B * circleMaximal f x

def FejerLebesgueRecovery : Prop :=
  ∀ (f : Circle → ℂ), Integrable f μ → ∀ (x : Circle) (L : ℂ), CircleLebesgueValue f x L →
    Tendsto (fun N : ℕ =>
      (N + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (N + 1), DirichletSumsSpec.partialSum j f x)
      atTop (𝓝 L)

def AbelNontangentialRecovery : Prop :=
  ∀ (A : ℝ), 0 < A → ∀ (f : Circle → ℂ), Integrable f μ →
  ∀ (x : Circle) (L : ℂ), CircleLebesgueValue f x L →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[<] 1,
    ∀ h : Circle, dist h 0 ≤ A * (1 - r) → ‖PoissonKernelSpec.abelMean r f (x + h) - L‖ < ε

end AN06.Fourier.CircleKernelDominationSpec
