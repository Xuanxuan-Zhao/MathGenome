import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicData
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyMaximalInterfaces
import Mathlib.Algebra.BigOperators.Fin

/-! The radial part of AN06-C06-01 on Euclidean Lebesgue measure. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Specs.AN06.Hardy

noncomputable section

open Specs.AN06.Fourier (Euclidean Schwartz)

/-- The coordinate multi-index gives the number of slots occupied by each direction. -/
def coordinateDerivativeType :=
  ∀ {d : ℕ}, (Fin d → ℕ) → (Euclidean d → ℂ) → Euclidean d → ℂ

def coordinateDerivative : coordinateDerivativeType := fun α Φ x =>
  iteratedFDeriv ℝ (∑ j, α j) Φ x
    (fun i => EuclideanSpace.single ((finSigmaFinEquiv (n := α)).symm i).1 1)

/-- The paper's smoothness, nonzero integral, and decay for every multi-index. -/
def isRadialKernelType := ∀ {d : ℕ}, (Euclidean d → ℂ) → Prop

def IsRadialKernel : isRadialKernelType := fun {d} Φ =>
  ContDiff ℝ ∞ Φ ∧ (∫ x, Φ x) ≠ 0 ∧
    ∀ α, ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖coordinateDerivative α Φ x‖ ≤ C / (1 + ‖x‖) ^ (d + 1 + ∑ j, α j)

def isRadialKernelIffType : Prop :=
  ∀ {d : ℕ} (Φ : Euclidean d → ℂ),
    IsRadialKernel Φ ↔ ExpandedFA.PartIV.HardyMaximalSpec.IsFixedKernel Φ

def dilateType := ∀ {d : ℕ}, ℝ → (Euclidean d → ℂ) → Euclidean d → ℂ

def dilate : dilateType := fun {d} t Φ x => (t ^ d)⁻¹ • Φ (t⁻¹ • x)

def convolveType := ∀ {d : ℕ}, (Euclidean d → ℂ) → (Euclidean d → ℂ) → Euclidean d → ℂ

def convolve : convolveType := fun Φ f x => ∫ y, Φ y * f (x - y)

def convolveDilateApplyType : Prop :=
  ∀ {d : ℕ} (Φ f : Euclidean d → ℂ) (t : ℝ) (x : Euclidean d),
    convolve (dilate t Φ) f x = ∫ y, ((t ^ d)⁻¹ • Φ (t⁻¹ • (x - y))) * f y

def radialType :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → (Euclidean d → ℂ) → Euclidean d → ℝ≥0∞

/-- Pointwise supremum over all positive real scales. -/
def radial : radialType := fun Φ f x =>
  ⨆ t : {t : ℝ // 0 < t}, ENNReal.ofReal ‖convolve (dilate t.val Φ) f x‖

def radialCongrAeType : Prop :=
  ∀ {d : ℕ} (Φ : Euclidean d → ℂ) {f g : Euclidean d → ℂ},
    f =ᵐ[volume] g → radial Φ f = radial Φ g

def continuousScaleConvolutionType : Prop :=
  ∀ {d : ℕ} (Φ f : Euclidean d → ℂ), IsRadialKernel Φ → Integrable f →
    ∀ x, ContinuousOn (fun t : ℝ => convolve (dilate t Φ) f x) (Set.Ioi 0)

def radialEqRatSupType : Prop :=
  ∀ {d : ℕ} (Φ f : Euclidean d → ℂ), IsRadialKernel Φ → Integrable f →
    ∀ x, radial Φ f x =
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖convolve (dilate (q.val : ℝ) Φ) f x‖

def measurableRadialType : Prop :=
  ∀ {d : ℕ} (Φ f : Euclidean d → ℂ), IsRadialKernel Φ → Integrable f →
    Measurable (radial Φ f)

/-- The one constant is uniform over the entire input L¹ space. -/
def KernelCharacterization {d : ℕ} (Φ : Euclidean d → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : L1 d,
    let M := ∫⁻ x, radial Φ (f : Euclidean d → ℂ) x
    ((∃ h : H1 d, embedding d h = f) ↔ M < ⊤) ∧
      ∀ h : H1 d, embedding d h = f → C⁻¹ * ‖h‖ ≤ M.toReal ∧ M.toReal ≤ C * ‖h‖

def radialCharacterizationType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ Φ : Euclidean d → ℂ, IsRadialKernel Φ → KernelCharacterization Φ

def schwartzRadialCharacterizationType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ Φ : Schwartz d, (∫ x, Φ x) ≠ 0 →
    IsRadialKernel (Φ : Euclidean d → ℂ) ∧ KernelCharacterization (Φ : Euclidean d → ℂ)

def heatKernelType := (d : ℕ) → Euclidean d → ℂ

/-- The integral-one Gaussian at heat time one. -/
def heatKernel : heatKernelType := fun d x =>
  (4 * Real.pi) ^ (-(d : ℝ) / 2) • (Real.exp (-(1 / 4) * ‖x‖ ^ 2) : ℂ)

def poissonProfileType := (d : ℕ) → Euclidean d → ℝ

def poissonProfile : poissonProfileType := fun d x =>
  (1 + ‖x‖ ^ 2) ^ (-((d : ℝ) + 1) / 2)

def poissonConstantType := ℕ → ℝ

def poissonConstant : poissonConstantType := fun d => (∫ x, poissonProfile d x)⁻¹

def poissonKernelType := (d : ℕ) → Euclidean d → ℂ

def poissonKernel : poissonKernelType := fun d x => (poissonConstant d * poissonProfile d x : ℝ)

def heatKernelExampleType : Prop :=
  ∀ {d : ℕ}, 0 < d → (∫ x, heatKernel d x) = 1 ∧
    IsRadialKernel (heatKernel d) ∧ KernelCharacterization (heatKernel d)

def poissonKernelExampleType : Prop :=
  ∀ {d : ℕ}, 0 < d → 0 < poissonConstant d ∧ (∫ x, poissonKernel d x) = 1 ∧
    IsRadialKernel (poissonKernel d) ∧ KernelCharacterization (poissonKernel d)

end

end Specs.AN06.Hardy
