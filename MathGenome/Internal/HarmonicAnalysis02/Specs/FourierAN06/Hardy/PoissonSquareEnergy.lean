import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonCarlesonData

/-! Positive-height kernel estimates, differentiation, and (L^2) energy for the Poisson extension. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Specs.FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Convolution (convolution)

/-- The spatial counterpart of the scaled height derivative kernel. -/
def poissonSpatialDerivativeKernelType := (d : ℕ) → Fin d → ℝ → Euclidean d → ℝ

def poissonSpatialDerivativeKernel : poissonSpatialDerivativeKernelType :=
  fun d i t z => t * fderiv ℝ (poissonKernel d t) z (P201Specs.coordinate d i)

def poissonKernelMassAndFourierStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {t : ℝ}, 0 < t →
    Integrable (poissonKernel d t) volume ∧
    (∫ z, poissonKernel d t z) = 1 ∧
    (∀ z, 0 < poissonKernel d t z) ∧
    ∀ ξ, P201Specs.fourierIntegral (fun z => (poissonKernel d t z : ℂ)) ξ =
      (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ)

/-- The norm of a real-valued spatial derivative is the Euclidean gradient norm.
The height and spatial terms are combined in the Euclidean norm. -/
def poissonKernelGradientBoundsStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {t : ℝ}, 0 < t → ∀ z : Euclidean d,
      Real.sqrt (‖t • fderiv ℝ (poissonKernel d t) z‖ ^ 2 +
        ‖poissonHeightDerivativeKernel d t z‖ ^ 2) ≤ C * t / (t + ‖z‖) ^ (d + 1) ∧
      ‖fderiv ℝ (poissonHeightDerivativeKernel d t) z‖ ≤ C * t / (t + ‖z‖) ^ (d + 2)

/-- The fixed weight dominates untranslated kernels and kernels with bounded
spatial translations, uniformly on each compact positive scale interval. -/
def poissonKernelCompactDominationStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {a A R : ℝ}, 0 < a → a ≤ A → 0 ≤ R →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, t ∈ Icc a A →
      ∀ {x : Euclidean d}, ‖x‖ ≤ R → ∀ y : Euclidean d,
        ‖poissonKernel d t (x-y)‖ ≤ C * poissonWeight y ∧
        ‖fderiv ℝ (poissonKernel d t) (x-y)‖ ≤ C * poissonWeight y ∧
        ‖deriv (fun s => poissonKernel d s (x-y)) t‖ ≤ C * poissonWeight y

def poissonExtensionDerivativesStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {b : Euclidean d → ℂ}, PoissonWeightedIntegrable b →
    ∀ {t : ℝ}, 0 < t → ∀ x : Euclidean d,
      Integrable (fun z => poissonKernel d t z • b (x-z)) volume ∧
      DifferentiableAt ℝ (poissonExtension b t) x ∧
      (∀ i : Fin d,
        Integrable (fun z => poissonSpatialDerivativeKernel d i t z • b (x-z)) volume ∧
        t • fderiv ℝ (poissonExtension b t) x (P201Specs.coordinate d i) =
          convolution (poissonSpatialDerivativeKernel d i t) b x) ∧
      Integrable (fun z => poissonHeightDerivativeKernel d t z • b (x-z)) volume ∧
      DifferentiableAt ℝ (fun s => poissonExtension b s x) t ∧
      t • deriv (fun s => poissonExtension b s x) t =
        convolution (poissonHeightDerivativeKernel d t) b x

def poissonDerivativeMultipliersStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {t : ℝ}, 0 < t →
    (∀ i : Fin d, Integrable (poissonSpatialDerivativeKernel d i t) volume ∧
      ∀ ξ : Euclidean d,
        P201Specs.fourierIntegral (fun z => (poissonSpatialDerivativeKernel d i t z : ℂ)) ξ =
          ((2 * Real.pi * t * ξ i : ℝ) : ℂ) * Complex.I *
            (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ)) ∧
    Integrable (poissonHeightDerivativeKernel d t) volume ∧
    ∀ ξ : Euclidean d,
      P201Specs.fourierIntegral (fun z => (poissonHeightDerivativeKernel d t z : ℂ)) ξ =
        ((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * (Real.exp (-2 * Real.pi * t * ‖ξ‖) : ℂ)

/-- Full gradient energy, using (dt/t) and the ordinary (L^2) norm. -/
def poissonSquareEnergyStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {v : Euclidean d → ℂ}, MemLp v 2 volume →
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal (poissonGradientSq v t x) ∂volume ∂poissonScaleMeasure) ≤
        ENNReal.ofReal C * (eLpNorm v 2 volume) ^ 2

end Specs.FourierAN06.Hardy
