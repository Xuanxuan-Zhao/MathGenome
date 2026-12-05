import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.HalfSpaceLift
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The boundary data and Poisson box integrals in AN-06, Theorem 14.4. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Specs.FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Geometry (CubeValue cubeSetValue)

def poissonWeightType := {d : ℕ} → Euclidean d → ℝ

/-- The weight `(1 + ‖x‖) ^ (-d-1)` for the boundary datum. -/
def poissonWeight : poissonWeightType :=
  fun {d} x => (1 + ‖x‖) ^ (-((d : ℝ) + 1))

def PoissonWeightedIntegrableType := {d : ℕ} → (Euclidean d → ℂ) → Prop

/-- Local integrability and absolute integrability against the Poisson weight. -/
def PoissonWeightedIntegrable : PoissonWeightedIntegrableType := fun b =>
  LocallyIntegrable b volume ∧ Integrable (fun x => ‖b x‖ * poissonWeight x) volume

def poissonKernelType := (d : ℕ) → ℝ → Euclidean d → ℝ

/-- The normalized real Poisson kernel at positive heights. -/
def poissonKernel : poissonKernelType :=
  P201Specs.Elliptic.HalfSpaceLift.poissonKernel

def poissonExtensionType := {d : ℕ} → (Euclidean d → ℂ) → ℝ → Euclidean d → ℂ

/-- The complex-valued convolution `P_t * b` at height `t`. -/
def poissonExtension : poissonExtensionType := fun {d} b t =>
  Specs.AN06.Convolution.convolution (poissonKernel d t) b

/-- The real kernel `D_t = t ∂ₜ P_t`. -/
def poissonHeightDerivativeKernel : poissonKernelType := fun d t z =>
  t * deriv (fun s => poissonKernel d s z) t

def poissonGradientSqType := {d : ℕ} → (Euclidean d → ℂ) → ℝ → Euclidean d → ℝ

/-- The Euclidean square of the scaled gradient of the extension.
The last term is its height contribution. -/
def poissonGradientSq : poissonGradientSqType := fun {d} b t x =>
  (∑ i : Fin d, ‖t • fderiv ℝ (poissonExtension b t) x (P201Specs.coordinate d i)‖ ^ 2) +
    ‖t • deriv (fun s => poissonExtension b s x) t‖ ^ 2

def poissonScaleMeasureType := Measure ℝ

/-- The scale measure `dt/t` on the positive half-line. -/
def poissonScaleMeasure : poissonScaleMeasureType :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal t⁻¹)

def poissonScaleMeasure_restrict_Ioo_eq_IocType : Prop :=
  ∀ ℓ : ℝ, poissonScaleMeasure.restrict (Ioo 0 ℓ) = poissonScaleMeasure.restrict (Ioc 0 ℓ)

def poissonBoxEnergyType := {d : ℕ} → (Euclidean d → ℂ) → CubeValue d → ℝ≥0∞

/-- The extended integral of the scaled gradient square over the box of a cube. -/
def poissonBoxEnergy : poissonBoxEnergyType := fun b Q =>
  ∫⁻ x in cubeSetValue Q,
    ∫⁻ t in Ioo 0 (Q.2 : ℝ), ENNReal.ofReal (poissonGradientSq b t x) ∂poissonScaleMeasure

def poissonCarlesonType := {d : ℕ} → (Euclidean d → ℂ) → ℝ≥0∞

/-- The supremum of the volume-normalized box energies over all cubes. -/
def poissonCarlesonSq : poissonCarlesonType := fun {d} b =>
  ⨆ Q : CubeValue d, poissonBoxEnergy b Q / volume (cubeSetValue Q)

/-- The square root of the Carleson supremum, with infinity allowed. -/
def poissonCarlesonENorm : poissonCarlesonType := fun b =>
  poissonCarlesonSq b ^ (1 / 2 : ℝ)

end Specs.FourierAN06.Hardy
