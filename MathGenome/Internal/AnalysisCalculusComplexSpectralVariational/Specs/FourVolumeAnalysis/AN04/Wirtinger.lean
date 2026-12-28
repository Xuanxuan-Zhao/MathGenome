import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace FourVolumeAnalysis.AN04

/-- Classical ∂ at points of real differentiability. -/
def wirtinger (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Classical ∂̄ at points of real differentiability. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

/-- The area kernel, with the representative taking value zero at the origin. -/
def cauchyKernel (z : ℂ) : ℂ := 1 / ((Real.pi : ℂ) * z)

/-- Complex smooth tests on an open set, represented by their zero extensions. -/
def IsPlaneTest (U : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- Bilinear pairing for locally integrable fields on U and tests in U.
The measure is ordinary area (Complex.volume_preserving_equiv_real_prod). -/
def planePairing (U : Set ℂ) (f φ : ℂ → ℂ) : ℂ :=
  ∫ z in U, f z * φ z ∂volume

/-- Distributional differentiation for a constant coefficient first derivative D,
in particular wirtinger or dbar. T is represented by its action on tests. -/
def testDerivative (D : (ℂ → ℂ) → ℂ → ℂ) (T : (ℂ → ℂ) → ℂ) (φ : ℂ → ℂ) : ℂ :=
  -T (D φ)

/-- Equality of two actions on all tests in the open set U. -/
def EqOnPlaneTests (U : Set ℂ) (S T : (ℂ → ℂ) → ℂ) : Prop :=
  IsOpen U ∧ ∀ φ, IsPlaneTest U φ → S φ = T φ

namespace Expected

def wirtingerType := (ℂ → ℂ) → ℂ → ℂ
def dbarType := (ℂ → ℂ) → ℂ → ℂ
def cauchyKernelType := ℂ → ℂ
def IsPlaneTestType := Set ℂ → (ℂ → ℂ) → Prop
def planePairingType := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → ℂ
def testDerivativeType := ((ℂ → ℂ) → ℂ → ℂ) → ((ℂ → ℂ) → ℂ) → (ℂ → ℂ) → ℂ
def EqOnPlaneTestsType := Set ℂ → ((ℂ → ℂ) → ℂ) → ((ℂ → ℂ) → ℂ) → Prop

end Expected
end FourVolumeAnalysis.AN04
