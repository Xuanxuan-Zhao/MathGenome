import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Shared representative formulas from AN06-D01-02 and AN06-D02-03.
The measure argument is the Haar measure in each application.
-/

namespace Specs.AN06.Groups.ConvolutionData

open MeasureTheory

universe u

abbrev ConvolutionType :=
  ∀ {G : Type u} [Group G] [MeasurableSpace G], Measure G → (G → ℂ) → (G → ℂ) → G → ℂ

/-- The representative formula using the totalized complex Bochner integral.
The (L^1) results establish integrability of its sections almost everywhere. -/
noncomputable def convolutionValue : ConvolutionType.{u} :=
  fun μ f g x => ∫ y, f y * g (y⁻¹ * x) ∂μ

abbrev InvolutionType :=
  ∀ {G : Type u} [Group G], (G → ℂ) → G → ℂ

/-- Complex conjugation of the value at the inverse. -/
def involutionValue : InvolutionType.{u} :=
  fun f x => star (f x⁻¹)

end Specs.AN06.Groups.ConvolutionData
