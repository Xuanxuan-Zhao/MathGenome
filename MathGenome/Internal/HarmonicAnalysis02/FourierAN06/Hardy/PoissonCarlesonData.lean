import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonCarlesonData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Cubes

/-! Shared Poisson and Carleson quantities for the BMO characterization. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace FourierAN06.Hardy

open AN06.Geometry (Cube)
open Specs.AN06.Fourier (Euclidean)

/-- The boundary weight in the Poisson integrability hypothesis. -/
abbrev poissonWeight {d : ℕ} (x : Euclidean d) : ℝ :=
  Specs.FourierAN06.Hardy.poissonWeight x

/-- Local and weighted absolute integrability of the complex boundary datum. -/
abbrev PoissonWeightedIntegrable {d : ℕ} (b : Euclidean d → ℂ) : Prop :=
  Specs.FourierAN06.Hardy.PoissonWeightedIntegrable b

/-- The real probability kernel for positive heights. -/
abbrev poissonKernel (d : ℕ) (t : ℝ) (z : Euclidean d) : ℝ :=
  Specs.FourierAN06.Hardy.poissonKernel d t z

/-- The Poisson extension of a complex boundary function. -/
abbrev poissonExtension {d : ℕ} (b : Euclidean d → ℂ) (t : ℝ) (x : Euclidean d) : ℂ :=
  Specs.FourierAN06.Hardy.poissonExtension b t x

/-- The Poisson kernel's height derivative multiplied by the height. -/
abbrev poissonHeightDerivativeKernel (d : ℕ) (t : ℝ) (z : Euclidean d) : ℝ :=
  Specs.FourierAN06.Hardy.poissonHeightDerivativeKernel d t z

/-- The squared Euclidean norm of the scaled spatial and height derivatives. -/
abbrev poissonGradientSq {d : ℕ} (b : Euclidean d → ℂ) (t : ℝ) (x : Euclidean d) : ℝ :=
  Specs.FourierAN06.Hardy.poissonGradientSq b t x

/-- The measure `dt/t` on positive heights. -/
abbrev poissonScaleMeasure : Measure ℝ :=
  Specs.FourierAN06.Hardy.poissonScaleMeasure

instance poissonScaleMeasureSigmaFinite : SigmaFinite poissonScaleMeasure := by
  unfold poissonScaleMeasure Specs.FourierAN06.Hardy.poissonScaleMeasure
  infer_instance

/-- Including the upper endpoint of a scale interval leaves the box integral unchanged. -/
theorem poissonScaleMeasure_restrict_Ioo_eq_Ioc (ℓ : ℝ) :
    poissonScaleMeasure.restrict (Ioo 0 ℓ) = poissonScaleMeasure.restrict (Ioc 0 ℓ) := by
  unfold poissonScaleMeasure Specs.FourierAN06.Hardy.poissonScaleMeasure
  exact restrict_Ioo_eq_restrict_Ioc

/-- The extended energy of the Poisson extension on the box of `Q`. -/
abbrev poissonBoxEnergy {d : ℕ} (b : Euclidean d → ℂ) (Q : Cube d) : ℝ≥0∞ :=
  Specs.FourierAN06.Hardy.poissonBoxEnergy b Q

/-- The square of the Carleson quantity, normalized by cube volume. -/
abbrev poissonCarlesonSq {d : ℕ} (b : Euclidean d → ℂ) : ℝ≥0∞ :=
  Specs.FourierAN06.Hardy.poissonCarlesonSq b

/-- The extended Carleson quantity. -/
abbrev poissonCarlesonENorm {d : ℕ} (b : Euclidean d → ℂ) : ℝ≥0∞ :=
  Specs.FourierAN06.Hardy.poissonCarlesonENorm b

end FourierAN06.Hardy
