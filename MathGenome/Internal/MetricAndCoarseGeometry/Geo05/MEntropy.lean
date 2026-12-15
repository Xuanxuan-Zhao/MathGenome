import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy

open MeasureTheory

namespace Geo05

universe u

variable {X : Type u} [MeasurableSpace X]

@[inherit_doc Specs.Geo05.entropyDensity]
noncomputable def entropyDensity (μ m : Measure X) (x : X) : ℝ :=
  Specs.Geo05.entropyDensity μ m x

@[inherit_doc Specs.Geo05.entropySingularPart]
noncomputable def entropySingularPart (μ m : Measure X) : Measure X :=
  Specs.Geo05.entropySingularPart μ m

@[inherit_doc Specs.Geo05.powerEntropy]
noncomputable def powerEntropy (p : ℝ) (μ m : Measure X) : ℝ :=
  Specs.Geo05.powerEntropy p μ m

@[inherit_doc Specs.Geo05.IsEntropyTest]
def IsEntropyTest (h : X → ℝ) : Prop :=
  Specs.Geo05.IsEntropyTest h

@[inherit_doc Specs.Geo05.powerEntropyTest]
noncomputable def powerEntropyTest (p : ℝ) (h : X → ℝ) (μ m : Measure X) : ℝ :=
  Specs.Geo05.powerEntropyTest p h μ m

theorem entropyDensity_measurable (μ m : Measure X) : Measurable (entropyDensity μ m) :=
  ENNReal.measurable_toReal.comp (μ.measurable_rnDeriv m)

theorem entropyDensity_nonneg (μ m : Measure X) (x : X) : 0 ≤ entropyDensity μ m x :=
  ENNReal.toReal_nonneg

end Geo05
