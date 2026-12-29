import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace A056.OT.OTEntropy

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

abbrev entropyDensity (μ : ProbabilityMeasure X) (m : Measure X) :=
  A056.OT.entropyDensity μ m

abbrev entropyAgainst (μ : ProbabilityMeasure X) (m : Measure X) :=
  A056.OT.entropyAgainst μ m

abbrev relativeEntropy (μ m : ProbabilityMeasure X) := A056.OT.relativeEntropy μ m

abbrev entropy (μ : ProbabilityMeasure (E d)) := A056.OT.entropy μ

abbrev potentialIntegral (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) :=
  A056.OT.potentialIntegral V μ

abbrev freeEnergy (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) :=
  A056.OT.freeEnergy V μ

abbrev gaussianMass := A056.OT.gaussianMass

abbrev secondMoment (μ : ProbabilityMeasure (E d)) := A056.OT.secondMoment μ

theorem densityLaw : EntropySpec.densityLaw := by
  intro X _ μ m _ h
  refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _ h)
  filter_upwards [(μ : Measure X).rnDeriv_lt_top m] with x hx
  exact ENNReal.ofReal_toReal hx.ne

theorem zeroLogZero : EntropySpec.zeroLogZero := zero_mul _

end A056.OT.OTEntropy
