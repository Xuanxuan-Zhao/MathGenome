import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Dispersion
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDispersion
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal

namespace ShiftLimits.Coding

open OrdinaryV89
open CodingModelSpec CodingDrawsSpec CodingPosteriorSpec CodingDispersionSpec

open private sampleLaw_density
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPosterior
open private joint_probability measurable_good
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDispersion

/-- The conditional law of the hidden divisor and its uniform dispersion. -/
theorem dispersion : Specs.ShiftLimits.Coding.Dispersion.dispersionStatement := by
  obtain ⟨c, hc, hdispersion⟩ := CodingDispersion.dispersion
  refine ⟨c, hc, ?_⟩
  intro D C hD hC ε hε
  filter_upwards [hdispersion D C hD hC ε hε, CodingBins.separatedPrimes C D hD hC ∅,
    CodingBins.validDraws C D hD hC] with H htail hseparated hdraws
  intro Ω _ P b hb
  let Q := P.toPrefixData
  let μ := sampleLaw Q H b
  have hnonempty := hdraws.2.2.1
  have hdisjoint := hseparated.1
  have hprobability : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2
      (joint_probability Q H b hnonempty)
  obtain ⟨hposterior, htotal, hrectangle⟩ :=
    CodingPosterior.posterior P H C b hb hdisjoint hnonempty
  obtain ⟨hread, hindep⟩ := CodingDispersion.information P H C b hb hdisjoint hnonempty c
  refine ⟨hprobability, hposterior, htotal, ?_, measurable_good Q H b c, htail P b hb, hread,
    CodingDispersion.hitInformation Q H b c, hindep⟩
  intro s hs d
  have hμref : μ ≪ Q.reference := by
    change sampleLaw Q H b ≪ Q.reference
    rw [sampleLaw_density P hb hdisjoint]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_restrict.trans
        (Measure.smul_absolutelyContinuous.trans (CodingRaw.nullEquivalence Q).1))
  have hs' : toMeasurable Q.reference s =ᵐ[μ] s :=
    hs.toMeasurable_ae_eq.filter_mono hμref.ae_le
  have hpre : ∀ᵐ t ∂joint Q H b, t.1 ∈ toMeasurable Q.reference s ↔ t.1 ∈ s :=
    (ae_of_ae_map measurable_fst.aemeasurable hs').mono fun _ ht => Iff.of_eq ht
  have hrect : (toMeasurable Q.reference s ×ˢ {d}) =ᵐ[joint Q H b] s ×ˢ {d} := by
    filter_upwards [hpre] with t ht
    simp [ht]
  rw [← measure_congr hrect, ← Measure.restrict_congr_set hs']
  exact hrectangle _ (measurableSet_toMeasurable _ _) d

end ShiftLimits.Coding
