import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.LostBit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingLostBit

open MeasureTheory ProbabilityTheory Set

namespace ShiftLimits.Coding.LostBit

open OrdinaryV89 OrdinaryV89.CodingLostBitSpec OrdinaryV89.CodingModelSpec
open Specs.OrdinaryV89.ApSampling (fairBit)

theorem productPrefix : LostBitSpec.productPrefixStatement :=
  OrdinaryV89.CodingLostBit.productPrefix

theorem rawPrefix : LostBitSpec.rawPrefixStatement :=
  OrdinaryV89.CodingLostBit.rawPrefix

theorem rawDilation : LostBitSpec.rawDilationStatement :=
  OrdinaryV89.CodingLostBit.rawDilation

theorem prefixDilation : LostBitSpec.prefixDilationStatement :=
  OrdinaryV89.CodingLostBit.prefixDilation

private theorem measurable_firstBit : Measurable firstBit :=
  (measurable_pi_apply 0).comp measurable_snd

theorem firstBitInvariant : LostBitSpec.firstBitInvariantStatement := by
  intro P hS B hB
  refine ⟨(measurable_firstBit hB).nullMeasurableSet, ?_⟩
  rw [hS]
  exact Filter.EventuallyEq.rfl

theorem firstBitFair : LostBitSpec.firstBitFairStatement := by
  intro t
  have : IsProbabilityMeasure fairBit := by
    unfold fairBit
    infer_instance
  have : IsProbabilityMeasure bitLaw := by
    unfold bitLaw
    infer_instance
  let coordinates : Sample → (ℝ × ProfiniteInt) × Bits :=
    fun x => ((time x, residue x), x.2)
  have hmeas : Measurable coordinates :=
    (((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).comp
      measurable_fst).prodMk measurable_snd
  change (prefixLaw t).map ((fun w : Bits => w 0) ∘ Prod.snd ∘ coordinates) = _
  rw [← Measure.map_map (measurable_pi_apply 0) (measurable_snd.comp hmeas),
    ← Measure.map_map measurable_snd hmeas]
  have hprod : (prefixLaw t).map coordinates =
      ((uniformPrefix t).prod ProfiniteInt.haar).prod bitLaw := productPrefix t
  rw [hprod, Measure.map_snd_prod]
  have hmass : ((uniformPrefix t).prod ProfiniteInt.haar) univ = 1 := by
    obtain ⟨P, _, _, hM, _⟩ := OrdinaryV89.CodingLostBit.model
    have := P.probability t
    have h : ((prefixLaw t).map coordinates) univ = 1 := by
      rw [← hM, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]
    rw [hprod, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := bitLaw), mul_one] at h
    exact h
  rw [hmass, one_smul, bitLaw, Measure.infinitePi_map_eval]

theorem lostBit : LostBitSpec.lostBitStatement :=
  OrdinaryV89.CodingLostBit.lostBit

theorem noRecovery : LostBitSpec.noRecoveryStatement := by
  intro a ha t
  rintro ⟨g, hg, heq⟩
  obtain ⟨P, _, _, _, _, hD, _⟩ := OrdinaryV89.CodingLostBit.model
  have hmeas : Measurable (dilate a) := by
    rw [← hD]
    exact P.measurable_D a
  exact OrdinaryV89.CodingLostBit.noRecovery a ha t
    ⟨hg.mk g, hg.measurable_mk, heq.trans (ae_eq_comp hmeas.aemeasurable hg.ae_eq_mk)⟩

theorem noInverse : LostBitSpec.noInverseStatement :=
  OrdinaryV89.CodingLostBit.noInverse

theorem model : LostBitSpec.modelStatement := by
  obtain ⟨P, hu, hz, hM, hS, hD, hphase⟩ := OrdinaryV89.CodingLostBit.model
  refine ⟨P, hu, hz, hM, hS, hD, hphase, ?_, firstBitInvariant P hS, noInverse P hM hD⟩
  intro a t
  rw [hD, hM, hphase a]
  exact prefixDilation a t

end ShiftLimits.Coding.LostBit
