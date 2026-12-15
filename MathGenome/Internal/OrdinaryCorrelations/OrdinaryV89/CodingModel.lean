import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingModel

open CodingModelSpec

noncomputable section

abbrev PrefixData : prefixDataType := CodingModelSpec.PrefixData
abbrev PrefixModel : prefixModelType := CodingModelSpec.PrefixModel

abbrev reference : referenceType := CodingModelSpec.PrefixData.reference
abbrev phase : phaseType := CodingModelSpec.PrefixData.phase
abbrev completedSpace : completedSpaceType := CodingModelSpec.PrefixData.completedSpace
abbrev invariant : invariantType := CodingModelSpec.PrefixData.invariant
abbrev lowPrimeInformation : lowPrimeInformationType := CodingModelSpec.PrefixData.lowPrimeInformation
abbrev Readable : readableType := CodingModelSpec.PrefixData.Readable
abbrev expectation : expectationType := CodingModelSpec.PrefixData.expectation

theorem standardBorel : standardBorelStatement := by
  intro Ω mΩ P
  obtain ⟨B⟩ := P.borelPresentation
  let := B.metric
  let := B.compact
  let : MeasurableSpace B.ambient := borel B.ambient
  have : BorelSpace B.ambient := ⟨rfl⟩
  obtain ⟨τ, hBorel, hPolish⟩ := B.carrier_borel.standardBorel.polish
  let e := B.equiv
  refine ⟨⟨τ.induced (e : Ω → B.carrier), ?_, ?_⟩⟩
  · refine @BorelSpace.mk Ω (τ.induced (e : Ω → B.carrier)) mΩ ?_
    rw [borel_comap, ← hBorel.measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm
  · exact @Equiv.polishSpace_induced Ω B.carrier τ hPolish e.toEquiv

theorem measurable_phase : phaseMeasurableStatement := by
  intro Ω mΩ P a
  let : NeZero a.val := ⟨Nat.ne_of_gt a.property⟩
  exact ((ProfiniteInt.continuous_residue a.val).measurable.comp P.measurable_z)
    (measurableSet_singleton (0 : ZMod a.val))

theorem reference_probability : referenceProbabilityStatement := by
  intro Ω mΩ P
  refine ⟨?_⟩
  unfold CodingModelSpec.PrefixData.reference
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, (P.probability _).measure_univ, mul_one]
  simpa only [neg_sub_left, ENNReal.zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add,
    zpow_natCast, ENNReal.inv_pow, add_comm 1] using ENNReal.tsum_two_zpow_neg_add_one

theorem prefix_absolutelyContinuous : prefixAbsolutelyContinuousStatement := by
  intro Ω mΩ P t
  obtain ⟨j, hj⟩ := exists_nat_gt t.val
  let T : Cutoff := ⟨(j.succ : ℕ), Nat.cast_pos.mpr (Nat.succ_pos j)⟩
  have hlt : t.val < T.val := hj.trans (Nat.cast_lt.mpr (Nat.lt_succ_self j))
  have hterm : ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) • P.M T ≤ P.reference :=
    Measure.le_sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) •
      P.M ⟨(n.succ : ℕ), Nat.cast_pos.mpr (Nat.succ_pos n)⟩) j
  have hweight : ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) ≠ 0 := by simp
  have hT : P.M T ≪ P.reference :=
    (Measure.absolutelyContinuous_smul hweight).trans hterm.absolutelyContinuous
  rw [P.consistency t T hlt, ProbabilityTheory.cond]
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.restrict_le_self.absolutelyContinuous.trans hT)

theorem information_le_completed : informationLeCompletedStatement := by
  intro Ω mΩ P R
  refine sup_le (fun _ hs => hs.1) (iSup_le fun p => ?_)
  exact (MeasurableSpace.comap_le_iff_le_map.mpr
    (fun s hs => ((measurable_pi_apply (p.val : Nat.Primes)).comp P.measurable_z hs).nullMeasurableSet))

theorem borel_version : borelVersionStatement := by
  intro Ω mΩ P β mβ hβ f m hm hf
  have hf' : @NullMeasurable Ω β mΩ mβ f (@CodingModelSpec.PrefixData.reference Ω mΩ P) := by
    intro s hs
    obtain ⟨r, hr, heq⟩ := hf hs
    exact (@NullMeasurableSet.congr Ω mΩ _ r _ (hm r hr) heq.symm)
  exact hf'.aemeasurable

end
end OrdinaryV89.CodingModel
