import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropyDefs

open Filter MeasureTheory

namespace OrdinaryV89.CodingCode

open CodingCodeSpec
open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable word)

noncomputable section

abbrev Block := @CodingCodeSpec.Block
abbrev blockWeight : blockWeightType := @CodingCodeSpec.blockWeight
abbrev cutoffMass : blockRealType := @CodingCodeSpec.cutoffMass
abbrev messageEntropy : blockRealType := @CodingCodeSpec.messageEntropy
abbrev error : errorType := @CodingCodeSpec.error
abbrev absoluteError : absoluteErrorType := @CodingCodeSpec.absoluteError
abbrev entropySaving : entropySavingType := @CodingCodeSpec.entropySaving
abbrev asymptoticData : asymptoticDataType := @CodingCodeSpec.asymptoticData
abbrev squaredCode : codeType := @CodingCodeSpec.squaredCode
abbrev absoluteCode : codeType := @CodingCodeSpec.absoluteCode

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

theorem information_le_prefixCompletion (t : CodingModelSpec.Cutoff) (R : ℝ) :
    P.toPrefixData.lowPrimeInformation R ≤
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M t))) :=
  (CodingModel.information_le_completed P.toPrefixData R).trans fun _ ⟨s, hs, heq⟩ =>
    ⟨s, hs, (CodingModel.prefix_absolutelyContinuous P.toPrefixData t).ae_le heq⟩

theorem message_measurable_completion (D : Block P N) :
    @Measurable Ω (Fin D.alphabetSize)
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M D.T)))) _ D.C :=
  fun _ hs => (D.measurable_C hs).mono_ac
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData D.T)

theorem word_nullMeasurable (D : Block P N) : NullMeasurable D.B (P.M D.T) := by
  have hjoin : P.toPrefixData.lowPrimeInformation ((N : ℕ) : ℝ) ⊔
      MeasurableSpace.comap D.C inferInstance ≤
        inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M D.T))) :=
    sup_le (information_le_prefixCompletion D.T _)
      (measurable_iff_comap_le.mp (message_measurable_completion D))
  intro s hs
  obtain ⟨t, ht, hst⟩ := D.readable_B hs
  exact NullMeasurableSet.congr (hjoin t ht) hst.symm

open scoped ENNReal in
theorem message_entropy_finite (D : Block P N) :
    conditionalEntropy (P.M D.T).completion
      (P.toPrefixData.lowPrimeInformation ((N : ℕ) : ℝ)) D.C ≠ ⊤ := by
  let : IsProbabilityMeasure (P.M D.T).completion :=
    ⟨(P.probability D.T).measure_univ⟩
  exact conditionalEntropy_ne_top_of_finite (P.M D.T).completion _ D.C

theorem weight_nonneg (D : Block P N) (z : ProfiniteInt) :
    0 ≤ blockWeight D z := by
  classical
  unfold blockWeight CodingCodeSpec.blockWeight CodingWeightSpec.weight
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (D.law.nonneg a)) (D.w₀.bounds _).1
  · exact le_rfl

theorem integrable_weighted_letter_error (D : Block P N) (O : Observable P)
    (r : ℕ) (i : Fin (N : ℕ)) :
    Integrable (fun x =>
      blockWeight D (P.z x + (i.val : ProfiniteInt)) *
        |word O (N : ℕ) x i - D.B x i| ^ r) (P.M D.T) := by
  let : IsProbabilityMeasure (P.M D.T) := P.probability D.T
  have hW : Measurable (fun x => blockWeight D (P.z x + (i.val : ProfiniteInt))) :=
    (CodingWeight.measurable_weight D.law D.w₀).comp
      (P.measurable_z.add measurable_const)
  have hV : AEMeasurable (fun x => word O (N : ℕ) x i) (P.M D.T) :=
    ((measurable_pi_apply i).comp_aemeasurable
      (CodingObservable.word_properties O (N : ℕ)).1.aemeasurable).mono_ac
        (CodingModel.prefix_absolutelyContinuous P.toPrefixData D.T)
  have hB : AEMeasurable (fun x => D.B x i) (P.M D.T) :=
    (measurable_pi_apply i).comp_aemeasurable (word_nullMeasurable D).aemeasurable
  refine Integrable.of_bound
    (hW.aemeasurable.mul (((continuous_abs.measurable.comp_aemeasurable (hV.sub hB))).pow_const r)).aestronglyMeasurable
    (D.M * 2 ^ r) (ae_of_all _ fun x => ?_)
  have herr : |word O (N : ℕ) x i - D.B x i| ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith [(CodingObservable.word_properties O (N : ℕ)).2.2 x i, D.bounded_B x i])
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (weight_nonneg D _) (pow_nonneg (abs_nonneg _) _))]
  exact mul_le_mul (D.weight_le _) (pow_le_pow_left₀ (abs_nonneg _) herr _)
    (pow_nonneg (abs_nonneg _) _) (zero_le_one.trans D.M_ge_one)

theorem integrable_error (D : Block P N) (O : Observable P) (r : ℕ) :
    Integrable (fun x =>
      (∑ i : Fin (N : ℕ),
        blockWeight D (P.z x + (i.val : ProfiniteInt)) *
          |word O (N : ℕ) x i - D.B x i| ^ r) / ((N : ℕ) : ℝ)) (P.M D.T) :=
  (integrable_finsetSum Finset.univ fun i _ =>
    integrable_weighted_letter_error D O r i).div_const _

theorem error_nonneg (D : Block P N) (O : Observable P) (r : ℕ) :
    0 ≤ error D O r := by
  apply integral_nonneg
  intro x
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg D _) (pow_nonneg (abs_nonneg _) _))
    (Nat.cast_nonneg _)

end
end OrdinaryV89.CodingCode
