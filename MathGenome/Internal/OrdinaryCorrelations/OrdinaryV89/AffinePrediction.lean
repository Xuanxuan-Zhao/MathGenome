import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction

open MeasureTheory Set

namespace OrdinaryV89.AffinePrediction

open AffineModelSpec AffineRecords AffinePredictionSpec

noncomputable section

abbrev AdmissibleB : admissibleBType := AffinePredictionSpec.AdmissibleB
abbrev largePrimes : largePrimesType := AffinePredictionSpec.largePrimes
abbrev smallPrimes : smallPrimesType := AffinePredictionSpec.smallPrimes
abbrev cutoff : cutoffType := AffinePredictionSpec.cutoff
abbrev Sample : sampleType := AffinePredictionSpec.Sample
abbrev law : lawType := @AffinePredictionSpec.law
abbrev completedSpace : completedSpaceType := @AffinePredictionSpec.completedSpace
abbrev PhaseVector : phaseVectorType := AffinePredictionSpec.PhaseVector
abbrev jointPhase : jointPhaseType := AffinePredictionSpec.jointPhase
abbrev phaseMass : phaseMassType := AffinePredictionSpec.phaseMass
abbrev PredictionContext : predictionContextType := @AffinePredictionSpec.PredictionContext
abbrev rowMean : rowMeanType := AffinePredictionSpec.rowMean
abbrev intervalMean : intervalMeanType := AffinePredictionSpec.intervalMean
abbrev primeMean : primeMeanType := AffinePredictionSpec.primeMean
abbrev VectorPrediction : vectorPredictionType := @AffinePredictionSpec.VectorPrediction
abbrev word : wordType := @AffinePredictionSpec.word
abbrev discrepancy : discrepancyType := @AffinePredictionSpec.discrepancy
abbrev combinedError : combinedErrorType := @AffinePredictionSpec.combinedError
abbrev messageRate : messageRateType := @AffinePredictionSpec.messageRate
abbrev zeroExtendWord : zeroExtendWordType := @AffinePredictionSpec.zeroExtendWord
abbrev blockIndex : blockIndexType := AffinePredictionSpec.blockIndex
abbrev firstBlock : firstBlockType := @AffinePredictionSpec.firstBlock
abbrev conditionalMessageSupport : conditionalMessageSupportType :=
  @AffinePredictionSpec.conditionalMessageSupport

theorem memLargePrimes : memLargePrimesStatement := by
  intro P p
  classical
  exact (@Finset.mem_subtype ℕ Nat.Prime _ (Finset.Ioc P.val (2 * P.val)) p).trans
    Finset.mem_Ioc

theorem memSmallPrimes : memSmallPrimesStatement := by
  intro B P p hB
  classical
  refine (@Finset.mem_subtype ℕ Nat.Prime _
    (Finset.Ioc (P.val / B) (2 * P.val / B)) p).trans ?_
  rw [Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hB, Nat.le_div_iff_mul_le hB, Nat.mul_comm p.val B]

theorem wordBounded : wordBoundedStatement :=
  fun D x j i => D.decode_bounded (D.context.message x) x j i

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

/-- The auxiliary draw leaves the affine record law unchanged. -/
theorem law_fst (C : PredictionContext A d₀ B P ν) :
    MeasurePreserving Prod.fst (law A P ν) (A.prefixModel.M (cutoff P)) := by
  let _ := C.auxiliary_probability
  exact measurePreserving_fst

/-- Substituting the random message produces a measurable letter on the completed sample. -/
theorem word_measurable (D : VectorPrediction A d₀ B P J ν)
    (j : Fin k) (i : Fin (P * J).val) :
    Measurable[completedSpace A P ν] (fun x => word D x j i) := by
  let _ : MeasurableSpace (Sample k Aux) := completedSpace A P ν
  have hdecode : Measurable (fun p : Sample k Aux × Fin D.context.messageCount.val =>
      D.decode p.2 p.1 j i) :=
    measurable_from_prod_countable_left fun m =>
      (D.decode_measurable m j i).mono D.context.background_le le_rfl
  exact hdecode.comp (measurable_id.prodMk D.context.message_measurable)

private theorem conditionalMessageSupport_measurable (C : PredictionContext A d₀ B P ν) :
    Measurable[C.background] (conditionalMessageSupport C) := by
  classical
  let μ : Measure[completedSpace A P ν] (Sample k Aux) := (law A P ν).completion
  let _ : MeasurableSpace (Sample k Aux) := C.background
  refine (measurable_finset_iff).2 fun m => ?_
  have h : Measurable[C.background]
      (condExp C.background μ
        (({y | C.message y = m} : Set (Sample k Aux)).indicator (fun _ => (1 : ℝ)))) :=
    stronglyMeasurable_condExp.measurable
  simpa [AffinePredictionSpec.conditionalMessageSupport] using
    (measurableSet_setOfPred.1 (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const h))

private theorem message_mem_conditionalMessageSupport (C : PredictionContext A d₀ B P ν) :
    ∀ᵐ x ∂law A P ν, C.message x ∈ conditionalMessageSupport C x := by
  classical
  let _ : IsProbabilityMeasure ν := C.auxiliary_probability
  let _ : IsProbabilityMeasure (A.prefixModel.M (cutoff P)) :=
    A.prefixModel.probability (cutoff P)
  have : IsProbabilityMeasure (law A P ν) := by
    change IsProbabilityMeasure ((A.prefixModel.M (cutoff P)).prod ν)
    infer_instance
  let _ : MeasurableSpace (Sample k Aux) := completedSpace A P ν
  let μ : Measure (Sample k Aux) := (law A P ν).completion
  have : IsProbabilityMeasure μ := ⟨measure_univ (μ := law A P ν)⟩
  have hlabel (m : Fin C.messageCount.val) :
      ∀ᵐ x ∂μ, C.message x = m →
        0 < condExp C.background μ
          (({y | C.message y = m} : Set (Sample k Aux)).indicator (fun _ => (1 : ℝ))) x := by
    let E : Set (Sample k Aux) := {y | C.message y = m}
    have hE : MeasurableSet E := C.message_measurable (measurableSet_singleton m)
    let f : Sample k Aux → ℝ := E.indicator (fun _ => 1)
    have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hE
    have hf_nonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ E <;> simp [f, hx]
    let g := condExp C.background μ f
    let S : Set (Sample k Aux) := {x | g x ≤ 0}
    have hS : MeasurableSet[C.background] S :=
      measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
    have hS' : MeasurableSet S := C.background_le S hS
    have hg_zero : g =ᵐ[μ.restrict S] 0 := by
      filter_upwards [ae_restrict_mem hS', ae_restrict_of_ae
        (condExp_nonneg (m := C.background) hf_nonneg)] with x hxS hx
      exact le_antisymm (show g x ≤ 0 from hxS) hx
    have hInt : ∫ x in S, f x ∂μ = 0 := by
      rw [← setIntegral_condExp C.background_le hf hS]
      calc
        ∫ x in S, g x ∂μ = ∫ x in S, (0 : ℝ) ∂μ := integral_congr_ae hg_zero
        _ = 0 := integral_zero _ _
    have hf_zero : f =ᵐ[μ.restrict S] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hf_nonneg) hf.integrableOn).mp hInt
    have hzero : ∀ᵐ x ∂μ, x ∈ S → f x = 0 := (ae_restrict_iff' hS').mp hf_zero
    filter_upwards [hzero] with x hx hm
    by_contra! hle
    have : f x = 1 := indicator_of_mem (show x ∈ E from hm) _
    exact one_ne_zero (this.symm.trans (hx hle))
  have hall : ∀ᵐ x ∂μ, ∀ m, C.message x = m →
      0 < condExp C.background μ
        (({y | C.message y = m} : Set (Sample k Aux)).indicator (fun _ => (1 : ℝ))) x :=
    ae_all_iff.2 hlabel
  change ∀ᵐ x ∂μ, _
  filter_upwards [hall] with x hx
  simpa [AffinePredictionSpec.conditionalMessageSupport, μ] using hx (C.message x) rfl

/-- Number the conditional support separately for each value of the background. -/
theorem relabelMessages : relabelMessagesStatement := by
  intro k v Aux _ A d₀ B P ν C M hM
  classical
  let encode (S : Finset (Fin C.messageCount.val)) (m : Fin C.messageCount.val) : Fin M.val :=
    if hS : S.card ≤ M.val then
      if hm : m ∈ S then Fin.castLE hS (S.equivFin ⟨m, hm⟩) else ⟨0, M.property⟩
    else ⟨0, M.property⟩
  let decode (S : Finset (Fin C.messageCount.val)) (n : Fin M.val) : Fin C.messageCount.val :=
    if hn : n.val < S.card then (S.equivFin.symm ⟨n.val, hn⟩).val
    else ⟨0, C.messageCount.property⟩
  have hdecode_encode (S : Finset (Fin C.messageCount.val)) (m : Fin C.messageCount.val)
      (hS : S.card ≤ M.val) (hm : m ∈ S) : decode S (encode S m) = m := by
    have hlt := (S.equivFin ⟨m, hm⟩).isLt
    simp [encode, decode, hS, hm, hlt]
  let support := conditionalMessageSupport C
  have hs : Measurable[C.background] support := conditionalMessageSupport_measurable C
  let _ : MeasurableSpace (Sample k Aux) := completedSpace A P ν
  have hmessage : Measurable (fun x => encode (support x) (C.message x)) :=
    (measurable_of_countable (fun p : Finset (Fin C.messageCount.val) × Fin C.messageCount.val =>
      encode p.1 p.2)).comp ((hs.mono C.background_le le_rfl).prodMk C.message_measurable)
  let C' : PredictionContext A d₀ B P ν :=
    { C with
      messageCount := M
      message := fun x => encode (support x) (C.message x)
      message_measurable := hmessage }
  refine ⟨C', fun n x => decode (support x) n, rfl, rfl, fun n => ?_, ?_⟩
  · exact (measurable_of_countable fun S => decode S n).comp hs
  · filter_upwards [hM, message_mem_conditionalMessageSupport C] with x hx hc
    exact hdecode_encode (support x) (C.message x) hx hc

/-- Apply the background-dependent relabeling to every letter of the common word. -/
theorem relabelPrediction : relabelPredictionStatement := by
  intro k v Aux _ A d₀ B P J ν D M hM
  obtain ⟨C', back, hbg, hcount, hback, hsame⟩ := relabelMessages D.context M hM
  let D' : VectorPrediction A d₀ B P J ν := {
    context := C'
    decode := fun n x j i => D.decode (back n x) x j i
    decode_measurable := fun n j i => by
      rw [hbg]
      let _ : MeasurableSpace (Sample k Aux) := D.context.background
      have hdecode : Measurable (fun p : Sample k Aux × Fin D.context.messageCount.val =>
          D.decode p.2 p.1 j i) := measurable_from_prod_countable_left fun m =>
        D.decode_measurable m j i
      exact hdecode.comp (measurable_id.prodMk (hback n))
    decode_bounded := fun n x j i => D.decode_bounded (back n x) x j i }
  have hword : word D' =ᵐ[law A P ν] word D := hsame.mono fun x hx => by
    change D.decode (back (C'.message x) x) x = D.decode (D.context.message x) x
    rw [hx]
  refine ⟨D', hbg, hcount, hword, ?_⟩
  have hdiscrepancy : discrepancy D' =ᵐ[law A P ν] discrepancy D :=
    hword.mono fun x hx => by
      funext i
      simp only [AffinePredictionSpec.discrepancy, hx]
  unfold AffinePredictionSpec.combinedError
  congr 1
  all_goals
    apply integral_congr_ae
    filter_upwards [hdiscrepancy] with x hx
    change AffinePredictionSpec.discrepancy D' x = AffinePredictionSpec.discrepancy D x at hx
    rw [hx]

end

end OrdinaryV89.AffinePrediction
