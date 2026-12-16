import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.SignHarmonics
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HarmonicDistance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativePrimes
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace ShiftLimits

noncomputable section

open SignHarmonicsSpec (IsSign IsSignLaw IsSignPhase signMean signProbability Chowla)

abbrev fairSign := SignHarmonicsSpec.fairSign
abbrev liouvillePhase := SignHarmonicsSpec.liouvillePhase

private theorem continuous_coe_site (i : ℤ) :
    Continuous (fun x : Path Circle ↦ (x i : ℂ)) :=
  continuous_subtype_val.comp (continuous_apply i)

theorem conditionalSign : SignHarmonicsSpec.conditionalSignStatement := by
  classical
  intro μ hμ i s hs
  let ρ := (μ : Measure (Path Circle))
  let S : Set ℤ := {j | j ≠ i}
  let z : Path Circle → ℂ := fun x ↦ (x i : ℂ)
  let c : Path Circle → ℂ := fun _ ↦ 1
  let g : Path Circle → ℂ := (s : ℂ) • z
  have hz : Integrable z ρ :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_coe_site i⟩).integrable ρ
  have he : (fun x : Path Circle ↦ Set.indicator {s} (fun _ ↦ (1 : ℂ)) (x i))
      =ᵐ[ρ] (2 : ℂ)⁻¹ • (c + g) := by
    filter_upwards [hμ] with x hx
    have hne : (1 : Circle) ≠ -1 := by
      intro e
      have := congrArg (fun w : Circle ↦ (w : ℂ)) e
      norm_num at this
    rcases hs with hs | hs <;> rcases hx i with hi | hi <;>
      simp [c, g, z, hs, hi, Set.indicator, hne, Ne.symm hne] <;> norm_num
  change ρ[_ | selectedField S] =ᵐ[ρ] _
  refine (condExp_congr_ae he).trans ((condExp_smul _ _ _).trans ?_)
  have ha := condExp_add (integrable_const (μ := ρ) (1 : ℂ))
    (hz.smul (s : ℂ)) (selectedField S)
  have hm := condExp_smul (μ := ρ) (s : ℂ) z (selectedField S)
  rw [condExp_const (selectedField_le S)] at ha
  filter_upwards [ha, hm] with x hax hmx
  change (2 : ℂ)⁻¹ * ρ[c + g | selectedField S] x =
    (1 + (s : ℂ) * ρ[z | selectedField S] x) / 2
  rw [show ρ[c + g | selectedField S] x = 1 + ρ[g | selectedField S] x from hax,
    show ρ[g | selectedField S] x = (s : ℂ) * ρ[z | selectedField S] x from hmx,
    div_eq_mul_inv, mul_comm]

private theorem sign_zpow (z : Circle) (hz : IsSign z) (a : ℤ) :
    (z : ℂ) ^ a = if Even a then 1 else (z : ℂ) := by
  rcases hz with rfl | rfl
  · simp
  · simpa using (neg_one_zpow_eq_ite (α := ℂ) (n := a))

private theorem fairSign_moment (a : ℤ) :
    fourierMoment fairSign a = if Even a then 1 else 0 := by
  change (∫ z : Circle, (z : ℂ) ^ a
    ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1))) = _
  have hc : Continuous (fun z : Circle ↦ (z : ℂ) ^ a) := by
    simp_rw [← Circle.coe_zpow]
    exact continuous_subtype_val.comp (continuous_id.zpow _)
  let F := BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩
  change (∫ z : Circle, F z
    ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1))) = _
  have hf (z : Circle) : Integrable F ((2 : ℝ≥0∞)⁻¹ • Measure.dirac z) :=
    (F.integrable (Measure.dirac z)).smul_measure (by simp)
  rw [integral_add_measure (hf 1) (hf (-1)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  change ((2 : ℝ≥0∞)⁻¹).toReal • ((1 : Circle) : ℂ) ^ a +
    ((2 : ℝ≥0∞)⁻¹).toReal • ((-1 : Circle) : ℂ) ^ a = _
  rw [sign_zpow 1 (Or.inl rfl), sign_zpow (-1) (Or.inr rfl)]
  by_cases ha : Even a <;> norm_num [ha, ENNReal.toReal_inv]

private theorem sign_iid_iff_moments (μ : ProcessLaw Circle) (hμ : IsSignLaw μ) :
    μ = iid fairSign ↔ ∀ H : Finset ℤ, H.Nonempty → processMoment μ H (fun _ ↦ 1) = 0 := by
  classical
  rw [processLaw_eq_iid_iff_moments]
  constructor
  · intro h H hH
    rw [h]
    obtain ⟨i, hi⟩ := hH
    exact Finset.prod_eq_zero hi (by simp [fairSign_moment])
  · intro h H a
    let K := H.filter (fun i ↦ ¬ Even (a i))
    have he : processMoment μ H a = processMoment μ K (fun _ ↦ 1) := by
      apply integral_congr_ae
      filter_upwards [hμ] with x hx
      dsimp [circleMonomial, MomentsSpec.circleMonomial, K]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : Even (a i) <;> simp [sign_zpow _ (hx i) (a i), h]
    rw [he]
    by_cases hK : K.Nonempty
    · have hz := h K hK
      obtain ⟨i, hi⟩ := hK
      exact hz.trans (Finset.prod_eq_zero (Finset.mem_filter.mp hi).1
        (by simp [fairSign_moment, (Finset.mem_filter.mp hi).2])).symm
    · have ha (i : ℤ) (hi : i ∈ H) : Even (a i) := by
        by_contra hn
        exact hK ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hK, processMoment_empty]
      exact (Finset.prod_eq_one fun i hi ↦ by simp [fairSign_moment, ha i hi]).symm

private theorem signMean_iff (μ : ProcessLaw Circle) (i : ℤ) :
    signMean μ i =ᵐ[(μ : Measure (Path Circle))] 0 ↔
      ∀ (H : Finset ℤ), i ∉ H → ∀ a : ℤ → ℤ,
        processMoment μ (insert i H) (Function.update a i 1) = 0 := by
  classical
  have h := selected_condExp_ae_eq_zero_iff_circleMonomial μ {j | j ≠ i}
    (fun x ↦ (x i : ℂ)) (continuous_coe_site i).measurable.aemeasurable
    ⟨1, Eventually.of_forall fun x ↦ (Circle.norm_coe (x i)).le⟩
  change _ ↔ _ at h
  rw [show signMean μ i = (μ : Measure (Path Circle))[
    (fun x ↦ (x i : ℂ)) | selectedField {j | j ≠ i}] from rfl, h]
  have hm (H : Finset ℤ) (hH : i ∉ H) (a : ℤ → ℤ) :
      processMoment μ (insert i H) (Function.update a i 1) =
        ∫ x, (x i : ℂ) * circleMonomial H a x ∂(μ : Measure (Path Circle)) := by
    apply integral_congr_ae
    filter_upwards with x
    change (∏ j ∈ insert i H, (x j : ℂ) ^ Function.update a i 1 j) = _
    rw [Finset.prod_insert hH, Function.update_self, zpow_one]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (fun h : j = i ↦ hH (h ▸ hj))]
  constructor
  · intro hz H hH a
    rw [hm H hH]
    exact hz H (fun _ hj hij ↦ hH (hij ▸ hj)) a
  · intro hz H hH a
    have hi : i ∉ H := fun hi ↦ hH hi rfl
    rw [← hm H hi]
    exact hz H hi a

private theorem signMean_iid (i : ℤ) :
    signMean (iid fairSign) i =ᵐ[(iid fairSign : Measure (Path Circle))] 0 := by
  classical
  refine (signMean_iff _ _).mpr fun H _ a ↦ ?_
  rw [(processLaw_eq_iid_iff_moments (iid fairSign) fairSign).mp rfl]
  exact Finset.prod_eq_zero (Finset.mem_insert_self i H) (by simp [fairSign_moment])

theorem conditionalIID_iff : SignHarmonicsSpec.conditionalIIDStatement := by
  classical
  intro μ hμ
  constructor
  · intro hz
    apply (sign_iid_iff_moments μ hμ).mpr
    intro H hH
    obtain ⟨i, hi⟩ := hH
    have he : Function.update (fun _ : ℤ ↦ (1 : ℤ)) i 1 = fun _ ↦ 1 := by
      funext j
      by_cases h : j = i <;> simp [h]
    simpa only [he, Finset.insert_erase hi] using
      (signMean_iff μ i).mp (hz i) (H.erase i) (Finset.notMem_erase _ _) (fun _ ↦ 1)
  · rintro rfl i
    exact signMean_iid i

private theorem isSign_circleExtend (f : Phase) (hf : IsSignPhase f) (n : ℤ) :
    IsSign (f.circleExtend n) := by
  change IsSign (f n.toNat)
  by_cases hn : n.toNat = 0
  · exact Or.inl (by simp [hn])
  · exact hf _ (Nat.pos_of_ne_zero hn)

theorem shiftLimitSign : SignHarmonicsSpec.shiftLimitSignStatement := by
  intro f hf μ hμ
  obtain ⟨N, hN⟩ := hμ
  apply ae_all_iff.mpr
  intro i
  let F : BoundedContinuousFunction (Path Circle) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ ‖(x i : ℂ) ^ 2 - 1‖,
      (((continuous_coe_site i).pow 2).sub continuous_const).norm⟩
  have ht := (weakConverges_iff _ _ _).mp hN.2 F
  have he (j : ℕ) :
      (∫ x, F x ∂(empiricalLaw f.circleExtend (N j) : Measure (Path Circle))) = 0 := by
    change (∫ x, F x ∂((uniformPrefix (N j) : Measure ℕ).map (shiftedRow f.circleExtend))) = 0
    rw [integral_map (measurable_shiftedRow _).aemeasurable F.continuous.aestronglyMeasurable]
    have hp (n : ℕ) : F (shiftedRow f.circleExtend n) = 0 := by
      change ‖(f.circleExtend ((n : ℤ) + i) : ℂ) ^ 2 - 1‖ = 0
      rcases isSign_circleExtend f hf ((n : ℤ) + i) with h | h <;> rw [h] <;> norm_num
    simp [hp]
  simp_rw [he] at ht
  have hz := tendsto_nhds_unique ht tendsto_const_nhds
  have hae := (integral_eq_zero_iff_of_nonneg
    (f := F) (show ∀ x : Path Circle, 0 ≤ F x from fun x ↦ by
      change 0 ≤ ‖(x i : ℂ) ^ 2 - 1‖
      exact norm_nonneg _) (F.integrable (μ : Measure (Path Circle)))).mp hz
  filter_upwards [hae] with x hx
  change ‖(x i : ℂ) ^ 2 - 1‖ = 0 at hx
  have hs := sub_eq_zero.mp (norm_eq_zero.mp hx)
  rcases eq_or_eq_neg_of_sq_eq_sq (x i : ℂ) 1 (by simpa using hs) with hp | hm
  · exact Or.inl (Subtype.ext hp)
  · exact Or.inr (Subtype.ext hm)

private theorem chowlaAverage_tendsto_moment (f : Phase) (N : ℕ → ℕ+)
    (μ : ProcessLaw Circle) (hμ : IsShiftLimitAlong (fun _ ↦ f.circleExtend) N μ)
    (H : Finset ℤ) :
    Tendsto (fun j ↦ OrdinaryV89.prefixAverage (N j : ℝ) (fun n ↦
      ∏ i ∈ H, OrdinaryV89.zeroExtend f.toArithmeticSequence ((n : ℤ) + i)))
      atTop (𝓝 (processMoment μ H (fun _ ↦ 1))) := by
  have h := PhaseAverage.tendsto_mixedShiftAverage (fun _ ↦ f) N μ H (fun _ ↦ 1) hμ
  have he (j : ℕ) :
      Phase.mixedShiftAverage (N j) (fun _ : H ↦ f ^ (1 : ℤ)) Subtype.val =
        OrdinaryV89.prefixAverage (N j : ℝ) (fun n ↦
          ∏ i ∈ H, OrdinaryV89.zeroExtend f.toArithmeticSequence ((n : ℤ) + i)) := by
    unfold Phase.mixedShiftAverage Phase.mean OrdinaryV89.prefixAverage
    simp only [OrdinaryV89.prefixIndices, LocalUniformity.initialSegment, Nat.floor_natCast, Complex.ofReal_natCast, zpow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact Finset.prod_coe_sort H (fun i ↦ f.zeroExtend ((n : ℤ) + i))
  simpa only [he] using h

theorem signChowla_iff : SignHarmonicsSpec.chowlaStatement := by
  intro f hf
  constructor
  · intro h μ hμ
    have hs := shiftLimitSign f hf μ hμ
    obtain ⟨N, hN⟩ := hμ
    refine (sign_iid_iff_moments μ hs).mpr fun H hH ↦ ?_
    exact tendsto_nhds_unique (chowlaAverage_tendsto_moment f N μ hN H) ((h H hH).comp hN.1)
  · intro h H hH
    apply PNat.tendsto_comp_val_iff.mp
    refine tendsto_of_subseq_tendsto fun N hN ↦ ?_
    obtain ⟨φ, μ, _, hμ, _⟩ := exists_shiftLimit_subsequence (fun _ ↦ f.circleExtend) N
      (tendsto_PNat_val_atTop_atTop.comp hN)
    have hOrd : IsOrdinaryShiftLimit f.circleExtend μ := ⟨N ∘ φ, hμ⟩
    have hz := (sign_iid_iff_moments μ (shiftLimitSign f hf μ hOrd)).mp (h μ hOrd) H hH
    exact ⟨φ, hz ▸ chowlaAverage_tendsto_moment f (N ∘ φ) μ hμ H⟩

open private tendsto_mixed_of_E phase_oneBounded phase_multiplicative
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HarmonicDistance

theorem signDistance_iff : SignHarmonicsSpec.distanceStatement := by
  classical
  intro f hf
  constructor
  · intro hD μ hμ
    have hE := (OrdinaryV89.SixConditions.sixConditions.{0} f.toArithmeticSequence
      (phase_oneBounded f) (phase_multiplicative f)).2.2.2.2.1.mp hD
    have hs := shiftLimitSign f hf μ hμ
    obtain ⟨N, hN⟩ := hμ
    refine (sign_iid_iff_moments μ hs).mpr fun H hH ↦ ?_
    obtain ⟨i, hi⟩ := hH
    obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset H
    let K := insert d H
    let a (j : ℤ) : ℤ := if j = d then 0 else 1
    have hi' : i ≠ d := fun h ↦ hd (h ▸ hi)
    have hk : 2 ≤ Fintype.card K := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hd]
      exact Nat.succ_le_succ (Finset.card_pos.mpr ⟨i, hi⟩)
    let i₀ : K := ⟨i, Finset.mem_insert_of_mem hi⟩
    have he' : OrdinaryV89.E (f ^ a i₀).toArithmeticSequence := by
      simpa [a, i₀, hi'] using hE
    have hzero := (tendsto_mixed_of_E i₀ hk (fun j : K ↦ f ^ a j) Subtype.val
      Subtype.val_injective he').comp hN.1
    have hmoment := PhaseAverage.tendsto_mixedShiftAverage (fun _ ↦ f) N μ K a hN
    have hz : processMoment μ K a = 0 := tendsto_nhds_unique hmoment hzero
    have hm : processMoment μ K a = processMoment μ H (fun _ ↦ 1) := by
      apply integral_congr_ae
      filter_upwards with x
      change (∏ j ∈ insert d H, (x j : ℂ) ^ a j) = _
      rw [Finset.prod_insert hd]
      simp only [a, ite_eq_left rfl, zpow_zero, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ d := fun e ↦ hd (e ▸ hj)
      simp [hne]
    exact hm.symm.trans hz
  · intro h
    have hd := (harmonicDistance_iff f 1 (by norm_num)).mpr (by
      intro μ hμ
      have hz := h μ hμ
      rw [hz]
      simp only [zpow_one]
      change signMean (iid fairSign) 0 =ᵐ[(iid fairSign : Measure (Path Circle))] 0
      exact signMean_iid 0)
    simpa only [zpow_one] using hd

theorem liouvillePhase_eq : SignHarmonicsSpec.liouvilleBridgeStatement := by
  intro n hn
  change (((-1 : Circle) ^ ArithmeticFunction.cardFactors n : Circle) : ℂ) =
    (ArithmeticFunction.liouville n : ℂ)
  rw [ArithmeticFunction.liouville_apply hn.ne']
  simp

private theorem liouville_isSign : IsSignPhase liouvillePhase := by
  intro n _
  change IsSign ((-1 : Circle) ^ ArithmeticFunction.cardFactors n)
  have h := neg_one_pow_eq_or ℂ (ArithmeticFunction.cardFactors n)
  rcases h with h | h
  · exact Or.inl (Subtype.ext (by simpa using h))
  · exact Or.inr (Subtype.ext (by simpa using h))

private theorem liouvillePhase_distance : OrdinaryV89.D liouvillePhase.toArithmeticSequence := by
  have hd : OrdinaryV89.D OrdinaryV89.liouville :=
    OrdinaryV89.liouville_dAtHeight 1 zero_lt_one
  intro q _ χ
  have he (X : ℝ) :
      OrdinaryV89.minimumDistanceSq liouvillePhase.toArithmeticSequence χ 1 X =
        OrdinaryV89.minimumDistanceSq OrdinaryV89.liouville χ 1 X := by
    unfold OrdinaryV89.minimumDistanceSq
    congr 1
    congr 1
    funext t
    rw [OrdinaryV89.pretentiousDistanceSq_twist, OrdinaryV89.pretentiousDistanceSq_twist]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Phase.toArithmeticSequence_apply, liouvillePhase_eq p
      (Finset.mem_filter.mp hp).2.pos]
  change Tendsto (OrdinaryV89.minimumDistanceSq liouvillePhase.toArithmeticSequence χ 1)
    atTop atTop
  rw [funext he]
  exact hd q χ

private theorem liouville_all_limits (μ : ProcessLaw Circle)
    (hμ : IsOrdinaryShiftLimit liouvillePhase.circleExtend μ) : μ = iid fairSign :=
  (signDistance_iff liouvillePhase liouville_isSign).mp liouvillePhase_distance μ hμ

theorem liouville_chowla : SignHarmonicsSpec.liouvilleChowlaStatement := by
  have h := (signChowla_iff liouvillePhase liouville_isSign).mpr liouville_all_limits
  have he (n : ℤ) : liouvillePhase.zeroExtend n = OrdinaryV89.zeroExtend OrdinaryV89.liouville n := by
    change LocalUniformity.zeroExtend liouvillePhase.toArithmeticSequence n =
      LocalUniformity.zeroExtend OrdinaryV89.liouville n
    unfold LocalUniformity.zeroExtend
    split_ifs with hn
    · exact liouvillePhase_eq n.toNat (by omega)
    · rfl
  intro H hH
  simpa only [show OrdinaryV89.zeroExtend liouvillePhase.toArithmeticSequence =
    liouvillePhase.zeroExtend from rfl, he] using h H hH

theorem liouville_process : SignHarmonicsSpec.liouvilleProcessStatement := by
  change Tendsto (empiricalLaw liouvillePhase.circleExtend) atTop (𝓝 (iid fairSign))
  refine tendsto_of_subseq_tendsto fun N hN ↦ ?_
  obtain ⟨φ, μ, _, hμ, _⟩ :=
    exists_shiftLimit_subsequence (fun _ ↦ liouvillePhase.circleExtend) N
      (tendsto_PNat_val_atTop_atTop.comp hN)
  exact ⟨φ, liouville_all_limits μ ⟨N ∘ φ, hμ⟩ ▸ hμ.2⟩

private theorem fairSign_wordLaw (m : ℕ) :
    (wordLaw m (iid fairSign) : Measure (Fin m → Circle)) =
      Measure.pi (fun _ : Fin m ↦ (fairSign : Measure Circle)) := by
  classical
  let e : Fin m ↪ ℤ := ⟨fun i ↦ (i.val : ℤ), fun i j h ↦ Fin.ext (Int.ofNat_inj.mp h)⟩
  let H := Finset.univ.map e
  let E : Fin m ≃ H := Equiv.ofBijective
    (fun i ↦ ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨i, rfl⟩⟩
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ Circle) E.symm
  change (Measure.infinitePi (fun _ : ℤ ↦ (fairSign : Measure Circle))).map
    (word m) = _
  have he : word (E := Circle) m = P ∘ H.restrict := by
    funext x i
    simp only [P, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm]
    rfl
  rw [he, ← Measure.map_map P.measurable (Finset.measurable_restrict H),
    Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft E.symm (fun _ ↦ (fairSign : Measure Circle))

theorem liouville_word : SignHarmonicsSpec.liouvilleWordStatement := by
  intro m
  have hc : Continuous (word (E := Circle) m) := continuous_pi fun i ↦ continuous_apply (i.val : ℤ)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ liouville_process hc
  have he : wordLaw m (iid fairSign) =
      (⟨Measure.pi (fun _ : Fin m ↦ (fairSign : Measure Circle)), inferInstance⟩ :
        ProbabilityMeasure (Fin m → Circle)) :=
    ProbabilityMeasure.toMeasure_injective (fairSign_wordLaw m)
  change Tendsto (fun N ↦ empiricalWordLaw liouvillePhase.circleExtend N m) atTop (𝓝 _)
  rw [← he]
  exact ht

end
end ShiftLimits
