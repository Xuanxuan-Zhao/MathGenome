import MathGenome.Internal.ShiftLimits.ShiftLimits.Questions.GrowingTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.SampleSupport

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Asymptotics ENNReal

namespace ShiftLimits

open SampleSupportSpec

noncomputable section

theorem liouvilleBitDecodes : liouvilleBitDecodesStatement := by
  intro m n i hn
  have hp : n + i.val ≠ 0 := by omega
  have h : ArithmeticFunction.liouville (n + i.val) = 1 ∨
      ArithmeticFunction.liouville (n + i.val) = -1 := by
    rw [ArithmeticFunction.liouville_apply hp]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors (n + i.val)) with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  rcases h with h | h
  · norm_num [GrowingTestsSpec.liouvilleBitWord, h]
  · norm_num [GrowingTestsSpec.liouvilleBitWord, h]

private theorem word_card (m : ℕ) : Nat.card (Fin m → ZMod 2) = 2 ^ m := by
  simp [Nat.card_eq_fintype_card, ZMod.card]

private theorem prefix_card (N : ℕ+) : (Set.Icc 1 (N : ℕ)).ncard = N := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  simp

private theorem real_prob_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simp

private theorem word_abs_le_one {m : ℕ} (μ ν : ProbabilityMeasure (Fin m → ZMod 2))
    (s : Set (Fin m → ZMod 2)) :
    |(μ : Measure _).real s - (ν : Measure _).real s| ≤ 1 := by
  have hμ := real_prob_le_one (μ : Measure _) s
  have hν := real_prob_le_one (ν : Measure _) s
  have hμ₀ := measureReal_nonneg (μ := (μ : Measure _)) (s := s)
  have hν₀ := measureReal_nonneg (μ := (ν : Measure _)) (s := s)
  rw [abs_le]
  constructor <;> linarith

private theorem fairWord_mass (m : ℕ) (s : Set (Fin m → ZMod 2)) :
    (fairWordLaw m : Measure _).real s = (s.ncard : ℝ) / 2 ^ m := by
  classical
  change (uniformOn Set.univ : Measure (Fin m → ZMod 2)).real s = _
  rw [measureReal_def, uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter,
    Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [← Set.ncard_eq_toFinset_card, ← Set.ncard_eq_toFinset_card,
    Set.ncard_univ, word_card, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]

theorem liouvilleSampleTotalVariationLower : liouvilleSampleTotalVariationLowerStatement := by
  intro N
  classical
  let m := longWordLength N
  let A := liouvilleBitWord m
  let I := Set.Icc 1 (N : ℕ)
  let S := A '' I
  let μ := liouvilleSampleLaw N m
  let ν := fairWordLaw m
  have hμ : (μ : Measure _).real S = 1 := by
    change (((uniformPrefix N).map A : ProbabilityMeasure _) : Measure _).real S = 1
    rw [ProbabilityMeasure.toMeasure_map (uniformPrefix N),
      map_measureReal_apply (measurable_of_countable A) (Set.toFinite S).measurableSet]
    change (uniformOn I (A ⁻¹' S)).toReal = 1
    rw [uniformOn_eq_one_of (Set.finite_Icc _ _) (Set.nonempty_Icc.mpr N.property)
      (Set.subset_preimage_image A I), ENNReal.toReal_one]
  have hcard : S.ncard ≤ (N : ℕ) := (Set.ncard_image_le (Set.finite_Icc _ _)).trans_eq (prefix_card N)
  have hpow : ((N : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
    have hk : (N : ℕ) ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) _
    have hm : m = Nat.clog 2 N * 2 := by
      unfold m longWordLength GrowingTestsSpec.logSampleSize
      change 2 * ⌈Real.logb ((2 : ℕ) : ℝ) ((N : ℕ) : ℝ)⌉₊ = _
      rw [Real.natCeil_logb_natCast, Nat.mul_comm]
    rw [hm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2
  have hν : (ν : Measure _).real S ≤ 1 / ((N : ℕ) : ℝ) := by
    rw [fairWord_mass]
    have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
    calc
      (S.ncard : ℝ) / 2 ^ m ≤ ((N : ℕ) : ℝ) / 2 ^ m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ ((N : ℕ) : ℝ) / (((N : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left hN.le (by positivity) hpow
      _ = 1 / ((N : ℕ) : ℝ) := by field_simp
  change 1 - 1 / ((N : ℕ) : ℝ) ≤ wordTotalVariation μ ν
  calc
    _ ≤ (μ : Measure _).real S - (ν : Measure _).real S := by rw [hμ]; linarith
    _ ≤ |(μ : Measure _).real S - (ν : Measure _).real S| := le_abs_self _
    _ ≤ _ := le_ciSup ⟨1, Set.forall_mem_range.mpr (word_abs_le_one μ ν)⟩ S

private theorem pnat_cast_tendsto : Tendsto (fun N : ℕ+ => ((N : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [eventually_ge_atTop (⟨⌈x⌉₊ + 1, Nat.succ_pos _⟩ : ℕ+)] with N hN
  have hk : ⌈x⌉₊ ≤ (N : ℕ) := (Nat.le_succ _).trans hN
  exact (Nat.le_ceil x).trans (by exact_mod_cast hk)

theorem liouvilleSampleTotalVariationLimit : liouvilleSampleTotalVariationLimitStatement := by
  have hsmall := tendsto_inv_atTop_zero.comp pnat_cast_tendsto
  have hl : Tendsto (fun N : ℕ+ => 1 - 1 / ((N : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa [one_div] using tendsto_const_nhds.sub hsmall
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    liouvilleSampleTotalVariationLower (fun N => ciSup_le (word_abs_le_one _ _))

private theorem entropy_eq_word (N : ℕ+) (m : ℕ) :
    liouvilleBlockEntropy N m =
      letterEntropyBits (uniformPrefix N : Measure ℕ) (liouvilleBitWord m) := by
  unfold liouvilleBlockEntropy GrowingTestsSpec.blockEntropy
  rfl

theorem liouvilleBlockEntropyUpper : liouvilleBlockEntropyUpperStatement := by
  intro N m
  classical
  rw [entropy_eq_word]
  let μ := (uniformPrefix N : Measure ℕ)
  let A := liouvilleBitWord m
  let p := OrdinaryV89.letterLaw μ A
  let I := Set.Icc 1 (N : ℕ)
  have hp := OrdinaryV89.letterLaw_isProbabilityVector μ (measurable_of_countable A)
  have hs : Function.support p ⊆ A '' I := by
    intro w hw
    by_contra hw'
    have he : I ∩ (A ⁻¹' {w}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hw' ⟨n, hn.1, Set.mem_singleton_iff.mp hn.2⟩
    have hz := (uniformOn_eq_zero_iff (s := I) (t := A ⁻¹' {w})
      (Set.finite_Icc _ _)).2 he
    exact hw (by
      change (uniformOn I (A ⁻¹' {w})).toReal = 0
      rw [hz, ENNReal.toReal_zero])
  have hnonempty : (Function.support p).Nonempty := by
    by_contra h
    have hz : ∀ w, p w = 0 := fun w => by
      by_contra hw
      exact h ⟨w, hw⟩
    have ht := hp.2
    simp [show OrdinaryV89.letterLaw μ A = 0 from funext hz] at ht
  have hpos : 0 < (Function.support p).ncard := (Set.ncard_pos).mpr hnonempty
  have hb := entropySupportBound hp
  change letterEntropyBits μ A ≤ _
  apply hb.trans
  change Real.logb 2 ((Function.support p).ncard : ℝ) ≤ _
  apply le_min
  · calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ m) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos)
        exact_mod_cast (Set.ncard_le_card (Function.support p)).trans_eq (word_card m)
      _ = m := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  · apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos)
    exact_mod_cast (Set.ncard_le_ncard hs).trans
      ((Set.ncard_image_le (Set.finite_Icc _ _)).trans_eq (prefix_card N))

theorem liouvilleBlockEntropyIncrement : liouvilleBlockEntropyIncrementStatement := by
  intro N m
  classical
  rw [entropy_eq_word, entropy_eq_word]
  let μ := (uniformPrefix N : Measure ℕ)
  let A := liouvilleBitWord m
  let B (n : ℕ) := liouvilleBitWord (m + 1) n (Fin.last m)
  let W := liouvilleBitWord (m + 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ZMod 2) (Fin.last m)
  have he : e ∘ W = fun n => (B n, A n) := by
    funext n
    change (B n, fun i : Fin m => W n ((Fin.last m).succAbove i)) = _
    simp only [Fin.succAbove_last]
    rfl
  have hA := measurable_of_countable A
  have hB := measurable_of_countable B
  have hW := measurable_of_countable W
  have hBA := hB.prodMk hA
  have hEq : letterEntropyBits μ W = letterEntropyBits μ (fun n => (B n, A n)) := by
    have heq := conditionalEntropyLossless μ (G := ⊥) bot_le hW e.injective.injOn
    rw [he, conditionalEntropyBot μ hBA, conditionalEntropyBot μ hW] at heq
    exact heq.symm
  have hupper : letterEntropyBits μ (fun n => (B n, A n)) ≤
      letterEntropyBits μ B + letterEntropyBits μ A := by
    have h := conditionalEntropySubadditive μ (G := ⊥) bot_le hB hA
    rwa [conditionalEntropyBot μ hBA, conditionalEntropyBot μ hB, conditionalEntropyBot μ hA]
      at h
  have hlower : letterEntropyBits μ A ≤ letterEntropyBits μ (fun n => (B n, A n)) := by
    have hm : Measurable[⊥ ⊔ MeasurableSpace.comap (fun n => (B n, A n)) inferInstance] A := by
      exact measurable_snd.comp (Measurable.of_comap_le le_sup_right)
    have h := conditionalEntropyDetermined μ (G := ⊥) bot_le hBA hm
    rwa [conditionalEntropyBot μ hA, conditionalEntropyBot μ hBA] at h
  have hbit : letterEntropyBits μ B ≤ 1 := by
    have h := (letterEntropyRangeBound μ hB).2
    have hc : (Set.range B).ncard ≤ 2 := (Set.ncard_le_card _).trans_eq (by
      simp [Nat.card_eq_fintype_card, ZMod.card])
    apply h.trans
    apply div_le_one_of_le₀ _ (Real.log_nonneg (by norm_num))
    exact Real.log_le_log (by
      exact_mod_cast ((Set.ncard_pos).mpr (Set.range_nonempty B))) (by exact_mod_cast hc)
  change 0 ≤ letterEntropyBits μ W - letterEntropyBits μ A ∧
    letterEntropyBits μ W - letterEntropyBits μ A ≤ 1
  rw [hEq]
  constructor <;> linarith


private theorem sampleLog_nonneg (N : ℕ+) : 0 ≤ logSampleSize N :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast N.property)

private theorem deficit_le_floor_add_one (N : ℕ+) (m : ℕ) :
    liouvilleEntropyDeficit N m ≤ liouvilleEntropyDeficit N ⌊logSampleSize N⌋₊ + 1 := by
  let H := liouvilleBlockEntropy N
  let k := ⌊logSampleSize N⌋₊
  have hk : (k : ℝ) ≤ logSampleSize N := Nat.floor_le (sampleLog_nonneg N)
  have hstep (j : ℕ) := liouvilleBlockEntropyIncrement N j
  have hmono : Monotone H := monotone_nat_of_le_succ fun j => by
    have h := (hstep j).1
    change 0 ≤ H (j + 1) - H j at h
    linarith
  have hdeficit : Monotone (fun j : ℕ => (j : ℝ) - H j) :=
    monotone_nat_of_le_succ fun j => by
      have h := (hstep j).2
      change H (j + 1) - H j ≤ 1 at h
      simp only [Nat.cast_succ]
      linarith
  change min (m : ℝ) (logSampleSize N) - H m ≤ min (k : ℝ) (logSampleSize N) - H k + 1
  rw [min_eq_left hk]
  rcases le_total m k with h | h
  · have ha := hdeficit h
    have hr := min_le_left (m : ℝ) (logSampleSize N)
    change (m : ℝ) - H m ≤ (k : ℝ) - H k at ha
    linarith
  · have ha := hmono h
    have hr := min_le_right (m : ℝ) (logSampleSize N)
    have hf : logSampleSize N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

theorem liouvilleBlockEntropyUniform : liouvilleBlockEntropyUniformStatement := by
  intro h ε hε
  have hL : Tendsto logSampleSize atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp pnat_cast_tendsto
  filter_upwards [h.bound (show 0 < ε / 2 by positivity),
    (tendsto_atTop.mp hL) (1 / (ε / 2))] with N hN hbig
  have hn := sampleLog_nonneg N
  have hd : 0 ≤ liouvilleEntropyDeficit N ⌊logSampleSize N⌋₊ :=
    sub_nonneg.mpr (liouvilleBlockEntropyUpper N _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd, abs_of_nonneg hn] at hN
  have hbig' : 1 ≤ (ε / 2) * logSampleSize N := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hbig
  intro m
  have hm : 0 ≤ liouvilleEntropyDeficit N m :=
    sub_nonneg.mpr (liouvilleBlockEntropyUpper N m)
  rw [abs_of_nonneg hm]
  have hf := deficit_le_floor_add_one N m
  linarith

end

end ShiftLimits
