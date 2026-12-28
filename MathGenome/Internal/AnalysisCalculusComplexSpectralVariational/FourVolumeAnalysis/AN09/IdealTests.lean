import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealTests

noncomputable section
namespace FourVolumeAnalysis.AN09
open ContinuousLinearMap InnerProductSpace ExpandedFA.CompactSpectral.SingularApproximation
open FourVolumeAnalysis.AN09.Specs (singularSeqValue schattenNormValue schattenENormValue
  MemSchattenValue idealTraceValue)
open scoped ENNReal ComplexConjugate

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {m : ℕ}

private def testMap (u : Fin m → H) (v : Fin m → K) (w : ℕ → ℝ) (s : Finset (Fin m)) :=
  ∑ i ∈ s, rankOne ℂ ((w i : ℂ) • v i) (u i)

omit [CompleteSpace H] [CompleteSpace K] in
private lemma testRank (u : Fin m → H) (v : Fin m → K) (w : ℕ → ℝ) (s : Finset (Fin m)) :
    (testMap u v w s).toLinearMap.rank ≤ (s.card : Cardinal) := by
  classical
  have h : (testMap u v w s).range ≤ Submodule.span ℂ (↑(s.image v) : Set K) := by
    rintro _ ⟨x,rfl⟩
    change testMap u v w s x ∈ _
    simp only [testMap, sum_apply, rankOne_apply]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem v hi)))
  exact (Submodule.rank_mono h).trans ((rank_span_finset_le _).trans
    (Nat.cast_le.mpr Finset.card_image_le))

omit [CompleteSpace H] [CompleteSpace K] in
private lemma testFinite (u : Fin m → H) (v : Fin m → K) (w : ℕ → ℝ) (s : Finset (Fin m)) :
    FiniteDimensional ℂ (testMap u v w s).range :=
  (Module.rank_lt_aleph0_iff (R := ℂ) (M := (testMap u v w s).range)).mp
    ((testRank u v w s).trans_lt Cardinal.natCast_lt_aleph0)

omit [CompleteSpace H] [CompleteSpace K] in
private lemma testBound {u : Fin m → H} {v : Fin m → K} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (w : ℕ → ℝ) (s : Finset (Fin m)) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ i ∈ s, |w i| ≤ c) : ‖testMap u v w s‖ ≤ c := by
  apply opNorm_le_bound _ hc
  intro x
  simp only [testMap, sum_apply, rankOne_apply, smul_smul]
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv.inner_sum, map_sum, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.sum_inner_products_le (s := s) x)
    (sq_nonneg c))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i hi) _) (sq_nonneg _)


private lemma adjMem {B : H →L[ℂ] K} {q : ℝ} (hb : MemSchattenValue q B) :
    MemSchattenValue q B.adjoint ∧ schattenNormValue q B.adjoint = schattenNormValue q B := by
  obtain ⟨hc,he⟩ := singularSeq_adjoint B hb.2.1
  refine ⟨⟨hb.1,hc,?_⟩,?_⟩
  · rw [he]
    exact hb.2.2
  · unfold schattenNormValue
    rw [he]

private lemma testTrace (A : H →L[ℂ] K) (u : Fin m → H) (v : Fin m → K)
    (hv : Orthonormal ℂ v) (ha : ∀ i, A (u i) = (singularSeqValue A i : ℂ) • v i)
    (w : ℕ → ℝ) (s : Finset (Fin m)) :
    idealTrace ((testMap u v w s).adjoint.comp A) =
      ↑(∑ i ∈ s, w i * singularSeqValue A i) := by
  have mem (t : Finset (Fin m)) := (idealTrace_cyclic A (testMap u v w t).adjoint
    (.inr (adjMem (memSchatten_finiteRank _ 1 (testFinite u v w t) le_rfl)).1)).1
  induction s using Finset.induction_on with
  | empty =>
    simp [testMap, idealTrace, idealTraceValue,
      ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec.TraceValue]
  | @insert i s hi ih =>
    have e : testMap u v w (insert i s) = testMap u v w {i} + testMap u v w s := by
      simp only [testMap, Finset.sum_insert hi, Finset.sum_singleton]
    rw [e, map_add, add_comp, (idealTrace_add _ _ (mem {i}) (mem s)).2, ih,
      Finset.sum_insert hi, Complex.ofReal_add]
    congr 1
    rw [testMap, Finset.sum_singleton, adjoint_rankOne, rankOne_comp]
    change idealTrace ((innerSL ℂ _).smulRight _) = _
    rw [idealTrace_rankOne, adjoint_inner_left, ha, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv.1 i]
    simp

private lemma testNorm {u : Fin m → H} {v : Fin m → K} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hm : Antitone w)
    {q : ℝ} (hq : 1 ≤ q) (hs : ∑ i ∈ Finset.range m, w i ^ q ≤ 1) :
    schattenNormValue q (testMap u v w Finset.univ) ≤ 1 := by
  let B := testMap u v w Finset.univ
  have hc : IsCompactOperator B := (memSchatten_finiteRank _ q (testFinite u v w _) hq).2.1
  have hp := singularSeq_properties B hc
  have hb (n : ℕ) : singularSeqValue B n ≤ w n := by
    let t := Finset.univ.filter (fun i : Fin m => i.val < n)
    have ht : t.card ≤ n := by
      simpa only [Finset.card_range] using
        (Finset.card_le_card_of_injOn (s := t) (t := Finset.range n) Fin.val
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          Fin.val_injective.injOn)
    rw [singularSeq_best B hc]
    apply (approximationNumber_le_error ℂ H K B (testMap u v w t) (n+1)
      ((testRank u v w t).trans_lt (by exact_mod_cast Nat.lt_succ_of_le ht))).trans
    have he : B - testMap u v w t = testMap u v w (Finset.univ \ t) :=
      sub_eq_iff_eq_add.mpr (Finset.sum_sdiff (Finset.subset_univ t)).symm
    rw [he]
    apply testBound hu hv w _ (hw n)
    intro i hi
    rw [abs_of_nonneg (hw _)]
    apply hm
    exact le_of_not_gt fun h => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hq' := zero_lt_one.trans_le hq
  change (∑' n, singularSeqValue B n ^ q) ^ (1 / q) ≤ (1 : ℝ)
  rw [tsum_eq_sum (s := Finset.range m)]
  · apply Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hp.1 i) q)
      _ (one_div_nonneg.mpr hq'.le)
    exact (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hp.1 i) (hb i) hq'.le).trans hs
  · intro n hn
    have hmn := le_of_not_gt (mt Finset.mem_range.mpr hn)
    have hr : B.toLinearMap.rank ≤ (m : Cardinal) := by
      simpa using testRank u v w Finset.univ
    rw [(hp.2.2.2.1 n).mpr (hr.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hmn)),
      Real.zero_rpow hq'.ne']

private def dualSup (A : H →L[ℂ] K) (N : (H →L[ℂ] K) → ℝ) :=
  ⨆ (B : H →L[ℂ] K) (_ : FiniteDimensional ℂ B.range) (_ : N B ≤ 1),
    ENNReal.ofReal ‖idealTraceValue (B.adjoint.comp A)‖

private lemma aligned (A : H →L[ℂ] K) (hc : IsCompactOperator A)
    (N : (H →L[ℂ] K) → ℝ) (pos : ∀ i : Fin m, 0 < singularSeqValue A i)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∀ (u : Fin m → H) (v : Fin m → K), Orthonormal ℂ u → Orthonormal ℂ v →
      N (testMap u v w Finset.univ) ≤ 1) :
    ENNReal.ofReal (∑ i ∈ Finset.range m, w i * singularSeqValue A i) ≤ dualSup A N := by
  obtain ⟨u,v,hu,hv,ha,_⟩ := singularPairs A hc
  let f : Fin m → {n // 0 < singularSeqValue A n} := fun i => ⟨i,pos i⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg Subtype.val h)
  have H1 := hu.comp f inj
  have H2 := hv.comp f inj
  unfold dualSup
  refine le_iSup_of_le (testMap (u ∘ f) (v ∘ f) w Finset.univ)
    (le_iSup_of_le (testFinite _ _ _ _) (le_iSup_of_le (hn _ _ H1 H2) ?_))
  unfold idealTraceValue
  have h := testTrace A (u ∘ f) (v ∘ f) H2 (fun i => ha (f i)) w Finset.univ
  unfold idealTrace idealTraceValue at h
  rw [h, Fin.sum_univ_eq_sum_range (fun i => w i * singularSeqValue A i),
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i) ((singularSeq_properties A hc).1 i))]

private lemma prefixes (A : H →L[ℂ] K) (hc : IsCompactOperator A)
    {p : ℝ} (hp : 0 < p) (D : ℝ≥0∞)
    (h : ∀ n : ℕ, (∀ i : Fin (n+1), 0 < singularSeqValue A i) →
      ENNReal.ofReal ((∑ i ∈ Finset.range (n+1), singularSeqValue A i ^ p) ^ (1 / p)) ≤ D) :
    schattenENormValue p A ≤ D := by
  unfold schattenENormValue Specs.singularPowerSumValue
  rw [one_div, ENNReal.rpow_inv_le_iff hp, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hn,ha,_⟩ := singularSeq_properties A hc
    rcases (hn n).eq_or_lt with hz|hz
    · rw [Finset.sum_range_succ, ← hz, Real.zero_rpow hp.ne', ENNReal.ofReal_zero, add_zero]
      exact ih
    have ht := h n fun i => hz.trans_le (ha (Nat.le_of_lt_succ i.isLt))
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hn i) p) (one_div_nonneg.mpr hp.le), one_div,
      ENNReal.rpow_inv_le_iff hp, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => Real.rpow_nonneg (hn i) p)] at ht
    exact ht

private lemma weights (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hm : Antitone a)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (he : 1 = 1 / p + 1 / q)
    (hs : 0 < ∑ i ∈ Finset.range m, a i ^ p) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ Antitone w ∧
      (∑ i ∈ Finset.range m, w i ^ q) ≤ 1 ∧
      (∑ i ∈ Finset.range m, w i * a i) = (∑ i ∈ Finset.range m, a i ^ p) ^ (1/p) := by
  let S := ∑ i ∈ Finset.range m, a i ^ p
  have hc : Real.HolderConjugate p q :=
    ⟨by simpa only [one_div, inv_one] using he.symm, zero_lt_one.trans_le hp,
      zero_lt_one.trans_le hq⟩
  have hd : 0 < S ^ (1/q) := Real.rpow_pos_of_pos hs _
  refine ⟨fun i => a i ^ (p-1) / S ^ (1/q), fun i =>
    div_nonneg (Real.rpow_nonneg (ha i) _) hd.le, fun i j hij =>
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (ha j) (hm hij) (sub_nonneg.mpr hp)) hd.le,
    ?_, ?_⟩
  · simp only [Real.div_rpow (Real.rpow_nonneg (ha _) _) hd.le, ← Real.rpow_mul (ha _),
      hc.sub_one_mul_conj, ← Real.rpow_mul (show 0 < S from hs).le,
      one_div_mul_cancel (zero_lt_one.trans_le hq).ne', Real.rpow_one, ← Finset.sum_div]
    exact (div_self hs.ne').le
  · have e (i : ℕ) : a i ^ (p-1) / S ^ (1/q) * a i = a i ^ p / S ^ (1/q) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add_one' (ha i) (by rw [sub_add_cancel]; exact (zero_lt_one.trans_le hp).ne'), sub_add_cancel]
    simp only [e, ← Finset.sum_div]
    have eq : 1/p = 1 - 1/q := by linarith
    rw [eq, Real.rpow_sub hs, Real.rpow_one]

private lemma upper (A : H →L[ℂ] K) (hc : IsCompactOperator A)
    {p : ℝ} (hp : 1 ≤ p) (N : (H →L[ℂ] K) → ℝ)
    (hb : MemSchattenValue p A → ∀ B : H →L[ℂ] K, FiniteDimensional ℂ B.range →
      MemSchattenValue 1 (B.adjoint.comp A) ∧
        schattenNormValue 1 (B.adjoint.comp A) ≤ N B * schattenNormValue p A) :
    dualSup A N ≤ schattenENormValue p A := by
  have hn := (singularSeq_properties A hc).1
  have nn (i : ℕ) := Real.rpow_nonneg (hn i) p
  have hpos := one_div_pos.mpr (zero_lt_one.trans_le hp)
  unfold schattenENormValue
  by_cases h : Specs.singularPowerSumValue p A = ⊤
  · rw [h, ENNReal.top_rpow_of_pos hpos]
    exact le_top
  have hs : Summable (fun i => singularSeqValue A i ^ p) := by
    unfold Specs.singularPowerSumValue at h
    simpa only [ENNReal.toReal_ofReal (nn _)] using ENNReal.summable_toReal h
  unfold Specs.singularPowerSumValue
  rw [← ENNReal.ofReal_tsum_of_nonneg nn hs,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg nn) hpos.le]
  unfold dualSup
  refine iSup_le fun B => iSup_le fun hf => iSup_le fun hB => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hm,hl⟩ := hb ⟨hp,hc,hs⟩ B hf
  exact (idealTrace_bound _ hm).trans (hl.trans
    (mul_le_of_le_one_left (Real.rpow_nonneg (tsum_nonneg nn) _) hB))

theorem schattenTests : Specs.schattenTests := by
  intro H K _ _ _ _ _ _ A p q hp hq he hc
  change schattenENormValue p A = dualSup A (schattenNormValue q)
  apply le_antisymm
  · apply prefixes A hc (zero_lt_one.trans_le hp)
    intro n pos
    obtain ⟨hn,hm,_⟩ := singularSeq_properties A hc
    have hs : 0 < ∑ i ∈ Finset.range (n+1), singularSeqValue A i ^ p :=
      Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos
        (pos ⟨i,Finset.mem_range.mp hi⟩) _) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    obtain ⟨w,hw,ha,hb,eq⟩ := weights _ hn hm hp hq he hs
    rw [← eq]
    exact aligned A hc _ pos w hw fun _ _ hu hv => testNorm hu hv w hw ha hq hb
  · apply upper A hc hp
    intro ha B hf
    obtain ⟨hb,eq⟩ := adjMem (memSchatten_finiteRank B q hf hq)
    have h := schattenHolder B.adjoint A (r := 1) le_rfl
      (by rw [div_one,add_comm]; exact he) hb ha
    rwa [eq] at h

theorem schattenTestsOne : Specs.schattenTestsOne := by
  intro H K _ _ _ _ _ _ A hc
  change schattenENormValue 1 A = dualSup A (fun B => ‖B‖)
  apply le_antisymm
  · apply prefixes A hc zero_lt_one
    intro n pos
    have h := aligned A hc (fun B => ‖B‖) pos (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ hu hv => testBound hu hv _ _ zero_le_one (fun _ _ => abs_one.le))
    simpa only [div_one, Real.rpow_one, one_mul] using h
  · apply upper A hc le_rfl
    intro ha B _
    have h := schattenHolderLeftInfty B.adjoint A (Set.mem_univ _) ha
    unfold Specs.schattenInftyNormValue at h
    rwa [adjoint.norm_map] at h

theorem schattenTestsInfty : Specs.schattenTestsInfty := by
  intro H K _ _ _ _ _ _ A hc
  change ENNReal.ofReal ‖A‖ = dualSup A (schattenNormValue 1)
  apply le_antisymm
  · rcases (norm_nonneg A).eq_or_lt with hz|hz
    · rw [← hz, ENNReal.ofReal_zero]
      exact bot_le
    have pos (i : Fin 1) : 0 < singularSeqValue A i := by
      rw [Subsingleton.elim i 0, Fin.val_zero, singularSeq_zero _ hc]
      exact hz
    have h := aligned A hc (schattenNormValue 1) pos (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ hu hv => testNorm hu hv _ (fun _ => zero_le_one)
        (fun _ _ _ => le_rfl) le_rfl (by simp))
    simpa [singularSeq_zero A hc] using h
  · unfold dualSup
    refine iSup_le fun B => iSup_le fun hf => iSup_le fun hB => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hb,eq⟩ := adjMem (memSchatten_finiteRank B 1 hf le_rfl)
    obtain ⟨hm,hl⟩ := schattenHolderRightInfty B.adjoint A hb (Set.mem_univ _)
    rw [eq] at hl
    exact (idealTrace_bound _ hm).trans (hl.trans (mul_le_of_le_one_left (norm_nonneg A) hB))

end FourVolumeAnalysis.AN09
