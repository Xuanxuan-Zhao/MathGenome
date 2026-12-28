import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealTests
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealBanach
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumeAnalysis.AN09
open Filter Topology ContinuousLinearMap
open FourVolumeAnalysis.AN09.Specs (MemSchattenValue schattenNormValue schattenENormValue singularSeqValue)
open scoped ENNReal
open private adjMem from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealTests

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {p : ℝ}

private def traceTest (B : H →L[ℂ] K) (hf : FiniteDimensional ℂ B.range) :
    (H →L[ℂ] K) →L[ℂ] ℂ := by
  have hb := (adjMem (memSchatten_finiteRank B 1 hf le_rfl)).1
  have ht (A : H →L[ℂ] K) := schattenHolderRightInfty B.adjoint A hb (Set.mem_univ _)
  let L : (H →L[ℂ] K) →ₗ[ℂ] ℂ :=
    { toFun := fun A => idealTrace (B.adjoint.comp A)
      map_add' := fun A D => by
        rw [comp_add]
        exact (idealTrace_add _ _ (ht A).1 (ht D).1).2
      map_smul' := fun c A => by
        rw [comp_smul]
        exact (idealTrace_smul c _ (ht A).1).2 }
  exact L.mkContinuous (schattenNormValue 1 B.adjoint) fun A =>
    (idealTrace_bound _ (ht A).1).trans (ht A).2

private lemma normNN {A : H →L[ℂ] K} (ha : MemSchattenValue p A) :
    0 ≤ schattenNormValue p A :=
  Real.rpow_nonneg (tsum_nonneg fun i =>
    Real.rpow_nonneg ((singularSeq_properties A ha.2.1).1 i) _) _

private lemma finiteBound (A : H →L[ℂ] K) (hp : 1 ≤ p) (hc : IsCompactOperator A)
    {C : ℝ} (hC : 0 ≤ C) :
    schattenENormValue p A ≤ ENNReal.ofReal C ↔
    MemSchattenValue p A ∧ schattenNormValue p A ≤ C := by
  have nn (i : ℕ) := Real.rpow_nonneg ((singularSeq_properties A hc).1 i) p
  have pos := one_div_pos.mpr (zero_lt_one.trans_le hp)
  have eq (ha : MemSchattenValue p A) :
      schattenENormValue p A = ENNReal.ofReal (schattenNormValue p A) := by
    unfold schattenENormValue Specs.singularPowerSumValue schattenNormValue
    rw [← ENNReal.ofReal_tsum_of_nonneg nn ha.2.2,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg nn) pos.le]
  constructor
  · intro h
    have ht : Specs.singularPowerSumValue p A ≠ ⊤ := by
      intro e
      unfold schattenENormValue at h
      rw [e, ENNReal.top_rpow_of_pos pos] at h
      exact ENNReal.ofReal_ne_top (top_unique h)
    have ha : MemSchattenValue p A := by
      refine ⟨hp,hc,?_⟩
      unfold Specs.singularPowerSumValue at ht
      simpa only [ENNReal.toReal_ofReal (nn _)] using ENNReal.summable_toReal ht
    rw [eq ha] at h
    exact ⟨ha,(ENNReal.ofReal_le_ofReal_iff hC).mp h⟩
  · rintro ⟨ha,h⟩
    rw [eq ha]
    exact ENNReal.ofReal_le_ofReal h

private lemma testCriterion (hp : 1 ≤ p) :
    ∃ N : (H →L[ℂ] K) → ℝ, ∀ A : H →L[ℂ] K, IsCompactOperator A →
      ∀ C : ℝ, 0 ≤ C →
      (MemSchattenValue p A ∧ schattenNormValue p A ≤ C ↔
        ∀ B : H →L[ℂ] K, ∀ hf : FiniteDimensional ℂ B.range, N B ≤ 1 →
          ‖traceTest B hf A‖ ≤ C) := by
  obtain ⟨N,hN⟩ : ∃ N : (H →L[ℂ] K) → ℝ, ∀ A : H →L[ℂ] K, IsCompactOperator A →
      schattenENormValue p A =
        ⨆ (B : H →L[ℂ] K) (_ : FiniteDimensional ℂ B.range) (_ : N B ≤ 1),
          ENNReal.ofReal ‖idealTrace (B.adjoint.comp A)‖ := by
    rcases hp.eq_or_lt with h|h
    · subst p
      exact ⟨fun B => ‖B‖,fun A => schattenTestsOne A⟩
    have hc := Real.HolderConjugate.conjExponent h
    exact ⟨schattenNormValue (Real.conjExponent p),fun A => schattenTests A hp
      (Real.holderConjugate_iff.mp hc.symm).1.le
      (by simpa only [one_div] using (Real.holderConjugate_iff.mp hc).2.symm)⟩
  refine ⟨N, fun A ha C hC => ?_⟩
  rw [← finiteBound A hp ha hC, hN A ha]
  simp only [iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]
  exact Iff.rfl


theorem schattenZero : Specs.schattenZero := by
  intro H K _ _ _ _ _ _ p hp
  obtain ⟨N,t⟩ := testCriterion (H := H) (K := K) hp
  have hc : IsCompactOperator (0 : H →L[ℂ] K) := by
    exact isCompactOperator_zero
  obtain ⟨h,e⟩ := (t 0 hc 0 le_rfl).mpr (by intros; simp)
  exact ⟨h,le_antisymm e (normNN h)⟩

theorem schattenAdd : Specs.schattenAdd := by
  intro H K _ _ _ _ _ _ p A D ha hd
  obtain ⟨N,t⟩ := testCriterion (H := H) (K := K) ha.1
  apply (t _ (ha.2.1.add hd.2.1) _ (add_nonneg (normNN ha) (normNN hd))).mpr
  intro B hf hb
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((t A ha.2.1 _ (normNN ha)).mp ⟨ha,le_rfl⟩ B hf hb)
    ((t D hd.2.1 _ (normNN hd)).mp ⟨hd,le_rfl⟩ B hf hb))

private lemma smulLe (c : ℂ) (A : H →L[ℂ] K) (ha : MemSchattenValue p A) :
    MemSchattenValue p (c • A) ∧ schattenNormValue p (c • A) ≤ ‖c‖ * schattenNormValue p A := by
  obtain ⟨N,t⟩ := testCriterion (H := H) (K := K) ha.1
  apply (t _ (ha.2.1.smul c) _ (mul_nonneg (norm_nonneg c) (normNN ha))).mpr
  intro B hf hb
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left ((t A ha.2.1 _ (normNN ha)).mp ⟨ha,le_rfl⟩ B hf hb)
    (norm_nonneg c)

theorem schattenSmul : Specs.schattenSmul := by
  intro H K _ _ _ _ _ _ p c A ha
  obtain ⟨hm,h⟩ := smulLe c A ha
  refine ⟨hm,le_antisymm h ?_⟩
  by_cases hc : c = 0
  · rw [hc,norm_zero,zero_mul]
    subst c
    exact normNN hm
  have e := (smulLe c⁻¹ _ hm).2
  rw [inv_smul_smul₀ hc,norm_inv] at e
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp e

theorem schattenNormBounds : Specs.schattenNormBounds := by
  intro H K _ _ _ _ _ _ p A ha
  have hp := zero_lt_one.trans_le ha.1
  have nn (i : ℕ) := Real.rpow_nonneg ((singularSeq_properties A ha.2.1).1 i) p
  have h : ‖A‖ ≤ schattenNormValue p A := by
    have e := ha.2.2.le_tsum 0 (fun i _ => nn i)
    have h0 := Real.rpow_le_rpow (nn 0) e (one_div_nonneg.mpr hp.le)
    change (singularSeqValue A 0 ^ p) ^ (1 / p) ≤ schattenNormValue p A at h0
    rwa [singularSeq_zero A ha.2.1, ← Real.rpow_mul (norm_nonneg A),
      mul_one_div_cancel hp.ne',Real.rpow_one] at h0
  refine ⟨h, fun e => norm_le_zero_iff.mp (h.trans_eq e), ?_⟩
  intro e
  subst A
  exact (schattenZero ha.1).2

theorem schattenSub (A D : H →L[ℂ] K) (ha : MemSchattenValue p A)
    (hd : MemSchattenValue p D) : MemSchattenValue p (A - D) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (schattenAdd A _ ha (schattenSmul (-1) D hd).1).1

theorem schattenEndpointsComplete : Specs.schattenEndpointsComplete := by
  intro H K _ _ _ _ _ _
  constructor
  · change IsComplete {A : H →L[ℂ] K | IsCompactOperator A}
    exact isClosed_setOfPred_isCompactOperator.isComplete
  · exact isComplete_univ

theorem schattenComplete : Specs.schattenComplete := by
  intro H K _ _ _ _ _ _ p A ha h
  have hc : CauchySeq A := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (schattenNormBounds _ (schattenSub _ _ (ha m) (ha n))).1.trans_lt (hN m hm n hn)
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete hc
  have ht := isCompactOperator_of_tendsto hT (Eventually.of_forall fun n => (ha n).2.1)
  obtain ⟨W,t⟩ := testCriterion (H := H) (K := K) (ha 0).1
  have bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in atTop,
      MemSchattenValue p (A m - T) ∧ schattenNormValue p (A m - T) ≤ ε := by
    obtain ⟨N,hN⟩ := h ε hε
    filter_upwards [eventually_ge_atTop N] with m hm
    apply (t _ ((ha m).2.1.sub ht) ε hε.le).mpr
    intro B hf hb
    have lim := ((traceTest B hf).continuous.tendsto (A m - T)).comp
      ((tendsto_const_nhds (x := A m)).sub hT)
    apply le_of_tendsto lim.norm
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (t _ ((ha m).2.1.sub (ha n).2.1) ε hε.le).mp
      ⟨schattenSub _ _ (ha m) (ha n),(hN m hm n hn).le⟩ B hf hb
  obtain ⟨m,hm,_⟩ := (bound 1 zero_lt_one).exists
  refine ⟨T, ?_, hT, ?_⟩
  · simpa only [sub_sub_cancel] using schattenSub _ _ (ha m) hm
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [bound (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (normNN hn.1)]
    exact hn.2.trans_lt (half_lt_self hε)

end FourVolumeAnalysis.AN09
