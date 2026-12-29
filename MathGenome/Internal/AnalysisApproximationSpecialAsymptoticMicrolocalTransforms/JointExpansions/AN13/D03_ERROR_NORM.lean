import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D03_ERROR_NORM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Scheme
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.DyadicSampling
import Mathlib.Tactic.Abel

open scoped ENNReal NNReal
namespace JointExpansions.AN13
noncomputable section
universe u v

theorem errorSampling : ErrorNormSpec.errorSampling.{u,v} := by
  intro s q
  obtain ⟨C,D,hC,hD,h⟩ := dyadicSampling s.val s.property q
  refine ⟨C,D,hC,hD,?_⟩
  intro K _ X _ _ S f
  exact ⟨schemeError_antitone S f, schemeError_le_norm S f,
    h ⟨_, fun _ _ hn => ENNReal.ofReal_le_ofReal (schemeError_antitone S f hn)⟩⟩

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (s : {s : ℝ // 0 < s}) (q : ScaleExponent)

theorem schemeError_add_le (n : ℕ+) (f g : X) :
    schemeError S (S.κ * n) (f+g) ≤ schemeError S n f + schemeError S n g := by
  rw [← sub_le_iff_le_add]
  apply (Metric.le_infDist ⟨0, S.zero_mem n⟩).2
  intro x hx
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply (Metric.le_infDist ⟨0, S.zero_mem n⟩).2
  intro y hy
  rw [sub_le_iff_le_add']
  refine (Metric.infDist_le_dist_of_mem (S.add_mem n hx hy)).trans ?_
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show f + g - (x+y) = (f-x)+(g-y) by abel]
  exact norm_add_le (f-x) (g-y)

theorem schemeError_smul (n : ℕ+) (c : 𝕜) (f : X) :
    schemeError S n (c • f) = ‖c‖ * schemeError S n f := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, norm_zero, zero_mul]
    exact le_antisymm ((schemeError_le_norm S 0 n).trans_eq (norm_zero))
      Metric.infDist_nonneg
  have hp := norm_pos_iff.mpr hc
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ hp]
    apply (Metric.le_infDist ⟨0, S.zero_mem n⟩).2
    intro x hx
    rw [div_le_iff₀ hp, mul_comm]
    refine (Metric.infDist_le_dist_of_mem (S.smul_mem n c hc hx)).trans ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, dist_eq_norm]
  · apply (Metric.le_infDist ⟨0, S.zero_mem n⟩).2
    intro x hx
    have h := Metric.infDist_le_dist_of_mem (x := f) (S.smul_mem n c⁻¹ (inv_ne_zero hc) hx)
    refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
    rw [dist_eq_norm, ← norm_smul, smul_sub, smul_inv_smul₀ hc, dist_eq_norm]

private lemma weighted_mul (c : ℝ≥0∞) (a : ℕ+ → ℝ≥0∞) :
    weightedEllQ q (fun n => c * a n) = c * weightedEllQ q a := by
  by_cases h : q.val = ⊤
  · rw [weightedEllQ_of_top h, weightedEllQ_of_top h, ENNReal.mul_iSup]
  have hp := ENNReal.toReal_pos q.property.ne' h
  simp only [weightedEllQ, ScaleDataSpec.weightedEllQ, h, ↓reduceIte,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_div_assoc, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le), ENNReal.rpow_rpow_inv hp.ne']

theorem approximationNorm_smul (c : 𝕜) (f : X) :
    approximationNorm S s q (c • f) = ENNReal.ofReal ‖c‖ * approximationNorm S s q f := by
  unfold approximationNorm SchemeSpec.approximationNorm SchemeSpec.errorTerm
  rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _), mul_add]
  congr 1
  rw [← weighted_mul]
  apply congrArg (weightedEllQ q)
  funext n
  have h := schemeError_smul S n c f
  unfold schemeError at h
  rw [h, ENNReal.ofReal_mul (norm_nonneg _), mul_left_comm]

theorem approximationRate : ErrorNormSpec.approximationRate.{u,v} := by
  intro K _ Y _ _ A t r hr f
  let a := fun n : ℕ+ => (n.val : ℝ) ^ t.val * schemeError A n f
  change ENNReal.ofReal ‖f‖ + weightedEllQ r (fun n =>
    (n.val : ℝ≥0∞) ^ t.val * ENNReal.ofReal (schemeError A n f)) < ⊤ ↔ _
  have eq (n : ℕ+) : (n.val : ℝ≥0∞) ^ t.val * ENNReal.ofReal (schemeError A n f) =
      ENNReal.ofReal (a n) := by
    unfold a
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
      (by positivity) t.property.le, ENNReal.ofReal_natCast]
  rw [ENNReal.add_lt_top, and_iff_right ENNReal.ofReal_lt_top, weightedEllQ_of_top hr,
    Asymptotics.isBigO_iff]
  simp only [eq]
  have point (n : ℕ+) (c : ℝ) :
      ‖schemeError A n f‖ ≤ c * ‖(n.val : ℝ) ^ (-t.val)‖ ↔ a n ≤ c := by
    have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
    rw [Real.norm_of_nonneg (show 0 ≤ schemeError A n f from Metric.infDist_nonneg),
      Real.norm_of_nonneg (by positivity), Real.rpow_neg hn.le, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
  constructor
  · intro h
    exact ⟨(⨆ n, ENNReal.ofReal (a n)).toReal, Filter.Eventually.of_forall fun n =>
      (point n _).2 ((ENNReal.ofReal_le_iff_le_toReal h.ne).1
        (le_iSup (fun i => ENNReal.ofReal (a i)) n))⟩
  · rintro ⟨c,h⟩
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
    refine lt_of_le_of_lt (b := ENNReal.ofReal (max c ((N.val : ℝ) ^ t.val * ‖f‖)))
      (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
    rcases le_total N n with hn|hn
    · exact le_max_of_le_left ((point n c).1 (hN n hn))
    · apply le_max_of_le_right
      exact mul_le_mul (Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (show n.val ≤ N.val from hn)) t.property.le)
        (schemeError_le_norm A f n) Metric.infDist_nonneg (by positivity)

private lemma shifted_bound (b : ℕ) (K : ℝ≥0∞) (hk : K ≠ ⊤) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (x y z : ℕ → ℝ≥0∞) (T : ℝ≥0∞),
      ellQ q x ≤ T → ellQ q y ≤ T →
      (∀ i, i < b → z i ≤ K * T) →
      (∀ i, z (i+b) ≤ K * (x i + y i)) → ellQ q z ≤ L * T := by
  by_cases h : q.val = ⊤
  · refine ⟨K+K, by finiteness, ?_⟩
    intro x y z T hx hy h₀ h₁
    rw [ellQ_of_top h] at hx hy ⊢
    rw [add_mul]
    apply iSup_le
    intro i
    rcases lt_or_ge i b with hi|hi
    · exact (h₀ i hi).trans le_self_add
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← mul_add]
    exact (h₁ j).trans (mul_le_mul_right (add_le_add
      ((le_iSup x j).trans hx) ((le_iSup y j).trans hy)) _)
  let p := q.val.toReal
  have hp : 0 < p := ENNReal.toReal_pos q.property.ne' h
  let A := K ^ p * (2 : ℝ≥0∞) ^ p
  let B := b * K ^ p + (A + A)
  have hB : B ≠ ⊤ := by
    have hK := ENNReal.rpow_ne_top_of_nonneg hp.le hk
    have h2 := ENNReal.rpow_ne_top_of_nonneg hp.le (show (2 : ℝ≥0∞) ≠ ⊤ by finiteness)
    unfold B A
    finiteness
  refine ⟨B ^ p⁻¹, ENNReal.rpow_ne_top_of_nonneg (by positivity) hB, ?_⟩
  intro x y z T hx hy h₀ h₁
  have bound (w : ℕ → ℝ≥0∞) (hw : ellQ q w ≤ T) : (∑' i, w i ^ p) ≤ T ^ p := by
    change (if q.val = ⊤ then ⨆ i, w i else (∑' i, w i ^ p) ^ p⁻¹) ≤ T at hw
    rw [ite_eq_right h] at hw
    simpa only [ENNReal.rpow_inv_rpow hp.ne'] using ENNReal.rpow_le_rpow hw hp.le
  change (if q.val = ⊤ then ⨆ i, z i else (∑' i, z i ^ p) ^ p⁻¹) ≤ _
  rw [ite_eq_right h]
  suffices e : (∑' i, z i ^ p) ≤ B * T ^ p by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
      ENNReal.rpow_rpow_inv hp.ne'] using ENNReal.rpow_le_rpow e (inv_nonneg.mpr hp.le)
  rw [← Summable.sum_add_tsum_nat_add' (f := fun i => z i ^ p) (k := b) ENNReal.summable]
  unfold B
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ Finset.range b, (K * T) ^ p :=
        Finset.sum_le_sum fun i hi => ENNReal.rpow_le_rpow (h₀ i (Finset.mem_range.mp hi)) hp.le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc]
  · rw [add_mul, ← mul_add]
    refine le_trans ?_ (mul_le_mul_right (add_le_add (bound x hx) (bound y hy)) A)
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    refine (ENNReal.rpow_le_rpow (h₁ i) hp.le).trans ?_
    unfold A
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc]
    exact mul_le_mul_right (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le) _

private def sampleError (f : X) (i : ℕ) :=
  ((2 : ℝ≥0∞) ^ i) ^ s.val * ENNReal.ofReal (schemeError S (2 ^ i) f)

private lemma sample_shift {b : ℕ} (hb : S.κ ≤ 2 ^ b) (f g : X) (i : ℕ) :
    sampleError S s (f+g) (i+b) ≤
      ((2 : ℝ≥0∞) ^ b) ^ s.val * (sampleError S s f i + sampleError S s g i) := by
  have he : schemeError S (2 ^ (i+b)) (f+g) ≤
      schemeError S (2 ^ i) f + schemeError S (2 ^ i) g := by
    apply le_trans _ (schemeError_add_le S (2 ^ i) f g)
    apply schemeError_antitone
    rw [add_comm i, pow_add]
    exact mul_le_mul_left hb _
  unfold sampleError
  rw [add_comm i, pow_add, ENNReal.mul_rpow_of_nonneg _ _ s.property.le, mul_assoc,
    ← mul_add]
  rw [add_comm i] at he
  exact mul_le_mul_right (mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le) _) _

private lemma full_triangle :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ f g : X, approximationNorm S s q (f+g) ≤
      R * (approximationNorm S s q f + approximationNorm S s q g) := by
  obtain ⟨C,D,_,_,h⟩ := errorSampling.{u,v} s q
  let b := S.κ.val
  have hb : S.κ ≤ 2 ^ b := by
    change b ≤ (2 ^ b : ℕ+).val
    simpa using (Nat.lt_two_pow_self (n := b)).le
  let K := ((2 : ℝ≥0∞) ^ b) ^ s.val
  have hk : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg s.property.le (by finiteness)
  obtain ⟨L,hL,hshift⟩ := shifted_bound q b K hk
  let R : ℝ≥0∞ := 1 + C * L * (1 + (D : ℝ≥0∞))
  have hR : R ≠ ⊤ := by unfold R; finiteness
  refine ⟨R.toNNReal, ENNReal.toNNReal_pos (by unfold R; positivity) hR, ?_⟩
  intro f g
  let F := approximationNorm S s q
  let U := F f + F g
  let T := (1 + (D : ℝ≥0∞)) * U
  have hu : U ≤ T := by
    unfold T
    rw [add_mul, one_mul]
    exact le_self_add
  have hn : ENNReal.ofReal ‖f+g‖ ≤ U := by
    refine ((ENNReal.ofReal_le_ofReal (norm_add_le f g)).trans ENNReal.ofReal_add_le).trans ?_
    exact add_le_add (show ENNReal.ofReal ‖f‖ ≤ F f from le_self_add)
      (show ENNReal.ofReal ‖g‖ ≤ F g from le_self_add)
  have aux (w : X) (hw : F w ≤ U) : ellQ q (sampleError S s w) ≤ T := by
    have hl : errorTerm S s q w ≤ F w := le_add_self
    exact (h S w).2.2.2.trans (mul_le_mul' le_add_self (hl.trans hw))
  have hz : ellQ q (sampleError S s (f+g)) ≤ L * T := by
    refine hshift _ _ _ _ (aux f le_self_add) (aux g le_add_self) ?_
      (sample_shift S s hb f g)
    intro i hi
    exact mul_le_mul' (ENNReal.rpow_le_rpow
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hi.le) s.property.le)
      ((ENNReal.ofReal_le_ofReal (schemeError_le_norm S (f+g) _)).trans (hn.trans hu))
  rw [ENNReal.coe_toNNReal hR]
  change ENNReal.ofReal ‖f+g‖ + errorTerm S s q (f+g) ≤ R * U
  unfold R
  rw [add_mul, one_mul, mul_assoc, mul_assoc]
  exact add_le_add hn ((h S (f+g)).2.2.1.trans (mul_le_mul_right hz _))

theorem approximationQuasiNorm : ErrorNormSpec.approximationQuasiNorm.{u,v} := by
  intro K _ Y _ _ A t r
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using approximationNorm_smul A t r (0 : K) (0 : Y)
  · intro f _ hf
    have hz : ENNReal.ofReal ‖f‖ ≤ SchemeSpec.approximationNorm A t r f := le_self_add
    exact norm_eq_zero.mp (le_antisymm ((ENNReal.ofReal_le_iff_le_toReal
      ENNReal.zero_ne_top).mp (hz.trans_eq hf) |>.trans_eq ENNReal.toReal_zero) (norm_nonneg _))
  · intro c f hf
    refine ⟨?_, approximationNorm_smul A t r c f⟩
    change approximationNorm A t r (c • f) < ⊤
    rw [approximationNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  · obtain ⟨R,hR,h⟩ := full_triangle A t r
    refine ⟨R,hR,?_⟩
    intro f hf g hg
    exact ⟨lt_of_le_of_lt (h f g) (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨hf,hg⟩)), h f g⟩

end
end JointExpansions.AN13
