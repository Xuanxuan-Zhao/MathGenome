import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SlowDiagonal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Approximable
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointAnalysis.AN08.SlowDiagonal
open Filter Topology Summing Finset
variable {K : Type} [RCLike K] {n : ℕ} {p : ℝ}

private lemma constantRoot (hp : 0 < p) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ((n : ℝ) * a ^ p) ^ (1 / p) = (n : ℝ) ^ (1 / p) * a := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha,
    mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma upper (hp : 1 ≤ p) (hn : 0 < n) (x : H K) (hx : ‖x‖ ≤ 1) :
    (∑ i ∈ range n, ‖x i‖ ^ p) ^ (1 / p) ≤ (n : ℝ) ^ max (1 / p - 1 / 2) 0 := by
  have hp' : 0 < p := by linarith
  have hn' : 0 < (n : ℝ) := by positivity
  have hs : (∑ i ∈ range n, ‖x i‖ ^ (2 : ℝ)) ≤ 1 := by
    have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x (range n)
    rw [ENNReal.toReal_ofNat] at h
    exact h.trans ((Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num)).trans_eq (Real.one_rpow _))
  rcases le_total p 2 with h|h
  · have hj := (Real.concaveOn_rpow (p := p / 2) (by positivity) (by linarith)).le_map_sum
      (t := range n) (w := fun _ => (n : ℝ)⁻¹) (p := fun i => ‖x i‖ ^ (2 : ℝ))
      (fun _ _ => by positivity) (by simp [hn.ne']) (fun _ _ => Set.mem_Ici.mpr (by positivity))
    simp only [smul_eq_mul, ← mul_sum, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hj
    have hb := hj.trans (Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_right (by positivity) hs) (by positivity))
    rw [inv_mul_le_iff₀ hn'] at hb
    have he : (n : ℝ)⁻¹ ^ (p / 2) = ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ p := by
      rw [Real.inv_rpow hn'.le, ← Real.rpow_neg hn'.le, ← Real.rpow_mul hn'.le]
      congr 1
      ring
    rw [he] at hb
    refine (Real.rpow_le_rpow (by positivity) hb (by positivity : 0 ≤ 1/p)).trans ?_
    rw [constantRoot hp' n (by positivity), ← Real.rpow_add hn', ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left _ _)
  · rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) h)), Real.rpow_zero]
    apply Real.rpow_le_one (by positivity) _ (by positivity)
    refine le_trans (sum_le_sum fun i _ => ?_) hs
    by_cases hi : ‖x i‖ = 0
    · simp [hi, Real.zero_rpow hp'.ne']
    exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi))
      ((lp.norm_apply_le_norm (by norm_num) x i).trans hx) h

private lemma dualList (p : ℝ) (n : ℕ) (x : H K) :
    listNorm p ((InnerProductSpace.toDual K (H K) x) ∘ units K n) =
    (∑ i ∈ range n, ‖x i‖ ^ p) ^ (1 / p) := by
  unfold listNorm
  rw [← Fin.sum_univ_eq_sum_range (fun i => ‖x i‖ ^ p)]
  simp [units, InnerProductSpace.toDual_apply_apply, lp.inner_single_right, RCLike.inner_apply]

theorem weakUnits : Spec.weakUnits := by
  intro K _ p hp n hn
  have hp' : 0 < p := by linarith
  have hn' : 0 < (n : ℝ) := by positivity
  have hl := (weakNorm_bounds K hp (units K n)).2.2.1
  change weakNorm K p (units K n) = _
  apply le_antisymm
  · apply hl.2
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual K (H K)).surjective φ
    rw [dualList]
    exact upper hp hn x (by simpa using hφ)
  have lower (x : H K) (hx : ‖x‖ ≤ 1) :
      (∑ i ∈ range n, ‖x i‖ ^ p) ^ (1/p) ≤ weakNorm K p (units K n) :=
    hl.1 ⟨InnerProductSpace.toDual K (H K) x, by simpa using hx, dualList p n x⟩
  rcases le_total 0 (1/p - 1/2) with h|h
  · rw [max_eq_left h]
    let a := (n : ℝ) ^ (-(1/2 : ℝ))
    have ha : 0 ≤ a := by unfold a; positivity
    let x : H K := ∑ i ∈ range n, lp.single (E := fun _ : ℕ => K) 2 i (a : K)
    have hx : ‖x‖ ≤ 1 := by
      have he := lp.norm_sum_single (p := 2) (E := fun _ : ℕ => K)
        (by norm_num) (fun _ => (a : K)) (range n)
      simp only [ENNReal.toReal_ofNat, RCLike.norm_ofReal, abs_of_nonneg ha, sum_const,
        card_range, nsmul_eq_mul] at he
      change ‖x‖ ^ (2 : ℝ) = (n : ℝ) * a ^ (2 : ℝ) at he
      unfold a at he
      rw [← Real.rpow_mul hn'.le, show -(1/2 : ℝ) * 2 = -1 by norm_num,
        Real.rpow_neg_one, mul_inv_cancel₀ hn'.ne', Real.rpow_two] at he
      nlinarith [norm_nonneg x]
    have hi (i : ℕ) (hi : i ∈ range n) : ‖x i‖ = a := by
      simp only [x, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply]
      rw [sum_pi_single i (fun _ : ℕ => (a : K)), ite_eq_left hi, RCLike.norm_ofReal, abs_of_nonneg ha]
    have e := lower x hx
    rw [sum_congr rfl (fun i hi' => congrArg (fun z : ℝ => z ^ p) (hi i hi')),
      sum_const, card_range, nsmul_eq_mul, constantRoot hp' n ha] at e
    rwa [sub_eq_add_neg, Real.rpow_add hn']
  · rw [max_eq_right h, Real.rpow_zero]
    let x : H K := lp.single 2 0 1
    have hx : ‖x‖ = 1 := by rw [lp.norm_single (by norm_num : 0 < (2 : ENNReal)), norm_one]
    refine le_trans ?_ (lower x hx.le)
    apply Real.one_le_rpow _ (by positivity)
    have he := single_le_sum (f := fun i : ℕ => ‖x i‖ ^ p)
      (fun _ _ => by positivity) (mem_range.mpr hn)
    simpa [x] using he

private lemma wpos (i : ℕ) : 0 < weight i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])))

private lemma anti : Antitone weight := by
  intro i j hij
  unfold weight
  exact inv_anti₀ (Real.sqrt_pos.mpr
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])))
    (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by gcongr)))

private lemma wlim : Tendsto weight atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp h)).inv_tendsto_atTop

private lemma tailExists (K : Type) [RCLike K] (n : ℕ) :
    ∃ R : H K →L[K] H K, ‖R‖ ≤ weight n ∧
      ∀ x i, R x i = if i < n then 0 else (weight i : K) * x i := by
  let A : ℕ → K →L[K] K := fun i =>
    if i < n then 0 else (weight i : K) • ContinuousLinearMap.id K K
  have hb (i : ℕ) : ‖A i‖ ≤ weight n := by
    unfold A
    split_ifs with h
    · simpa using (wpos n).le
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (wpos i), ContinuousLinearMap.norm_id, mul_one]
    exact anti (le_of_not_gt h)
  refine ⟨lp.mapCLM 2 A (wpos n).le hb, lp.norm_mapCLM_le 2 A (wpos n).le hb, ?_⟩
  intro x i
  change A i (x i) = _
  by_cases h : i < n <;> simp [A, h]

private lemma cutoffRank (F : H K →L[K] H K) (n : ℕ)
    (hf : ∀ x i, n ≤ i → F x i = 0) : F ∈ finiteRank K (H K) (H K) := by
  let e : ℕ → H K := fun i => lp.single 2 i 1
  let S := Submodule.span K (e '' (range n : Set ℕ))
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K ((range n).finite_toSet.image e)
  rw [mem_finiteRank_iff]
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  rintro _ ⟨x, rfl⟩
  change F x ∈ S
  have h : F x = ∑ i ∈ range n, F x i • e i := by
    apply lp.ext
    funext j
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e, lp.coeFn_single]
    rw [sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj
      simp [hf x j (le_of_not_gt (mt mem_range.mpr hj))]
  rw [h]
  exact S.sum_mem fun i hi => S.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private lemma imageLower (T : H K →L[K] H K)
    (ht : ∀ x i, T x i = (weight i : K) * x i)
    (hp : 1 ≤ p) (hn : 0 < n) :
    (n : ℝ) ^ (1 / p) / Real.sqrt (Real.log ((n : ℝ) + 1)) ≤
      listNorm p (T ∘ units K n) := by
  have hp' : 0 < p := by linarith
  have hw : weight (n-1) = (Real.sqrt (Real.log ((n : ℝ) + 1)))⁻¹ := by
    unfold weight
    rw [Nat.cast_sub hn, Nat.cast_one, show (n : ℝ) - 1 + 2 = n + 1 by ring]
  rw [div_eq_mul_inv, ← hw, ← constantRoot hp' n (wpos _).le]
  unfold listNorm
  have hwpos := wpos (n-1)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [show (n : ℝ) * weight (n-1) ^ p = ∑ _ : Fin n, weight (n-1) ^ p by simp]
  apply sum_le_sum
  intro i _
  apply Real.rpow_le_rpow (wpos _).le _ hp'.le
  refine (anti (show i.val ≤ n-1 by omega)).trans ?_
  have h := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (T (units K n i)) i.val
  rw [ht] at h
  simpa [units, abs_of_pos (wpos _)] using h

private lemma growth {s C : ℝ} (hs : 0 < s) :
    ∃ n : ℕ, 0 < n ∧ C * Real.sqrt (Real.log ((n : ℝ) + 1)) < (n : ℝ) ^ s := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop (1/2) hs).tendsto_div_nhds_zero.comp ht).const_mul
    (C * (2 : ℝ) ^ s)
  rw [mul_zero] at h
  obtain ⟨n, hn, e⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds zero_lt_one))).exists
  change C * (2 : ℝ) ^ s * (Real.log ((n : ℝ)+1) ^ (1/2 : ℝ) / ((n : ℝ)+1)^s) < 1 at e
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_right_comm] at e
  refine ⟨n, hn, ?_⟩
  rw [Real.sqrt_eq_rpow]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := e.trans_le (Real.rpow_le_rpow (by positivity)
    (show (n : ℝ) + 1 ≤ n * 2 by linarith) hs.le)
  rw [Real.mul_rpow (by positivity) (by positivity)] at he
  exact lt_of_mul_lt_mul_right he (by positivity)

private lemma failure (T : H K →L[K] H K) (hp : 1 ≤ p)
    (hl : ∀ n : ℕ, 0 < n → (n : ℝ) ^ (1 / p) / Real.sqrt (Real.log ((n : ℝ) + 1)) ≤
      listNorm p (T ∘ units K n)) : ¬ AbsolutelySumming p T := by
  rintro ⟨C, _, hC⟩
  have hp' : 0 < p := by linarith
  let b := max (1 / p - 1 / 2) 0
  have hs : 0 < 1 / p - b := sub_pos.mpr (max_lt (by linarith) (by positivity))
  obtain ⟨n, hn, he⟩ := growth (C := C) hs
  have hn' : 0 < (n : ℝ) := by positivity
  have h := (hl n hn).trans (hC n (units K n))
  have hw : weakNorm K p (units K n) = (n : ℝ) ^ b := weakUnits K p hp n hn
  rw [hw, div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos (by linarith))), mul_right_comm] at h
  rw [Real.rpow_sub hn', lt_div_iff₀ (by positivity)] at he
  exact he.not_ge h

theorem exampleOperator : Spec.exampleOperator := by
  intro K _
  choose R hr he using tailExists K
  let T := R 0
  have ht (x : H K) (i : ℕ) : T x i = (weight i : K) * x i := by
    simp [T, he]
  let F := fun n => T - R n
  have hf (n : ℕ) (x : H K) (i : ℕ) : F n x i = if i < n then T x i else 0 := by
    change T x i - R n x i = _
    rw [ht, he n]
    split <;> simp
  have hrank (n : ℕ) : F n ∈ finiteRank K (H K) (H K) :=
    cutoffRank _ n fun x i hi => by rw [hf, ite_eq_right (not_lt.mpr hi)]
  have hzero : Tendsto R atTop (𝓝 0) := squeeze_zero_norm hr wlim
  have hlim : Tendsto F atTop (𝓝 T) := by
    simpa [F] using (tendsto_const_nhds (x := T)).sub hzero
  have ha : T ∈ approximable K (H K) (H K) :=
    (isClosed_approximable K (H K) (H K)).mem_of_tendsto hlim
      (Eventually.of_forall fun n => finiteRank_le_approximable K _ _ (hrank n))
  refine ⟨T, F, ht, hf, hrank, hlim, ha, ?_⟩
  intro p hp
  exact ⟨fun _ hn => imageLower T ht hp hn, failure T hp fun _ hn => imageLower T ht hp hn⟩

end JointAnalysis.AN08.SlowDiagonal
