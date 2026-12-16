import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.ThinPrefix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

open Filter Finset
open scoped Topology

namespace ShiftLimits.ThinPrefix
open ThinPrefixSpec

private theorem mem_interval {A B : ℝ} {n : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    n ∈ interval A B ↔ A < (n : ℝ) ∧ (n : ℝ) ≤ B := by
  simp [interval, Nat.floor_lt hA, Nat.le_floor_iff hB]

private theorem interval_subset {A B C : ℝ} (hAB : A ≤ B) :
    interval B C ⊆ interval A C := by
  intro n hn
  simp only [interval, Finset.mem_Ioc] at *
  exact ⟨(Nat.floor_mono hAB).trans_lt hn.1, hn.2⟩

private theorem ordinary_last_half_eq (N : ℝ) (hN : 0 < N) :
    ordinaryMean (lastHalf N) N = ((⌊N⌋₊ : ℝ) - ⌊N / 2⌋₊) / N := by
  have hsub : interval (N / 2) N ⊆ interval 0 N :=
    interval_subset (by linarith)
  unfold ordinaryMean lastHalf
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, interval, Nat.card_Ioc]
  rw [Nat.cast_sub (Nat.floor_mono (by linarith : N / 2 ≤ N))]

theorem lastHalfOrdinary : ThinPrefixSpec.lastHalfOrdinary := by
  intro N hpos
  have hb := Nat.zero_le_self_sub_floor hpos.le
  have ha := Nat.zero_le_self_sub_floor (show 0 ≤ N / 2 by positivity)
  have hb' := Nat.self_sub_floor_lt_one N
  have ha' := Nat.self_sub_floor_lt_one (N / 2)
  rw [ordinary_last_half_eq N hpos]
  have he : ((⌊N⌋₊ : ℝ) - ⌊N / 2⌋₊) / N - 1 / 2 =
      (((⌊N⌋₊ : ℝ) - ⌊N / 2⌋₊) - N / 2) / N := by
    field_simp
  rw [he, abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos, abs_le]
  constructor <;> linarith

private theorem scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

private theorem index_le_scale (j : ℕ) : j ≤ scale j :=
  (Nat.lt_two_pow_self (n := j)).le.trans (Nat.lt_two_pow_self (n := 2 ^ j)).le

theorem largePrefixes : ThinPrefixSpec.largePrefixes := by
  intro j hj
  let s := scale j
  have hs : 0 < s := scale_pos j
  have hsub : Finset.Ioc s (2 * s) ⊆ interval 0 ((2 * s : ℕ) : ℝ) := by
    intro n hn
    simp only [interval, Nat.floor_zero, Nat.floor_natCast, Finset.mem_Ioc] at *
    omega
  have hnonneg (n : ℕ) : 0 ≤ thinIndicator n := by
    unfold thinIndicator
    split <;> norm_num
  have hsum : (s : ℝ) ≤ ∑ n ∈ interval 0 ((2 * s : ℕ) : ℝ), thinIndicator n := by
    calc
      (s : ℝ) = ∑ _n ∈ Finset.Ioc s (2 * s), (1 : ℝ) := by
        simp [Nat.card_Ioc, show 2 * s - s = s by omega]
      _ = ∑ n ∈ Finset.Ioc s (2 * s), thinIndicator n := by
        apply Finset.sum_congr rfl
        intro n hn
        have hex : ∃ k : ℕ, 1 ≤ k ∧ n ∈ Finset.Ioc (scale k) (2 * scale k) :=
          ⟨j, hj, hn⟩
        simp only [thinIndicator, ite_eq_left hex]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hnonneg n)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  change (1 / 2 : ℝ) ≤ ordinaryMean thinIndicator ((2 * s : ℕ) : ℝ)
  rw [ordinaryMean, le_div_iff₀ (by positivity)]
  convert hsum using 1
  push_cast
  ring

private theorem mem_meeting {X W : ℝ} {j : ℕ} (hX : 0 ≤ X) :
    j ∈ meetingIndices X W ↔ 1 ≤ j ∧ (scale j : ℝ) < X ∧
      X / W < (2 * scale j : ℕ) := by
  classical
  simp only [meetingIndices, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro ⟨hj, hx, hl⟩
    exact ⟨⟨hj, (Nat.le_floor_iff hX).mpr
      ((show (j : ℝ) ≤ (scale j : ℝ) by exact_mod_cast index_le_scale j).trans hx.le)⟩,
      hx, hl⟩

theorem meetingIndicesExact : ThinPrefixSpec.meetingIndicesExact := by
  intro X W j hW hWX
  have hX : 0 < X := by linarith
  have hwin : X / W < X := by
    rw [div_lt_iff₀ (by linarith : 0 < W)]
    nlinarith
  have hs : 0 < (scale j : ℝ) := by exact_mod_cast scale_pos j
  have hblock : (scale j : ℝ) < (2 * scale j : ℕ) := by
    push_cast
    linarith
  rw [mem_meeting hX.le]
  constructor
  · rintro ⟨hj, hu, hl⟩
    refine ⟨hj, min X ((2 * scale j : ℕ) : ℝ), ⟨?_, min_le_left ..⟩,
      ⟨?_, min_le_right ..⟩⟩
    · exact lt_min hwin hl
    · exact lt_min hu hblock
  · rintro ⟨hj, x, ⟨hl, hxu⟩, ⟨hxl, hu⟩⟩
    exact ⟨hj, hxl.trans_le hxu, hl.trans_le hu⟩


private theorem logb_scale (j : ℕ) : Real.logb 2 (scale j : ℝ) = (2 : ℝ) ^ j := by
  simp [scale, Real.logb_pow]

theorem meetingCount : ThinPrefixSpec.meetingCount := by
  intro X W hW hWX
  let s := meetingIndices X W
  have hX : 0 < X := by linarith
  have hWp : 0 < W := by linarith
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hL : 0 ≤ Real.logb 2 W := Real.logb_nonneg htwo (by linarith)
  change (s.card : ℝ) ≤ _
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := Finset.min'_mem s hs
    have hb : b ∈ s := Finset.max'_mem s hs
    have hab : a ≤ b := Finset.min'_le s b hb
    have hcard : (s.card : ℝ) ≤ (b - a : ℕ) + 1 := by
      have hc := Finset.card_le_card (show s ⊆ Finset.Icc a b from fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le s j hj, Finset.le_max' s j hj⟩)
      rw [Nat.card_Icc, show b + 1 - a = b - a + 1 by omega] at hc
      exact_mod_cast hc
    have hu := ((mem_meeting hX.le).mp hb).2.1
    have hl := ((mem_meeting hX.le).mp ha).2.2
    have hu' := Real.logb_le_logb_of_le htwo
      (show 0 < (scale b : ℝ) by exact_mod_cast scale_pos b) hu.le
    have hl' := Real.logb_le_logb_of_le htwo (div_pos hX hWp) hl.le
    rw [logb_scale] at hu'
    rw [Real.logb_div hX.ne' hWp.ne', Nat.cast_mul, Nat.cast_ofNat,
      Real.logb_mul (by norm_num) (by exact_mod_cast (scale_pos a).ne'),
      Real.logb_self_eq_one htwo, logb_scale] at hl'
    have hspan : (2 : ℝ) ^ (b - a) - 1 ≤ (2 : ℝ) ^ b - (2 : ℝ) ^ a := by
      have he : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hab]
      rw [he]
      have hi : (1 : ℝ) ≤ (2 : ℝ) ^ (b - a) := one_le_pow₀ htwo.le
      have hj : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ htwo.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
    have hp : (2 : ℝ) ^ (b - a) ≤ 2 * (1 + Real.logb 2 W) := by linarith
    have hp' := Real.logb_le_logb_of_le htwo (show 0 < (2 : ℝ) ^ (b - a) by positivity) hp
    rw [Real.logb_pow, Real.logb_self_eq_one htwo, mul_one,
      Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one htwo] at hp'
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    linarith [Real.logb_nonneg htwo (show 1 ≤ 1 + Real.logb 2 W by linarith)]

private theorem block_mass (t : ℕ) (ht : 0 < t) :
    ∑ n ∈ Finset.Ioc t (2 * t), (n : ℝ)⁻¹ ≤ 1 := by
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc t (2 * t), (t : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      exact inv_anti₀ (by exact_mod_cast ht)
        (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le)
    _ = 1 := by
      simp [Nat.card_Ioc, show 2 * t - t = t by omega, (show (t : ℝ) ≠ 0 by positivity)]

private theorem thin_window_bound {X W : ℝ} (hW : 2 ≤ W) (hWX : W ≤ X) :
    |logMean thinIndicator X W| ≤ ((meetingIndices X W).card : ℝ) / Real.log W := by
  classical
  have hX : 0 ≤ X := by linarith
  have hWp : 0 < W := by linarith
  have hl : 0 < Real.log W := Real.log_pos (by linarith)
  let I := interval (X / W) X
  let s := meetingIndices X W
  let f (n j : ℕ) : ℝ := if n ∈ Finset.Ioc (scale j) (2 * scale j) then (n : ℝ)⁻¹ else 0
  have hf (n j : ℕ) : 0 ≤ f n j := by
    dsimp [f]
    split <;> positivity
  have hnonneg (n : ℕ) : 0 ≤ thinIndicator n / (n : ℝ) := by
    unfold thinIndicator
    split <;> positivity
  change |(∑ n ∈ I, thinIndicator n / (n : ℝ)) / Real.log W| ≤ _
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun n _ => hnonneg n) hl.le),
    div_le_div_iff_of_pos_right hl]
  calc
    _ ≤ ∑ n ∈ I, ∑ j ∈ s, f n j := by
      apply Finset.sum_le_sum
      intro n hn
      unfold thinIndicator
      split
      · rename_i hex
        obtain ⟨j, hj, hjn⟩ := hex
        have hn' := (mem_interval (div_nonneg hX hWp.le) hX).mp hn
        have hjn' := Finset.mem_Ioc.mp hjn
        have hj' : j ∈ s := (mem_meeting hX).mpr
          ⟨hj, (Nat.cast_lt.mpr hjn'.1).trans_le hn'.2,
            hn'.1.trans_le (Nat.cast_le.mpr hjn'.2)⟩
        simpa only [f, ite_eq_left hjn, one_div] using
          (Finset.single_le_sum (f := f n) (fun k _ => hf n k) hj')
      · simp only [zero_div]
        exact Finset.sum_nonneg fun j _ => hf n j
    _ = ∑ j ∈ s, ∑ n ∈ I, f n j := Finset.sum_comm
    _ ≤ ∑ _j ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [f]
      rw [← Finset.sum_filter]
      apply le_trans _ (block_mass (scale j) (scale_pos j))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => by positivity)
    _ = _ := by simp [s]

theorem uniformSmallLogMeans : ThinPrefixSpec.uniformSmallLogMeans := by
  intro ε hε
  let y (W : ℝ) := 1 + Real.logb 2 W
  have hy : Tendsto y atTop atTop := by
    exact tendsto_atTop_add_const_left atTop 1
      (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : Tendsto (fun t : ℝ => (2 + Real.logb 2 t) / t) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
    have h₂ : Tendsto (fun t : ℝ => Real.log t / t / Real.log 2) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.div_const (Real.log 2)
    simpa [add_div, Real.logb, div_right_comm] using h₁.add h₂
  have hl : Tendsto (fun W : ℝ => (2 + Real.logb 2 (y W)) / y W * (2 / Real.log 2))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hsmall.comp hy).mul_const (2 / Real.log 2)
  have hev := hl.eventually (gt_mem_nhds hε)
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp hev
  refine ⟨max W₀ 2, fun W hW X hWX => ?_⟩
  have hW₂ : 2 ≤ W := (le_max_right ..).trans hW
  have hW₁ : 1 < W := by linarith
  have hlW := Real.log_pos hW₁
  have hL : 1 ≤ Real.logb 2 W := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hW₂
  have hypos : 0 < y W := by dsimp [y]; linarith
  have hybound : y W ≤ Real.log W * (2 / Real.log 2) := by
    dsimp [y]
    rw [← Real.log_div_log] at hL ⊢
    rw [← mul_div_assoc, mul_comm (Real.log W) 2, mul_div_assoc]
    linarith
  have hnonneg : 0 ≤ (2 + Real.logb 2 (y W)) / y W := by
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show 1 ≤ y W by dsimp [y]; linarith)
    positivity
  refine (thin_window_bound hW₂ hWX).trans_lt ?_
  refine ((div_le_div_iff_of_pos_right hlW).mpr (meetingCount X W hW₂ hWX)).trans_lt ?_
  refine lt_of_le_of_lt ?_ (hW₀ W ((le_max_left ..).trans hW))
  apply (div_le_iff₀ hlW).mpr
  calc
    2 + Real.logb 2 (y W) = ((2 + Real.logb 2 (y W)) / y W) * y W :=
      (div_mul_cancel₀ _ hypos.ne').symm
    _ ≤ ((2 + Real.logb 2 (y W)) / y W) * (Real.log W * (2 / Real.log 2)) :=
      mul_le_mul_of_nonneg_left hybound hnonneg
    _ = _ := by ring


private theorem harmonic_interval_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤
        ∑ n ∈ Finset.Ioc a b, (n : ℝ)⁻¹ ∧
      (∑ n ∈ Finset.Ioc a b, (n : ℝ)⁻¹) ≤ Real.log b - Real.log a := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hab
  constructor
  · have h := (inv_antitoneOn_Icc_right (show 0 < ((a + 1 : ℕ) : ℝ) by positivity)
      (b := ((b + 1 : ℕ) : ℝ))).integral_le_sum_Ico (Nat.add_le_add_right hab 1)
    rw [integral_inv_of_pos (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Finset.Ico_add_one_add_one_eq_Ioc] at h
    push_cast at h
    exact h
  · have h := (inv_antitoneOn_Icc_right haR (b := (b : ℝ))).sum_le_integral_Ico hab
    rw [integral_inv_of_pos haR hbR, Real.log_div hbR.ne' haR.ne'] at h
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add' _ a b (c := 1)]
    exact h

private noncomputable def halfMass (N : ℝ) : ℝ :=
  ∑ n ∈ interval (N / 2) N, (n : ℝ)⁻¹

private theorem halfMass_error {N : ℝ} (hN : 2 ≤ N) :
    |halfMass N - Real.log 2| ≤ (⌊N / 2⌋₊ : ℝ)⁻¹ := by
  let a := ⌊N / 2⌋₊
  let b := ⌊N⌋₊
  have hA : 0 < N / 2 := by linarith
  have ha : 0 < a := Nat.floor_pos.mpr (by linarith)
  have hb : a ≤ b := Nat.floor_mono (by linarith)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hb
  have hamin : (a : ℝ) ≤ N / 2 := Nat.floor_le hA.le
  have hamax : N / 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbmin : (b : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hbmax : N < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNpos : 0 < N := by linarith
  have hlog : Real.log 2 = Real.log N - Real.log (N / 2) := by
    rw [Real.log_div hNpos.ne' (by norm_num)]
    ring
  obtain ⟨hl, hu⟩ := harmonic_interval_bounds ha hb
  change |halfMass N - Real.log 2| ≤ (a : ℝ)⁻¹
  change Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤ halfMass N at hl
  change halfMass N ≤ Real.log b - Real.log a at hu
  rw [abs_le]
  constructor
  · have he := Real.log_le_sub_one_of_pos (div_pos (show 0 < (a : ℝ) + 1 by positivity) hA)
    rw [Real.log_div (by positivity) hA.ne'] at he
    have he' : ((a : ℝ) + 1) / (N / 2) - 1 ≤ (a : ℝ)⁻¹ := by
      rw [sub_le_iff_le_add, div_le_iff₀ hA]
      have hm := mul_le_mul_of_nonneg_left hamin (show 0 ≤ (a : ℝ)⁻¹ + 1 by positivity)
      rw [add_mul, inv_mul_cancel₀ haR.ne', one_mul] at hm
      simpa only [add_comm (1 : ℝ) (a : ℝ)] using hm
    linarith [Real.log_le_log hNpos hbmax.le]
  · have he := Real.log_le_sub_one_of_pos (div_pos hA haR)
    rw [Real.log_div hA.ne' haR.ne'] at he
    have he' : (N / 2) / (a : ℝ) - 1 ≤ (a : ℝ)⁻¹ := by
      rw [sub_le_iff_le_add, div_le_iff₀ haR, add_mul, inv_mul_cancel₀ haR.ne', one_mul]
      linarith
    linarith [Real.log_le_log hbR hbmin]

theorem lastHalfLogarithmic : ThinPrefixSpec.lastHalfLogarithmic := by
  refine ⟨fun N => halfMass N - Real.log 2, ?_, ?_⟩
  · have hhalf : Tendsto (fun N : ℝ => N / 2) atTop atTop := by
      simpa [div_eq_mul_inv] using (tendsto_id (α := ℝ)).atTop_mul_const
        (show (0 : ℝ) < 2⁻¹ by positivity)
    have hf : Tendsto (fun N : ℝ => (⌊N / 2⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hhalf)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_ge_atTop (2 : ℝ)).mono fun _ hN => halfMass_error hN)
      (tendsto_inv_atTop_zero.comp hf)
  · intro N W hW hWN
    have he : Real.log 2 + (halfMass N - Real.log 2) = halfMass N := by ring
    rw [he]
    have hsub : interval (N / 2) N ⊆ interval (N / W) N :=
      interval_subset (div_le_div_of_nonneg_left (by linarith) (by norm_num) hW)
    unfold logMean lastHalf
    simp_rw [ite_div, zero_div]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp [halfMass, one_div]

end ShiftLimits.ThinPrefix
