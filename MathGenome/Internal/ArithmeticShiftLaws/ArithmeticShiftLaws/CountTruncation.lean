import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountModel
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReduction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountTruncation

open Filter Asymptotics
open scoped BigOperators Topology
open LocalUniformity (primesUpTo mem_primesUpTo)

namespace ArithmeticShiftLaws

noncomputable section

local notation "B" => CountRowsSpec.countPrimeReciprocalSum
local notation "y" => countTruncationLevel
local notation "ω" => CountingFunctionsSpec.omega

private theorem omega_mul_bounds {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ω b ≤ ω (a * b) ∧ ω (a * b) ≤ ω a + ω b := by
  simp only [CountingFunctionsSpec.omega, Nat.primeFactors_mul ha hb]
  exact ⟨Finset.card_le_card Finset.subset_union_right, Finset.card_union_le _ _⟩

theorem omegaScaleError : CountTruncationSpec.omegaScaleErrorStatement := by
  intro c d n hn hd
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  have he : c.val * (d.val * k) / d.val = c.val * k := by
    rw [← mul_assoc, mul_comm c.val d.val, mul_assoc, Nat.mul_div_cancel_left _ d.pos]
  rw [he]
  have hle (a b : ℕ+) : ω (a.val * k) ≤ ω (b.val * k) + ω (a.val * b.val) := by
    have h₁ := omega_mul_bounds a.ne_zero hk
    have h₂ := omega_mul_bounds b.ne_zero hk
    have h₃ := (omega_mul_bounds b.ne_zero a.ne_zero).1
    rw [mul_comm b.val a.val] at h₃
    omega
  apply abs_le.mpr
  have h₁ := hle c d
  have h₂ := hle d c
  rw [mul_comm d.val c.val] at h₂
  exact ⟨by exact_mod_cast (show -(ω (c.val * d.val) : ℤ) ≤
      (ω (c.val * k) : ℤ) - ω (d.val * k) by omega),
    by exact_mod_cast (show (ω (c.val * k) : ℤ) - ω (d.val * k) ≤
      (ω (c.val * d.val) : ℤ) by omega)⟩

private theorem affine_pos_of_large (a : ℕ+) (b : ℤ) {n : ℕ} (hn : b.natAbs + 1 ≤ n) :
    0 < (a.val : ℤ) * n + b := by
  have ha : (1 : ℤ) ≤ a.val := by exact_mod_cast a.pos
  have h₁ : (n : ℤ) ≤ (a.val : ℤ) * (n : ℤ) := by nlinarith
  have h₂ : -(b.natAbs : ℤ) ≤ b := by have h := Int.le_natAbs (a := -b); simpa using neg_le_neg h
  exact (by omega)

theorem omegaPrimitiveError : CountTruncationSpec.omegaPrimitiveErrorStatement := by
  intro a b
  obtain ⟨hm, heq⟩ := affine_eq_gcd_mul_primitiveArgument a b
  refine ⟨b.natAbs + 1, fun n hn => ?_⟩
  dsimp only
  have hL := affine_pos_of_large a b hn
  have hp : 0 < primitiveArgument ((b : ℚ) / (a.val : ℚ)) n := by
    rw [heq] at hL
    exact (mul_pos_iff_of_pos_left (by exact_mod_cast hm)).mp hL
  have he := congrArg Int.toNat (heq n)
  rw [Int.toNat_mul (by positivity) hp.le, Int.toNat_natCast] at he
  refine ⟨hL, hp, ?_⟩
  change |(ω _ : ℝ) - ω (primitiveArgument _ _).toNat| ≤ _
  rw [he]
  obtain ⟨h₁, h₂⟩ := omega_mul_bounds hm.ne' (Int.pos_iff_toNat_pos.mp hp).ne'
  have h₁' := Nat.cast_le (α := ℝ).2 h₁
  have h₂' := Nat.cast_le (α := ℝ).2 h₂
  rw [Nat.cast_add] at h₂'
  exact abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ ω (a.val.gcd b.natAbs) by positivity],
    by linarith⟩

theorem countBadPrimesBounded : CountTruncationSpec.countBadPrimesBoundedStatement := by
  classical
  intro q S
  let slopes := S.image (fun s => (ScaleReadingsSpec.primitiveSlope s).val)
  let determinants := (S ×ˢ S).image (fun st => (primitiveDeterminant st.1 st.2).natAbs)
  refine ⟨(insert q.val (slopes ∪ determinants)).sup id, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · exact fun h => (not_le_of_gt hp) ((Nat.le_of_dvd q.pos h).trans
      (Finset.le_sup (f := id) (Finset.mem_insert_self _ _)))
  · intro s hs h
    exact (not_le_of_gt hp) ((Nat.le_of_dvd (ScaleReadingsSpec.primitiveSlope s).pos h).trans
      (Finset.le_sup (f := id) (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)))))
  · intro s hs t ht hne hd
    have hd' : p.val ∣ (primitiveDeterminant s t).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hmem : (primitiveDeterminant s t).natAbs ∈ determinants :=
      Finset.mem_image.mpr ⟨(s,t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩
    exact (not_le_of_gt hp) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd').trans
      (Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))))


theorem countCellCardError : CountTruncationSpec.countCellCardErrorStatement := by
  classical
  intro q r l u I hl hlu hu hOpen hClosed N hN
  let : NeZero q.val := ⟨q.ne_zero⟩
  let lower : ℝ := ((N : ℝ) * l - r.val) / q.val
  let upper : ℝ := ((N : ℝ) * u - r.val) / q.val
  let cell := countSampleSet N q r I
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlu' : lower ≤ upper := by dsimp [lower, upper]; gcongr
  have hd : upper - lower = (N : ℝ) * (u - l) / q.val := by
    dsimp [lower, upper]
    ring
  have represent {n : ℕ} (hn : (n : ZMod q.val) = r) :
      q.val * (n / q.val) + r.val = n := by
    have hr := congrArg ZMod.val hn
    rw [ZMod.val_natCast] at hr
    rw [← hr, add_comm, Nat.mod_add_div]
  have above : cell.card ≤ (Finset.Icc ⌊lower⌋ ⌊upper⌋).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => (↑(n / q.val) : ℤ))
    · intro n hn
      obtain ⟨_, hr, hnI⟩ := mem_countSampleSet.mp hn
      obtain ⟨ha, hb⟩ := hClosed hnI
      have he : (q.val : ℝ) * (↑(n / q.val) : ℝ) + r.val = n := by exact_mod_cast represent hr
      change (↑(n / q.val) : ℤ) ∈ Finset.Icc ⌊lower⌋ ⌊upper⌋
      rw [Finset.mem_Icc]
      have hA : lower ≤ (↑(n / q.val) : ℝ) := by
        apply (div_le_iff₀ hq).2
        have := (le_div_iff₀ hNr).1 ha
        change (N : ℝ) * l - r.val ≤ _
        linarith [he]
      have hB : (↑(n / q.val) : ℝ) ≤ upper := by
        apply (le_div_iff₀ hq).2
        have := (div_le_iff₀ hNr).1 hb
        change _ ≤ (N : ℝ) * u - r.val
        linarith [he]
      have hA' : (⌊lower⌋ : ℝ) ≤ ((↑(n / q.val) : ℤ) : ℝ) := by
        simpa only [Int.cast_natCast] using (Int.floor_le lower).trans hA
      exact ⟨Int.cast_le.mp hA', Int.le_floor.mpr (by simpa only [Int.cast_natCast] using hB)⟩
    · intro n hn m hm hnm
      change (↑(n / q.val) : ℤ) = (↑(m / q.val) : ℤ) at hnm
      have hdiv : n / q.val = m / q.val := by exact_mod_cast hnm
      rw [← represent (mem_countSampleSet.mp hn).2.1, ← represent (mem_countSampleSet.mp hm).2.1]
      rw [hdiv]
  let index (k : ℤ) : ℤ := (q.val : ℤ) * k + r.val
  have below : (Finset.Ioc ⌊lower⌋ (⌊upper⌋ - 1)).card ≤ cell.card := by
    have bounds {k : ℤ} (hk : k ∈ Finset.Ioc ⌊lower⌋ (⌊upper⌋ - 1)) :
        (N : ℝ) * l < (index k : ℝ) ∧ (index k : ℝ) < (N : ℝ) * u := by
      rw [Finset.mem_Ioc] at hk
      have h₁ : lower < (k : ℝ) := Int.floor_lt.mp hk.1
      have h₂ : (k : ℝ) < upper := by
        have hlt : k < ⌊upper⌋ := by omega
        exact (by exact_mod_cast hlt : (k : ℝ) < (⌊upper⌋ : ℝ)).trans_le (Int.floor_le _)
      have ha := (div_lt_iff₀ hq).mp h₁
      have hb := (lt_div_iff₀ hq).mp h₂
      change (N : ℝ) * l - r.val < (k : ℝ) * q.val at ha
      change (k : ℝ) * q.val < (N : ℝ) * u - r.val at hb
      dsimp [index]
      push_cast
      constructor <;> linarith
    have pos {k : ℤ} (hk : k ∈ Finset.Ioc ⌊lower⌋ (⌊upper⌋ - 1)) : 0 < index k := by
      exact_mod_cast (mul_nonneg hNr.le hl).trans_lt (bounds hk).1
    apply Finset.card_le_card_of_injOn (fun k : ℤ => (index k).toNat)
    · intro k hk
      have hp := pos hk
      have he := Int.toNat_of_nonneg hp.le
      have hb₁ := (bounds hk).1
      have hb₂ := (bounds hk).2
      have hc : ((index k).toNat : ℝ) = (index k : ℝ) := by exact_mod_cast he
      apply mem_countSampleSet.mpr
      refine ⟨⟨Int.pos_iff_toNat_pos.mp hp, ?_⟩, ?_, hOpen ⟨?_, ?_⟩⟩
      · exact_mod_cast (hc ▸ hb₂.le).trans (mul_le_of_le_one_right hNr.le hu)
      · rw [← Int.cast_natCast, he]
        simp [index]
      · exact (lt_div_iff₀ hNr).mpr (hc.symm ▸ by simpa only [mul_comm] using hb₁)
      · exact (div_lt_iff₀ hNr).mpr (hc.symm ▸ by simpa only [mul_comm] using hb₂)
    · intro k hk j hj he
      change (index k).toNat = (index j).toNat at he
      have he' : index k = index j := by
        rw [← Int.toNat_of_nonneg (pos hk).le, ← Int.toNat_of_nonneg (pos hj).le, he]
      dsimp [index] at he'
      exact mul_left_cancel₀ (by exact_mod_cast q.ne_zero) (add_right_cancel he')
  have habove : (cell.card : ℝ) ≤ (⌊upper⌋ : ℝ) + 1 - (⌊lower⌋ : ℝ) := by
    have h := Int.card_Icc_of_le (a := ⌊lower⌋) (b := ⌊upper⌋)
      ((Int.floor_le_floor hlu').trans (by omega))
    exact (Nat.cast_le.mpr above).trans (by exact_mod_cast h.le)
  have hbelow : (⌊upper⌋ : ℝ) - 1 - (⌊lower⌋ : ℝ) ≤ (cell.card : ℝ) := by
    have h : ⌊upper⌋ - 1 - ⌊lower⌋ ≤
        ((Finset.Ioc ⌊lower⌋ (⌊upper⌋ - 1)).card : ℤ) := by
      rw [Int.card_Ioc]
      omega
    exact (by exact_mod_cast h : _ ≤ ((Finset.Ioc _ _).card : ℝ)).trans (Nat.cast_le.mpr below)
  rw [← hd]
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le lower, Int.floor_le upper,
    Int.lt_floor_add_one lower, Int.lt_floor_add_one upper]

theorem countCellDensity : CountTruncationSpec.countCellDensityStatement := by
  intro q r l u I hl hlu hu hOpen hClosed
  have h := countCellCardError q r l u I hl hlu hu hOpen hClosed
  have hz : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [Real.dist_eq]
    have hNr : (0 : ℝ) < N := by positivity
    convert div_le_div_of_nonneg_right (h N hN) hNr.le using 1
    have he : ((CountModelSpec.countSampleSet N q r I).card : ℝ) / N - (u-l)/q.val =
        (((CountModelSpec.countSampleSet N q r I).card : ℝ) - N * (u-l)/q.val) / N := by
      rw [sub_div]
      field_simp
    rw [he, abs_div, abs_of_pos hNr]

private theorem sum_reciprocal_eq_B (N : ℕ) :
    (∑ p ∈ primesUpTo (N : ℝ), 1 / (p : ℝ)) = B N := by
  congr 1
  ext p
  rw [mem_primesUpTo, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.cast_le, and_comm]

private theorem logNat_atTop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem reciprocalCountEstimate :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, |B N - Real.log (Real.log N)| ≤ K := by
  obtain ⟨M, C, hC, h⟩ := PrimeEstimates.reciprocalMertens
  refine ⟨C + |M|, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), logNat_atTop.eventually_ge_atTop 1] with N hN hlog
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have he := h N hN'
  rw [sum_reciprocal_eq_B] at he
  calc
    |B N - Real.log (Real.log N)| =
        |(B N - Real.log (Real.log N) - M) + M| := by ring_nf
    _ ≤ |B N - Real.log (Real.log N) - M| + |M| := abs_add_le _ _
    _ ≤ C + |M| := add_le_add (he.trans (div_le_self hC hlog)) le_rfl

theorem reciprocalCountDiverges : CountTruncationSpec.reciprocalCountDivergesStatement := by
  obtain ⟨K, hK⟩ := reciprocalCountEstimate
  change Tendsto B atTop atTop
  rw [tendsto_atTop]
  intro x
  filter_upwards [hK, (Real.tendsto_log_atTop.comp logNat_atTop).eventually_ge_atTop (x + K)]
    with N hN hx
  change x + K ≤ Real.log (Real.log N) at hx
  linarith [(abs_le.mp hN).1]

private theorem reciprocalCount_le_log : ∀ᶠ N : ℕ in atTop, B N ≤ Real.log N := by
  obtain ⟨K, hK⟩ := reciprocalCountEstimate
  have hd := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logNat_atTop).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [hK, logNat_atTop.eventually_gt_atTop (max 1 (2 * K)), hd] with N hN hlog hratio
  have hpos : 0 < Real.log N := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hlog)
  have h₁ := (div_lt_iff₀ hpos).mp hratio
  have h₂ := (le_max_right _ _).trans_lt hlog
  linarith [(abs_le.mp hN).2]

private theorem log_countTruncation {N : ℕ} (hN : 0 < N) (hB : 0 < B N) :
    Real.log (y N) = Real.log N / B N ^ (1 / 4 : ℝ) := by
  simp [countTruncationLevel, CountModelSpec.countTruncationLevel, hB,
    Real.log_rpow (Nat.cast_pos.mpr hN), div_eq_mul_inv, mul_comm]

private theorem countTruncation_pos {N : ℕ} (hN : 0 < N) (hB : 0 < B N) : 0 < y N := by
  unfold countTruncationLevel CountModelSpec.countTruncationLevel
  rw [ite_eq_left hB]
  positivity

private theorem countTruncation_le_nat :
    ∀ᶠ N : ℕ in atTop, y N ≤ N := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), reciprocalCountDiverges.eventually_ge_atTop 1]
    with N hN hB
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold countTruncationLevel CountModelSpec.countTruncationLevel
  rw [ite_eq_left (zero_lt_one.trans_le hB)]
  calc
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr
      ((div_le_one (by positivity)).mpr (Real.one_le_rpow hB (by norm_num)))
    _ = _ := Real.rpow_one _

private theorem log_countTruncation_lower :
    ∀ᶠ N : ℕ in atTop, (Real.log N) ^ (3 / 4 : ℝ) ≤ Real.log (y N) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), reciprocalCountDiverges.eventually_gt_atTop 0,
    reciprocalCount_le_log] with N hN hB hle
  rw [log_countTruncation hN hB, le_div_iff₀ (by positivity)]
  have hpos := hB.trans_le hle
  calc
    (Real.log N) ^ (3 / 4 : ℝ) * B N ^ (1 / 4 : ℝ) ≤
        (Real.log N) ^ (3 / 4 : ℝ) * (Real.log N) ^ (1 / 4 : ℝ) := by gcongr
    _ = Real.log N := by rw [← Real.rpow_add hpos, show 3 / 4 + 1 / 4 = (1 : ℝ) by norm_num,
      Real.rpow_one]

private theorem countTruncation_atTop : Tendsto y atTop atTop := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp logNat_atTop
  have ht := tendsto_atTop_mono' _ log_countTruncation_lower h
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℕ), reciprocalCountDiverges.eventually_gt_atTop 0]
    with N hN hB
  exact (Real.exp_log (countTruncation_pos hN hB)).le

theorem countTruncationSubpower : CountTruncationSpec.countTruncationSubpowerStatement := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    reciprocalCountDiverges
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ), reciprocalCountDiverges.eventually_gt_atTop 0]
    with N hN hB
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [Function.comp_apply, Real.rpow_neg hB.le, log_countTruncation (by omega) hB]
  field_simp

private theorem inverseSqrtCount : Tendsto (fun N : ℕ => (Real.sqrt (B N))⁻¹) atTop (𝓝 0) := by
  simp only [Real.sqrt_eq_rpow]
  change Tendsto ((fun N => B N ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0)
  exact
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      reciprocalCountDiverges).inv_tendsto_atTop

theorem countTruncationScaleLimits : CountTruncationSpec.countTruncationScaleLimitsStatement := by
  constructor
  · apply ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      reciprocalCountDiverges).congr'
    filter_upwards [reciprocalCountDiverges.eventually_gt_atTop 0] with N hN
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_sub hN]
    norm_num
  · have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have hlog := h.tendsto_div_nhds_zero.comp reciprocalCountDiverges
    simpa [Function.comp_def, add_div, one_div, Real.sqrt_eq_rpow] using inverseSqrtCount.add hlog

theorem countLargePrimeFactors : CountTruncationSpec.countLargePrimeFactorsStatement := by
  intro a b
  let M : ℝ := (a.val : ℝ) + b.natAbs
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventually_ge_atTop ⌈M⌉₊,
    reciprocalCountDiverges.eventually_gt_atTop 0] with N hN hM hB
  intro n hn hp
  let m : ℕ := ((a.val : ℤ) * n + b).toNat
  let T := m.primeFactors.filter (fun p : ℕ => y N < (p : ℝ))
  have hm : 0 < m := Int.pos_iff_toNat_pos.mp hp
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hMN : M ≤ N := (Nat.le_ceil M).trans (by exact_mod_cast hM)
  have hmN : (m : ℝ) ≤ (N : ℝ)^2 := by
    have he : (m : ℝ) = (a.val : ℝ) * n + b := by
      exact_mod_cast Int.toNat_of_nonneg hp.le
    have hb : (b : ℝ) ≤ b.natAbs := by
      simpa only [Int.cast_natCast] using Int.cast_le (R := ℝ).mpr (Int.le_natAbs (a := b))
    rw [he]
    calc
      (a.val : ℝ) * n + b ≤ M * N := by
        dsimp [M]
        have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (n : ℝ) ≤ N)
          (Nat.cast_nonneg a.val)
        have h₂ := mul_le_mul_of_nonneg_left hN'.le (Nat.cast_nonneg (α := ℝ) b.natAbs)
        linarith
      _ ≤ (N : ℝ)^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right hMN (by positivity)
  have hd : (∏ p ∈ T, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have hprod : (y N) ^ T.card ≤ (m : ℝ) := by
    have hp' : (∏ p ∈ T, (p : ℝ)) ≤ (m : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hm hd)
    refine le_trans ?_ hp'
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (countTruncation_pos (by omega) hB).le)
      (fun p hp => (Finset.mem_filter.mp hp).2.le)
  have hlog := Real.log_le_log (pow_pos (countTruncation_pos (by omega) hB) _) (hprod.trans hmN)
  rw [Real.log_pow, Real.log_pow, log_countTruncation (by omega) hB] at hlog
  have hpos : 0 < Real.log N := Real.log_pos hN'
  have hcalc : (T.card : ℝ) * (Real.log N / B N ^ (1 / 4 : ℝ)) =
      (T.card / B N ^ (1 / 4 : ℝ)) * Real.log N := by ring
  rw [hcalc, mul_le_mul_iff_of_pos_right hpos, div_le_iff₀ (by positivity)] at hlog
  exact hlog

private theorem memPoissonBand {θ : ℝ} {N p : ℕ} :
    p ∈ CountRowsSpec.poissonPrimeBand θ N ↔
      p.Prime ∧ BitDataSpec.bitBase N < (p : ℝ) ∧
        (p : ℝ) ≤ BitDataSpec.bitBase N ^ Real.exp θ := by
  unfold CountRowsSpec.poissonPrimeBand BitDataSpec.primeBand
  have hbase : 0 ≤ BitDataSpec.bitBase N := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _)
  change p ∈ (Finset.range (⌊BitDataSpec.bitBase N ^ Real.exp θ⌋₊ + 1)).filter _ ↔ _
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.rpow_nonneg hbase _)]
  tauto

theorem countBandBelowTruncation : CountTruncationSpec.countBandBelowTruncationStatement := by
  intro θ _
  have hGrowth := isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)
  have h := (hGrowth.tendsto_div_nhds_zero.comp logNat_atTop).eventually
      (eventually_lt_nhds (show 0 < (Real.exp θ)⁻¹ by positivity))
  filter_upwards [h, logNat_atTop.eventually_ge_atTop 3, log_countTruncation_lower,
    eventually_gt_atTop (0 : ℕ), reciprocalCountDiverges.eventually_gt_atTop 0]
    with N ht hlog hl hN hB
  intro p hp
  apply (memPoissonBand.mp hp).2.2.trans
  have hbase : 0 < BitDataSpec.bitBase N := (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left _ _)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hbase _) (countTruncation_pos hN hB)).mp
  rw [BitDataSpec.bitBase, max_eq_right hlog, Real.log_rpow ((by norm_num : (0 : ℝ) < 3).trans_le hlog)]
  have he := (div_lt_iff₀ (by positivity : 0 < (Real.log N) ^ (3 / 4 : ℝ))).mp ht
  have heq : (Real.exp θ)⁻¹ * (Real.log N) ^ (3 / 4 : ℝ) =
      (Real.log N) ^ (3 / 4 : ℝ) / Real.exp θ := by ring
  rw [heq, lt_div_iff₀ (Real.exp_pos _), mul_comm] at he
  exact he.le.trans hl

private def primeValEmbedding : Nat.Primes ↪ ℕ :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem primesUpTo_subset {x z : ℝ} (h : x ≤ z) : primesUpTo x ⊆ primesUpTo z := by
  intro p hp
  obtain ⟨hprime, hpx⟩ := (mem_primesUpTo x p).mp hp
  exact (mem_primesUpTo z p).mpr ⟨hprime, hpx.trans h⟩

theorem retainedCountCenterError : CountTruncationSpec.retainedCountCenterErrorStatement := by
  classical
  intro q S
  obtain ⟨K, hK⟩ := countBadPrimesBounded q S
  obtain ⟨C, hC, hInterval⟩ := PrimeEstimates.reciprocalInterval
  let c : ℝ := C / Real.log 3 + (K + 1 : ℕ) + 1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [countTruncation_atTop.eventually_ge_atTop 3, countTruncation_le_nat,
    eventually_gt_atTop (0 : ℕ), reciprocalCountDiverges.eventually_ge_atTop 1]
    with N hy hyN hN hB
  let good := (retainedCountPrimes N q S none).map primeValEmbedding
  have hg : good ⊆ primesUpTo (y N) := by
    intro p hp
    change p ∈ (retainedCountPrimes N q S none).map primeValEmbedding at hp
    have hh : ∃ t ∈ retainedCountPrimes N q S none, primeValEmbedding t = p :=
      Finset.mem_map.mp hp
    obtain ⟨t, ht, he⟩ := hh
    rw [← he]
    exact (mem_primesUpTo _ _).mpr ⟨t.prop, (mem_retainedCountPrimes.mp ht).1⟩
  have hsmall : primesUpTo (y N) \ good ⊆ Finset.range (K + 1) := by
    intro p hp
    obtain ⟨hp, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hprim, hpy⟩ := (mem_primesUpTo _ _).mp hp
    apply Finset.mem_range.mpr
    by_contra! hh
    let p' : Nat.Primes := ⟨p, hprim⟩
    exact hnot (Finset.mem_map.mpr ⟨p', mem_retainedCountPrimes.mpr
      ⟨hpy, hK p' (by change K < p; omega), trivial⟩, rfl⟩)
  have ht : (∑ p ∈ primesUpTo (y N) \ good, 1 / (p : ℝ)) ≤ (K + 1 : ℕ) := calc
    _ ≤ ∑ _p ∈ primesUpTo (y N) \ good, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpos := ((mem_primesUpTo _ _).mp (Finset.mem_sdiff.mp hp).1).1.one_lt
      exact (div_le_one (by exact_mod_cast zero_lt_one.trans hpos)).mpr (by exact_mod_cast hpos.le)
    _ ≤ _ := by
      simpa using (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsmall)
  have hLog : Real.log (Real.log N / Real.log (y N)) = Real.log (B N) / 4 := by
    have hB' := zero_lt_one.trans_le hB
    have hNlog : 0 < Real.log N := Real.log_pos (by linarith)
    rw [log_countTruncation hN hB', div_div_eq_mul_div, mul_div_cancel_left₀ _ hNlog.ne',
      Real.log_rpow hB']
    ring
  have he := hInterval (y N) (N : ℝ) hy hyN
  rw [hLog] at he
  have he' := (abs_le.mp he).2
  have hden : C / Real.log (y N) ≤ C / Real.log 3 :=
    div_le_div_of_nonneg_left hC hlog3 (Real.log_le_log (by norm_num) hy)
  have hmap : (∑ p ∈ good, 1 / (p : ℝ)) =
      ∑ p ∈ retainedCountPrimes N q S none, 1 / (p.val : ℝ) := Finset.sum_map ..
  change |B N - ∑ p ∈ retainedCountPrimes N q S none, 1 / (p.val : ℝ)| ≤ _
  rw [← hmap, ← sum_reciprocal_eq_B, ← Finset.sum_sdiff_eq_sub (hg.trans (primesUpTo_subset hyN))]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  have split :
      (∑ p ∈ primesUpTo (N : ℝ) \ good, 1 / (p : ℝ)) =
        (∑ p ∈ primesUpTo (N : ℝ) \ primesUpTo (y N), 1 / (p : ℝ)) +
        (∑ p ∈ primesUpTo (y N) \ good, 1 / (p : ℝ)) := by
    rw [Finset.sum_sdiff_eq_sub (hg.trans (primesUpTo_subset hyN)),
      Finset.sum_sdiff_eq_sub hg, Finset.sum_sdiff_eq_sub (primesUpTo_subset hyN)]
    ring
  rw [split, sum_reciprocal_eq_B]
  have hlogB : 0 ≤ Real.log (B N) := Real.log_nonneg hB
  have hc1 : 1 ≤ c := by
    dsimp [c]
    linarith [div_nonneg hC hlog3.le, Nat.cast_nonneg (α := ℝ) (K + 1)]
  have hm := mul_nonneg (sub_nonneg.mpr hc1) hlogB
  dsimp [c] at hm ⊢
  nlinarith

private theorem poissonBandReciprocalBound {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, 1 / (p : ℝ)) ≤ C := by
  obtain ⟨C, hC, h⟩ := PrimeEstimates.reciprocalInterval
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨θ + C / Real.log 3, by positivity, fun N => ?_⟩
  let x := BitDataSpec.bitBase N
  let z := x ^ Real.exp θ
  have hx : 3 ≤ x := le_max_left _ _
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le hx
  have hxlog := Real.log_pos hx1
  have hxz : x ≤ z := by
    have hexp : 1 ≤ Real.exp θ := by simpa using Real.exp_le_exp.mpr hθ.le
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hx1.le hexp
  have he : CountRowsSpec.poissonPrimeBand θ N = primesUpTo z \ primesUpTo x := by
    ext p
    rw [memPoissonBand, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    change _ ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ z ↔ _
    constructor
    · exact fun ⟨hp, hxl, hzu⟩ => ⟨⟨hp, hzu⟩, fun h => (not_le_of_gt hxl) h.2⟩
    · exact fun ⟨⟨hp, hzu⟩, hnot⟩ => ⟨hp, lt_of_not_ge fun hxl => hnot ⟨hp, hxl⟩, hzu⟩
  have hlog : Real.log (Real.log z / Real.log x) = θ := by
    rw [show z = x ^ Real.exp θ by rfl, Real.log_rpow (zero_lt_one.trans hx1),
      mul_div_cancel_right₀ _ hxlog.ne', Real.log_exp]
  rw [he]
  have hh := (abs_le.mp (h x z hx hxz)).2
  rw [hlog] at hh
  have hden := div_le_div_of_nonneg_left hC hlog3 (Real.log_le_log (by norm_num) hx)
  linarith

private def signedBandCount (θ : ℝ) (N : ℕ) (s : ℚ) (n : ℕ) : ℝ :=
  ∑ p ∈ CountRowsSpec.poissonPrimeBand θ N,
    if (p : ℤ) ∣ primitiveArgument s n then 1 else 0

private theorem signedBandCount_nonneg (θ : ℝ) (N : ℕ) (s : ℚ) (n : ℕ) :
    0 ≤ signedBandCount θ N s n :=
  Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

private theorem bandCount_le_signed (θ : ℝ) (N : ℕ) (s : ℚ) (n : ℕ) :
    (CountRowsSpec.poissonPrimeCount θ N (primitiveArgument s n).toNat : ℝ) ≤
      signedBandCount θ N s n := by
  unfold CountRowsSpec.poissonPrimeCount
  split
  · exact_mod_cast signedBandCount_nonneg θ N s n
  · rename_i hn
    have hp : 0 ≤ primitiveArgument s n := by omega
    unfold signedBandCount
    push_cast
    apply Finset.sum_le_sum
    intro p _
    have he : p ∣ (primitiveArgument s n).toNat ↔ (p : ℤ) ∣ primitiveArgument s n := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hp]
    by_cases hd : (p : ℤ) ∣ primitiveArgument s n <;> simp [he, hd]

private theorem affine_abs_bound (a : ℕ+) (b : ℤ) {n N : ℕ} (hn : n ≤ N) (hN : 0 < N) :
    |(a.val : ℤ) * n + b| ≤ (a.val + b.natAbs : ℤ) * N := by
  have hb₁ : b ≤ b.natAbs := Int.le_natAbs
  have hb₂ : -(b.natAbs : ℤ) ≤ b := by
    have h := Int.le_natAbs (a := -b)
    simpa using neg_le_neg h
  have hmul : (a.val : ℤ) * n ≤ (a.val : ℤ) * N := by gcongr
  have hmul' : (b.natAbs : ℤ) ≤ (b.natAbs : ℤ) * N := by
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hN)
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (a.val : ℤ) * n by positivity,
    show 0 ≤ (a.val : ℤ) * N by positivity], by linarith⟩

private theorem signedHitSum_le (s : ℚ) (N p : ℕ) (hN : 0 < N) (hp : 0 < p)
    (hpN : (p : ℝ) ≤ N) (A : Finset ℕ) (hA : ∀ n ∈ A, n ≤ N) :
    (∑ n ∈ A, if (p : ℤ) ∣ primitiveArgument s n then (1 : ℝ) else 0) ≤
      (2 * ((ScaleReadingsSpec.primitiveSlope s).val +
        (ScaleReadingsSpec.primitiveIntercept s).natAbs : ℝ) + 1) * N / p := by
  classical
  let a := ScaleReadingsSpec.primitiveSlope s
  let b := ScaleReadingsSpec.primitiveIntercept s
  let M : ℤ := ((a.val : ℤ) + b.natAbs) * N
  let j : ℝ := (M : ℝ) / p
  let hits := A.filter (fun n : ℕ => (p : ℤ) ∣ primitiveArgument s n)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hj : 0 ≤ j := by dsimp [j, M]; positivity
  have hcard : hits.card ≤ (Finset.Icc ⌈-j⌉ ⌊j⌋).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => primitiveArgument s (n : ℤ) / (p : ℤ))
    · intro n hn
      obtain ⟨hn, hd⟩ := Finset.mem_filter.mp (show n ∈ hits from hn)
      let k : ℤ := primitiveArgument s n / (p : ℤ)
      have he : k * (p : ℤ) = primitiveArgument s n := Int.ediv_mul_cancel_of_dvd hd
      have h := affine_abs_bound a b (hA n hn) hN
      change |primitiveArgument s n| ≤ M at h
      rw [← he, abs_mul, abs_of_pos (show (0 : ℤ) < p by exact_mod_cast hp)] at h
      have h' : |(k : ℝ)| * (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
      have hk := abs_le.mp ((le_div_iff₀ hpr).mpr h' : |(k : ℝ)| ≤ j)
      change k ∈ Finset.Icc ⌈-j⌉ ⌊j⌋
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2⟩
    · intro n hn m hm he
      change primitiveArgument s (n : ℤ) / (p : ℤ) =
        primitiveArgument s (m : ℤ) / (p : ℤ) at he
      have hh := congrArg (fun k : ℤ => k * (p : ℤ)) he
      change (primitiveArgument s (n : ℤ) / (p : ℤ)) * p =
        (primitiveArgument s (m : ℤ) / (p : ℤ)) * p at hh
      rw [Int.ediv_mul_cancel_of_dvd (Finset.mem_filter.mp (show n ∈ hits from hn)).2,
        Int.ediv_mul_cancel_of_dvd (Finset.mem_filter.mp (show m ∈ hits from hm)).2] at hh
      change (a.val : ℤ) * n + b = (a.val : ℤ) * m + b at hh
      exact_mod_cast mul_left_cancel₀ (by exact_mod_cast a.ne_zero) (add_right_cancel hh)
  have hfloor : (⌈-j⌉ : ℤ) ≤ 0 := Int.ceil_le.mpr (by simpa using hj)
  have hceil : 0 ≤ ⌊j⌋ := Int.le_floor.mpr (by simpa using hj)
  have hcard' := Int.card_Icc_of_le (a := ⌈-j⌉) (b := ⌊j⌋) (by omega)
  have hcast : ((Finset.Icc ⌈-j⌉ ⌊j⌋).card : ℝ) ≤ 2 * j + 1 := by
    have he : ((Finset.Icc ⌈-j⌉ ⌊j⌋).card : ℝ) =
        (⌊j⌋ : ℝ) + 1 - (⌈-j⌉ : ℝ) := by exact_mod_cast hcard'
    rw [he]
    linarith [Int.floor_le j, Int.le_ceil (-j)]
  rw [Finset.sum_boole]
  change (hits.card : ℝ) ≤ _
  calc
    _ ≤ 2 * j + 1 := (Nat.cast_le.mpr hcard).trans hcast
    _ ≤ _ := by
      have hone : (1 : ℝ) ≤ N / p := (le_div_iff₀ hpr).mpr (by simpa using hpN)
      have he : j = ((a.val : ℝ) + b.natAbs) * N / p := by simp [j, M]
      rw [he]
      change 2 * (((a.val : ℝ) + b.natAbs) * N / p) + 1 ≤
        (2 * ((a.val : ℝ) + b.natAbs) + 1) * N / p
      calc
        _ ≤ 2 * (((a.val : ℝ) + b.natAbs) * N / p) + N / p := by linarith
        _ = _ := by ring

private theorem signedBandMeanBound (θ : ℝ) (q : ℕ+) (r : ZMod q.val)
    (l u : ℝ) (I : Set ℝ) (s : ℚ) (hθ : 0 < θ) (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1)
    (hOpen : Set.Ioo l u ⊆ I) (hClosed : I ⊆ Set.Icc l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ countSampleSet N q r I, signedBandCount θ N s n) /
        (countSampleSet N q r I).card ≤ C := by
  classical
  obtain ⟨D, hD, hRecip⟩ := poissonBandReciprocalBound hθ
  let m := (u - l) / (q.val : ℝ) / 2
  let F : ℝ := 2 * ((ScaleReadingsSpec.primitiveSlope s).val +
    (ScaleReadingsSpec.primitiveIntercept s).natAbs : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨F * D / m, by positivity, ?_⟩
  have hDensity := countCellDensity q r l u I hl hlu hu hOpen hClosed
  have hm' : m < (u - l) / (q.val : ℝ) := by dsimp [m] at *; linarith
  filter_upwards [hDensity.eventually (eventually_gt_nhds hm'),
    countBandBelowTruncation θ hθ, countTruncation_le_nat, eventually_gt_atTop (0 : ℕ)]
    with N hcell hband hyN hN
  let A := countSampleSet N q r I
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : m * N < (A.card : ℝ) := (lt_div_iff₀ hN').mp hcell
  have hcard' := (mul_pos hm hN').trans hcard
  have hsum : (∑ n ∈ A, signedBandCount θ N s n) ≤ F * N * D := calc
    _ = ∑ p ∈ CountRowsSpec.poissonPrimeBand θ N,
        ∑ n ∈ A, if (p : ℤ) ∣ primitiveArgument s n then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, F * N * (1 / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [mul_one_div]
      exact signedHitSum_le s N p hN (memPoissonBand.mp hp).1.pos
        ((hband p hp).trans hyN) A (fun n hn => (mem_countSampleSet.mp hn).1.2)
    _ ≤ F * N * D := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hRecip N) (by positivity)
  apply (div_le_iff₀ hcard').mpr
  refine hsum.trans ?_
  calc
    F * (N : ℝ) * D = (F * D / m) * (m * N) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard.le (by positivity)

theorem countBandMeanBound : CountTruncationSpec.countBandMeanBoundStatement := by
  intro θ q r l u I s hθ hl hlu hu hOpen hClosed
  obtain ⟨C, hC, h⟩ := signedBandMeanBound θ q r l u I s hθ hl hlu hu hOpen hClosed
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with N hN
  exact (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun n _ => bandCount_le_signed θ N s n)) (by positivity)).trans hN

private theorem bandOmission_pointwise (θ D : ℝ) (N : ℕ) (q : ℕ+) (S : Finset ℚ)
    (v : ℚ → ℝ) (n : ℕ)
    (hD : (∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, 1 / (p : ℝ)) ≤ D) :
    |truncatedCountSum N q S none v n - truncatedCountSum N q S (some θ) v n| ≤
      (∑ s ∈ S, |v s| * (signedBandCount θ N s n + D)) / Real.sqrt (B N) := by
  classical
  let T := retainedCountPrimes N q S none \ retainedCountPrimes N q S (some θ)
  have hsub : retainedCountPrimes N q S (some θ) ⊆ retainedCountPrimes N q S none := by
    intro p hp
    obtain ⟨hy, hg, _⟩ := mem_retainedCountPrimes.mp hp
    exact mem_retainedCountPrimes.mpr ⟨hy, hg, trivial⟩
  have hTb : T.map primeValEmbedding ⊆ CountRowsSpec.poissonPrimeBand θ N := by
    intro p hp
    have he : ∃ t ∈ T, primeValEmbedding t = p := Finset.mem_map.mp hp
    obtain ⟨t, ht, htval⟩ := he
    rw [← htval]
    obtain ⟨htAll, htNot⟩ := Finset.mem_sdiff.mp (show t ∈ T from ht)
    obtain ⟨hy, hg, _⟩ := mem_retainedCountPrimes.mp htAll
    by_contra hn
    exact htNot (mem_retainedCountPrimes.mpr ⟨hy, hg, hn⟩)
  change |(∑ p ∈ retainedCountPrimes N q S none, countPrimeContribution S v p n) /
      Real.sqrt (B N) -
      (∑ p ∈ retainedCountPrimes N q S (some θ), countPrimeContribution S v p n) /
      Real.sqrt (B N)| ≤ _
  rw [← sub_div, ← Finset.sum_sdiff_eq_sub hsub, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  change |∑ p ∈ T, ∑ s ∈ S, v s * (primitivePrimeHit s p n - 1 / (p.val : ℝ))| ≤ _
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [← Finset.mul_sum, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |∑ p ∈ T, (primitivePrimeHit s p n - 1 / (p.val : ℝ))| ≤
        ∑ p ∈ T, (primitivePrimeHit s p n + 1 / (p.val : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hp : 0 ≤ primitivePrimeHit s p n := by
        change 0 ≤ ite _ (1 : ℝ) 0
        split <;> norm_num
      have hq : 0 ≤ 1 / (p.val : ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = ∑ p ∈ T.map primeValEmbedding,
        ((if (p : ℤ) ∣ primitiveArgument s n then (1 : ℝ) else 0) + 1 / (p : ℝ)) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ p ∈ CountRowsSpec.poissonPrimeBand θ N,
        ((if (p : ℤ) ∣ primitiveArgument s n then (1 : ℝ) else 0) + 1 / (p : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTb
      intro p _ _
      split <;> positivity
    _ ≤ signedBandCount θ N s n + D := by
      rw [Finset.sum_add_distrib]
      exact add_le_add le_rfl hD

theorem countBandOmission : CountTruncationSpec.countBandOmissionStatement := by
  classical
  intro θ q r l u I S v hθ hl hlu hu hOpen hClosed
  obtain ⟨D, hD, hRecip⟩ := poissonBandReciprocalBound hθ
  choose C hC hmean using
    fun s => signedBandMeanBound θ q r l u I s hθ hl hlu hu hOpen hClosed
  let K := ∑ s ∈ S, |v s| * (C s + D)
  have hz : Tendsto (fun N : ℕ => K / Real.sqrt (B N)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using inverseSqrtCount.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall (fun _ => div_nonneg (Finset.sum_nonneg
      (fun _ _ => abs_nonneg _)) (by positivity))
  · have hDensity := countCellDensity q r l u I hl hlu hu hOpen hClosed
    have hpos : 0 < (u - l) / (q.val : ℝ) := by positivity
    filter_upwards [(eventually_all_finset S).mpr (fun s _ => hmean s),
      hDensity.eventually (eventually_gt_nhds hpos), eventually_gt_atTop (0 : ℕ)] with N hN hcell hNnat
    let A := countSampleSet N q r I
    have hcard : 0 < (A.card : ℝ) := (div_pos_iff_of_pos_right (show (0 : ℝ) < N by exact_mod_cast hNnat)).mp hcell
    have hupper : (∑ n ∈ A, ∑ s ∈ S, |v s| * (signedBandCount θ N s n + D)) /
        (A.card : ℝ) ≤ K := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_le_sum
      intro s hs
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hcard.ne']
      exact mul_le_mul_of_nonneg_left (add_le_add (hN s hs) le_rfl) (abs_nonneg _)
    calc
      _ ≤ (∑ n ∈ A, (∑ s ∈ S, |v s| * (signedBandCount θ N s n + D)) /
          Real.sqrt (B N)) / (A.card : ℝ) := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun n _ => bandOmission_pointwise θ D N q S v n (hRecip N)))
          hcard.le
      _ ≤ K / Real.sqrt (B N) := by
        rw [← Finset.sum_div, div_right_comm]
        exact div_le_div_of_nonneg_right hupper (Real.sqrt_nonneg _)

end
end ArithmeticShiftLaws
