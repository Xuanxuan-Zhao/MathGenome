import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanBands
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DivisorVariance
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped Topology ContDiff
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.RotationTailData (divides)

open private average_mono average_add average_mul average_const
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail

namespace ComplexShiftLimits.MeanBands

open MeanBandsSpec

noncomputable section

private theorem mem_primesUpTo {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ LocalUniformity.primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [LocalUniformity.primesUpTo, mem_filter, mem_Icc, Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_lt.le, h.2⟩, h.1⟩⟩

theorem bandMassTendsto : bandMassTendstoStatement := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  obtain ⟨k, C, _, hm⟩ := reciprocalMertens
  let err (x : ℝ) :=
    (∑ p ∈ LocalUniformity.primesUpTo x, 1 / (p : ℝ)) - Real.log (Real.log x) - k
  have herr : ∀ d : ℝ, 0 < d → Tendsto (fun N : ℕ => err ((N : ℝ) ^ d)) atTop (𝓝 0) := by
    intro d hd
    have hp := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
    have hl := Real.tendsto_log_atTop.comp hp
    have hlim : Tendsto (fun N : ℕ => C / Real.log ((N : ℝ) ^ d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hp.eventually_ge_atTop (3 : ℝ)] with N hN
    simpa [Real.norm_eq_abs, err] using hm _ hN
  have hlim := (herr b hb).sub (herr a ha) |>.const_add (Real.log (b / a))
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hnpos : (0 : ℝ) < N := by linarith
  have hlog := Real.log_pos hN'
  have hsub : LocalUniformity.primesUpTo ((N : ℝ) ^ a) ⊆
      LocalUniformity.primesUpTo ((N : ℝ) ^ b) := by
    intro p hp
    rw [mem_primesUpTo (by positivity)] at hp ⊢
    exact ⟨hp.1, hp.2.trans (Real.rpow_le_rpow_of_exponent_le hN'.le hab.le)⟩
  have hsum := sum_sdiff hsub (f := fun p : ℕ => 1 / (p : ℝ))
  dsimp [err]
  rw [Real.log_rpow hnpos, Real.log_rpow hnpos, Real.log_mul hb.ne' hlog.ne',
    Real.log_mul ha.ne' hlog.ne', Real.log_div hb.ne' ha.ne']
  unfold bandMass primeBand
  linarith

private theorem exists_cutoff {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      tsupport W ⊆ Set.Ioo 0 1 ∧ (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
      Set.EqOn W 1 (Set.Icc ε (1 - ε)) := by
  let f : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - ε, 1 / 2 - ε / 2, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, ?_, ?_, fun _ => ⟨f.nonneg, f.le_one⟩, ?_⟩
  · change IsCompact (tsupport (f : ℝ → ℝ))
    rw [f.tsupport_eq]
    exact isCompact_closedBall _ _
  · rw [f.tsupport_eq]
    intro x hx
    have h := abs_le.mp (show |x - 1 / 2| ≤ 1 / 2 - ε / 2 by
      simpa [Real.dist_eq, f] using hx)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    change dist x (1 / 2 : ℝ) ≤ 1 / 2 - ε
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem band_prime {N : ℕ} {a b : ℝ} {p : ℕ} (hp : p ∈ primeBand N a b) :
    p.Prime ∧ (N : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ b := by
  obtain ⟨hpb, hpa⟩ := mem_sdiff.mp hp
  rw [mem_primesUpTo (by positivity)] at hpa hpb
  exact ⟨hpb.1, lt_of_not_ge (fun h => hpa ⟨hpb.1, h⟩), hpb.2⟩

private theorem band_variance {N : ℕ} {a b η : ℝ} (hN : 0 < N) (hb : b ≤ 1 / 4)
    (hη : 0 < η) (hL : 1 ≤ bandMass N a b) (hlarge : 4 / η ^ 2 ≤ bandMass N a b) :
    average N (fun n => ((∑ p ∈ primeBand N a b, divides p n) / bandMass N a b - 1) ^ 2)
      ≤ η ^ 2 := by
  let S := primeBand N a b
  let L := bandMass N a b
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hsub : S ⊆ Icc 1 ⌊(N : ℝ) ^ b⌋₊ := by
      intro p hp
      obtain ⟨hpr, _, hpb⟩ := band_prime hp
      exact mem_Icc.mpr ⟨hpr.one_lt.le, (Nat.le_floor_iff (by positivity)).mpr hpb⟩
    have h := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le hn hb)
  have hcard' : (S.card : ℝ) ^ 2 ≤ N := by
    calc
      _ ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        norm_num
      _ ≤ _ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hv := DivisorVariance.centeredSecondMoment N S (fun _ => (1 : ℝ)) hN
    (fun _ hp => (band_prime hp).1)
  simp only [one_mul, one_pow, abs_one, sum_const, nsmul_eq_mul, mul_one] at hv
  change average N (fun n => (∑ p ∈ S, (divides p n - 1 / (p : ℝ))) ^ 2) ≤
    L + 3 * (S.card : ℝ) ^ 2 / (N : ℝ) at hv
  have hv' : average N (fun n => (∑ p ∈ S, (divides p n - 1 / (p : ℝ))) ^ 2) ≤ L + 3 := by
    refine hv.trans (add_le_add_right ((div_le_iff₀ (show (0 : ℝ) < N by positivity)).mpr ?_) _)
    exact mul_le_mul_of_nonneg_left hcard' (by norm_num)
  change average N (fun n => ((∑ p ∈ S, divides p n) / L - 1) ^ 2) ≤ _
  have heq (n : ℕ) : ((∑ p ∈ S, divides p n) / L - 1) ^ 2 =
      (1 / L ^ 2) * (∑ p ∈ S, (divides p n - 1 / (p : ℝ))) ^ 2 := by
    rw [sum_sub_distrib]
    change ((∑ p ∈ S, divides p n) / L - 1) ^ 2 =
      (1 / L ^ 2) * ((∑ p ∈ S, divides p n) - L) ^ 2
    field_simp
  simp_rw [heq, average_mul]
  refine (mul_le_mul_of_nonneg_left hv' (by positivity)).trans ?_
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  have h₁ : 4 ≤ L * η ^ 2 := (div_le_iff₀ (by positivity)).mp hlarge
  have h₂ := mul_le_mul_of_nonneg_right h₁ hLpos.le
  change 1 ≤ L at hL
  nlinarith

private theorem cutoff_value_zero {W : ℝ → ℝ} (hs : tsupport W ⊆ Set.Ioo 0 1)
    {x : ℝ} (hx : 1 ≤ x) : W x = 0 := by
  by_contra h
  exact (not_lt_of_ge hx) (hs (subset_tsupport _ h)).2

private theorem cutoff_error {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hone : Set.EqOn W 1 (Set.Icc ε (1 - ε))) :
    (∑ n ∈ Icc 1 N, |1 - W ((n : ℝ) / N)|) ≤ 2 * ε * (N : ℝ) + 2 := by
  let I := Icc 1 N
  let low := I.filter fun n : ℕ => (n : ℝ) / N < ε
  let high := I.filter fun n : ℕ => 1 - ε < (n : ℝ) / N
  let M := ⌊ε * (N : ℝ)⌋₊
  have hNp : (0 : ℝ) < N := by positivity
  have hM : (M : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by positivity)
  have hl : low.card ≤ M + 1 := by
    have hsub : low ⊆ range (M + 1) := by
      intro n hn
      have h := (div_lt_iff₀ hNp).mp (mem_filter.mp hn).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt h)))
    simpa using card_le_card hsub
  have hh : high.card ≤ M + 1 := by
    have hc : high.card ≤ (range (M + 1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => N - n)
      · intro n hn
        have hmem : n ∈ high := hn
        obtain ⟨hn, hn'⟩ := mem_filter.mp hmem
        have hle := (mem_Icc.mp hn).2
        have h := (lt_div_iff₀ hNp).mp hn'
        have hd : ((N - n : ℕ) : ℝ) ≤ ε * (N : ℝ) := by
          rw [Nat.cast_sub hle]
          linarith
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hd))
      · intro x hx y hy he
        have hx' : x ∈ high := hx
        have hy' : y ∈ high := hy
        have := (mem_Icc.mp (mem_filter.mp hx').1).2
        have := (mem_Icc.mp (mem_filter.mp hy').1).2
        change N - x = N - y at he
        omega
    simpa using hc
  calc
    _ ≤ ∑ n ∈ I, ((if (n : ℝ) / N < ε then (1 : ℝ) else 0) +
          (if 1 - ε < (n : ℝ) / N then 1 else 0)) := by
      apply sum_le_sum
      intro n _
      rw [abs_of_nonneg (sub_nonneg.mpr (hW _).2)]
      split_ifs with h₁ h₂ h₂
      all_goals first
        | have := (hW ((n : ℝ) / N)).1; linarith
        | have he := hone ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩
          change W ((n : ℝ) / N) = 1 at he
          rw [he]
          norm_num
    _ = (low.card : ℝ) + (high.card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simp [low, high]
    _ ≤ _ := by
      have hl' : (low.card : ℝ) ≤ M + 1 := by exact_mod_cast hl
      have hh' : (high.card : ℝ) ≤ M + 1 := by exact_mod_cast hh
      linarith

private theorem product_error {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    (f g : ℕ → ℝ)
    (hf : average N (fun n => (f n - 1) ^ 2) ≤ η ^ 2)
    (hg : average N (fun n => (g n - 1) ^ 2) ≤ η ^ 2) :
    average N (fun n => |f n * g n - 1|) ≤ η ^ 2 + 2 * η := by
  let A := (1 + 1 / η) / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpoint (x y : ℝ) :
      |(x + 1) * (y + 1) - 1| ≤ A * (x ^ 2 + y ^ 2) + η := by
    have hxy : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    have hl (z : ℝ) : |z| ≤ z ^ 2 / (2 * η) + η / 2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (show 0 < 2 * η by positivity)]
      nlinarith [sq_nonneg (|z| - η), sq_abs z]
    calc
      _ = |x * y + x + y| := by congr 1; ring
      _ ≤ |x * y| + |x| + |y| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by
        have h := add_le_add (add_le_add hxy (hl x)) (hl y)
        convert h using 1
        dsimp [A]
        field_simp
        ring
  calc
    _ ≤ average N (fun n => A * ((f n - 1) ^ 2 + (g n - 1) ^ 2) + η) := by
      apply average_mono
      intro n _
      simpa only [sub_add_cancel] using hpoint (f n - 1) (g n - 1)
    _ ≤ _ := by
      rw [average_add, average_const hN, average_mul, average_add]
      have h := mul_le_mul_of_nonneg_left (add_le_add hf hg) hA
      calc
        _ ≤ A * (η ^ 2 + η ^ 2) + η := add_le_add_left h _
        _ = _ := by dsimp [A]; field_simp; ring

/-- The finite inner sum is the manuscript's sum over all positive integers.
The summand at zero vanishes as well. -/
theorem bandSum_eq_tsum {N : ℕ} (hN : 0 < N) {a b c : ℝ} {W : ℝ → ℝ}
    (hW : tsupport W ⊆ Set.Ioo 0 1) (v : ShiftSpec.Phase) :
    bandSum W v N a b c =
      ∑ p ∈ primeBand N a b, ∑ q ∈ primeBand N b c, ∑' l : ℕ,
        (v p : ℂ) * (v q : ℂ) * (v l : ℂ) * (W ((p : ℝ) * q * l / N) : ℂ) := by
  unfold bandSum
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  symm
  apply tsum_eq_sum
  intro l hl
  have hz : W 0 = 0 := by
    by_contra h
    exact (lt_irrefl (0 : ℝ)) (hW (subset_tsupport _ h)).1
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp [hz]
  · have hlarge : N < l := by
      exact lt_of_not_ge (fun h => hl (mem_Icc.mpr ⟨hlpos, h⟩))
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (band_prime hp).1.one_lt.le
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (band_prime hq).1.one_lt.le
    have harg : 1 ≤ (p : ℝ) * q * l / N := by
      rw [le_div_iff₀ (show (0 : ℝ) < N by positivity), one_mul]
      calc
        (N : ℝ) ≤ l := by exact_mod_cast hlarge.le
        _ ≤ (p : ℝ) * q * l := by
          have h := mul_le_mul hp₁ hq₁ (by norm_num) (by linarith)
          simpa using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg l)
    simp [cutoff_value_zero hW harg]

private theorem sum_multiples {N d : ℕ} (hd : 0 < d) (F : ℕ → ℂ)
    (hF : ∀ n, N < n → F n = 0) :
    (∑ l ∈ Icc 1 N, F (d * l)) = ∑ n ∈ Icc 1 N, if d ∣ n then F n else 0 := by
  rw [← sum_filter]
  calc
    _ = ∑ l ∈ (Icc 1 N).filter (fun l => d * l ≤ N), F (d * l) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro l hl hl'
      exact hF _ (lt_of_not_ge (fun h => hl' (mem_filter.mpr ⟨hl, h⟩)))
    _ = _ := by
      refine sum_bij (fun l _ => d * l) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro l hl
        obtain ⟨hl, hdl⟩ := mem_filter.mp hl
        exact mem_filter.mpr
          ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (mem_Icc.mp hl).1, hdl⟩, dvd_mul_right _ _⟩
      · intro l₁ _ l₂ _ he
        exact Nat.eq_of_mul_eq_mul_left hd he
      · intro n hn
        obtain ⟨hn, l, rfl⟩ := mem_filter.mp hn
        obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
        have hl : 1 ≤ l := by
          by_contra! h
          interval_cases l
          simp at hn₁
        exact ⟨l, mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hl, (Nat.le_mul_of_pos_left _ hd).trans hn₂⟩, hn₂⟩, rfl⟩

/-- Expand the product of divisor counts and parametrize common multiples by `p*q*l`. -/
private theorem bandSum_eq {N : ℕ} (hN : 0 < N) {a b c : ℝ} {W : ℝ → ℝ}
    (hW : tsupport W ⊆ Set.Ioo 0 1) (v : ShiftSpec.Phase) :
    bandSum W v N a b c =
      ∑ n ∈ Icc 1 N, (v n : ℂ) * (W ((n : ℝ) / N) : ℂ) *
        ((∑ p ∈ primeBand N a b, divides p n) : ℝ) *
        ((∑ q ∈ primeBand N b c, divides q n) : ℝ) := by
  let F (n : ℕ) : ℂ := (v n : ℂ) * (W ((n : ℝ) / N) : ℂ)
  have hF (n : ℕ) (hn : N < n) : F n = 0 := by
    have hx : 1 ≤ (n : ℝ) / N := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hn.le
    simp [F, cutoff_value_zero hW hx]
  unfold bandSum
  calc
    _ = ∑ p ∈ primeBand N a b, ∑ q ∈ primeBand N b c,
        ∑ n ∈ Icc 1 N, if p * q ∣ n then F n else 0 := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      have hp₀ := (band_prime hp).1.pos
      have hq₀ := (band_prime hq).1.pos
      rw [← sum_multiples (Nat.mul_pos hp₀ hq₀) F hF]
      apply sum_congr rfl
      intro l hl
      simp [F, ShiftLimits.Phase.map_mul v (Nat.mul_pos hp₀ hq₀) (mem_Icc.mp hl).1,
        ShiftLimits.Phase.map_mul v hp₀ hq₀, Nat.cast_mul]
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ primeBand N a b, ∑ q ∈ primeBand N b c,
        if p * q ∣ n then F n else 0 := by
      calc
        _ = ∑ p ∈ primeBand N a b, ∑ n ∈ Icc 1 N, ∑ q ∈ primeBand N b c,
            if p * q ∣ n then F n else 0 := by
          exact sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n _
      push_cast
      simp only [mul_sum, sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      obtain ⟨hp', _, hp₁⟩ := band_prime hp
      obtain ⟨hq', hq₁, _⟩ := band_prime hq
      have hpq : p ≠ q := by
        intro h
        subst q
        exact (not_lt_of_ge hp₁) hq₁
      have hc := (Nat.coprime_primes hp' hq').mpr hpq
      have he : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;> simp [F, he, divides, hpn, hqn]

private theorem weighted_difference (I : Finset ℕ) (F : ℕ → ℂ) (w : ℕ → ℝ)
    (hF : ∀ n ∈ I, ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ I, F n) - ∑ n ∈ I, F n * (w n : ℂ)‖ ≤
      ∑ n ∈ I, |1 - w n| := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [← mul_one_sub, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hF n hn)

theorem meanBands : meanBandsStatement := by
  intro δ hδ hδ₁
  let ε := δ / 32
  let η := δ / 16
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨W, hWsmooth, hWcompact, hWsupport, hW, hWone⟩ :=
    exists_cutoff hε (by dsimp [ε]; linarith)
  let T := 1 + 4 / η ^ 2
  have hT : 0 < T := by dsimp [T]; positivity
  let c : ℝ := 1 / 8
  let b := c / Real.exp T
  let a := b / Real.exp T
  have hc : 0 < c := by dsimp [c]; norm_num
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr
      (lt_mul_of_one_lt_right hb (by simpa using Real.exp_lt_exp.mpr hT))
  have hbc : b < c := by
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr
      (lt_mul_of_one_lt_right hc (by simpa using Real.exp_lt_exp.mpr hT))
  have hlog₁ : Real.log (b / a) = T := by
    dsimp only [a]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hb.ne', Real.log_exp]
  have hlog₂ : Real.log (c / b) = T := by
    dsimp only [b]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne', Real.log_exp]
  let H := max 1 (4 / η ^ 2)
  have hH : H < T := by
    dsimp [H, T]
    exact max_lt (by linarith [show 0 < 4 / η ^ 2 by positivity]) (by linarith)
  have ht₁ := bandMassTendsto a b ha hab
  have ht₂ := bandMassTendsto b c hb hbc
  rw [hlog₁] at ht₁
  rw [hlog₂] at ht₂
  have hcut : ∀ᶠ N : ℕ in atTop, 16 / δ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℕ)).and ((ht₁.eventually_const_lt hH).and
      ((ht₂.eventually_const_lt hH).and hcut)))
  have hN₀pos : 0 < N₀ := (hN₀ _ le_rfl).1
  have hc' : c < 1 / 4 := by dsimp [c]; norm_num
  refine ⟨W, ε, a, b, c, N₀, hWsmooth, hWcompact, hWsupport, hW, hε,
    by dsimp [ε]; linarith, hWone, ha, hab, hbc, hc', hN₀pos, ?_⟩
  intro N hN
  obtain ⟨hNpos, h₁, h₂, hn⟩ := hN₀ N hN
  let L₁ := bandMass N a b
  let L₂ := bandMass N b c
  have hL₁ : 1 ≤ L₁ := (le_max_left _ _).trans h₁.le
  have hL₂ : 1 ≤ L₂ := (le_max_left _ _).trans h₂.le
  have hL₁pos : 0 < L₁ := zero_lt_one.trans_le hL₁
  have hL₂pos : 0 < L₂ := zero_lt_one.trans_le hL₂
  refine ⟨hL₁pos, hL₂pos, ?_⟩
  intro v hv
  let f (n : ℕ) := (∑ p ∈ primeBand N a b, divides p n) / L₁
  let g (n : ℕ) := (∑ q ∈ primeBand N b c, divides q n) / L₂
  let F (n : ℕ) : ℂ := (v n : ℂ) * (W ((n : ℝ) / N) : ℂ)
  let I := Icc 1 N
  let U := ∑ n ∈ I, (v n : ℂ)
  let V := ∑ n ∈ I, F n
  let Z := ∑ n ∈ I, F n * ((f n * g n : ℝ) : ℂ)
  have hV : 3 * δ * (N : ℝ) / 4 ≤ ‖V‖ := by
    have hdiff : ‖U - V‖ ≤ δ * (N : ℝ) / 4 := by
      refine (weighted_difference I (fun n => (v n : ℂ)) _ (by simp)).trans
        ((cutoff_error hNpos hε hW hWone).trans ?_)
      have hn' := (div_le_iff₀ hδ).mp hn
      dsimp [ε]
      nlinarith
    linarith [norm_sub_norm_le U V]
  have hf := band_variance hNpos ((hbc.trans hc').le) hη hL₁
    ((le_max_right _ _).trans h₁.le)
  have hg := band_variance hNpos hc'.le hη hL₂ ((le_max_right _ _).trans h₂.le)
  have hp := product_error hNpos hη f g hf hg
  have hZ : δ * (N : ℝ) / 2 ≤ ‖Z‖ := by
    have hdiff : ‖V - Z‖ ≤ δ * (N : ℝ) / 4 := by
      refine (weighted_difference I F (fun n => f n * g n) ?_).trans ?_
      · intro n _
        simpa [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW _).1]
          using (hW ((n : ℝ) / N)).2
      · have hηbound : η ^ 2 + 2 * η ≤ δ / 4 := by
          have hh := mul_le_mul_of_nonneg_left hδ₁ hδ.le
          dsimp [η]
          nlinarith
        unfold average at hp
        simp only [abs_sub_comm (1 : ℝ)]
        have h := (div_le_iff₀ (show (0 : ℝ) < N by positivity)).mp hp
        refine h.trans ?_
        have h' := mul_le_mul_of_nonneg_right hηbound (Nat.cast_nonneg N)
        linarith
    linarith [norm_sub_norm_le V Z]
  have heq : bandSum W v N a b c = ((L₁ * L₂ : ℝ) : ℂ) * Z := by
    rw [bandSum_eq hNpos hWsupport]
    dsimp only [Z, F, f, g, I]
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    push_cast
    have h₁' : (L₁ : ℂ) ≠ 0 := by exact_mod_cast hL₁pos.ne'
    have h₂' : (L₂ : ℂ) ≠ 0 := by exact_mod_cast hL₂pos.ne'
    field_simp
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hL₁pos.le hL₂pos.le)]
  calc
    _ = (L₁ * L₂) * (δ * (N : ℝ) / 2) := by dsimp [L₁, L₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)

end
end ComplexShiftLimits.MeanBands
