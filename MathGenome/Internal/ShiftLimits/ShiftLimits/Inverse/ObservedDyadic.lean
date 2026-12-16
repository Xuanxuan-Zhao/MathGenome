import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Inverse.ObservedDyadic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.ObservedDyadic

open ObservedDyadicSpec

private theorem wordBounds (s m : ℕ) (hs : 0 < s) (v : Phase) (u : ℕ) :
    0 ≤ OrdinaryV89.A s m v.toArithmeticSequence u ∧
    OrdinaryV89.A s m v.toArithmeticSequence u ≤ 1 := by
  apply OrdinaryV89.AffineCubeCs.intervalGowers_bounds _ _ hs
  intro x _
  exact OrdinaryV89.zeroExtend_mem_K _ (fun n _ ↦ (Circle.norm_coe (v n)).le) _

private theorem existsDilation (K₂ ρ : ℝ) (m : ℕ) :
    ∃ k : ℕ, admissibleDilation K₂ ρ m (2 ^ k) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (max (max (64 : ℝ) (4 * (m : ℝ))) (2 * K₂ * (m : ℝ) / ρ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  let M := max (64 : ℝ) (4 * (m : ℝ))
  have hM : M ≤ (2 : ℝ) ^ k := (le_max_left M (2 * K₂ * (m : ℝ) / ρ)).trans hk.le
  have h₁ := (le_max_left (64 : ℝ) (4 * (m : ℝ))).trans hM
  have h₂ := (le_max_right (64 : ℝ) (4 * (m : ℝ))).trans hM
  have h₃ := le_max_right (max (64 : ℝ) (4 * (m : ℝ))) (2 * K₂ * (m : ℝ) / ρ)
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂,
    by simpa using h₃.trans hk.le⟩

private theorem leastDilation_le {K₂ ρ : ℝ} (hK₂ : 0 < K₂) (hρ : 0 < ρ)
    {m k : ℕ} (hm : 0 < m) (hk : admissibleDilation K₂ ρ m (2 ^ k))
    (hmin : ∀ j < k, ¬ admissibleDilation K₂ ρ m (2 ^ j)) :
    ((2 ^ k : ℕ) : ℝ) ≤ (2 * (64 + 4 + 2 * K₂ / ρ)) * (m : ℝ) := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hz : 0 ≤ 2 * K₂ / ρ := by positivity
  cases k with
  | zero => have := hk.1; norm_num at this
  | succ j =>
    have hj : ¬ admissibleDilation K₂ ρ m (2 ^ j) :=
      hmin j (Nat.lt_succ_self j)
    by_contra! hlarge
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hlarge
    have h₁ : (64 : ℝ) ≤ 64 * (m : ℝ) := by linarith
    have h₂ : 0 ≤ (2 * K₂ / ρ) * (m : ℝ) := by positivity
    apply hj
    refine ⟨?_, ?_, ?_⟩
    · have : (64 : ℝ) ≤ (2 : ℝ) ^ j := by nlinarith
      exact_mod_cast this
    · have : (4 : ℝ) * m ≤ (2 : ℝ) ^ j := by nlinarith
      exact_mod_cast this
    · rw [show 2 * K₂ * (m : ℝ) / ρ = (2 * K₂ / ρ) * m by ring,
        Nat.cast_pow, Nat.cast_ofNat]
      nlinarith

private theorem prefixSum_bound (f : ℕ → ℝ) (hf : ∀ u, f u ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (q : ℕ) :
    ∀ k : ℕ,
      (∀ j : ℕ, j < k →
        (∑ u ∈ Ioc (2 ^ j * q) (2 * (2 ^ j * q)), f u) ≤ t * ((2 ^ j * q : ℕ) : ℝ)) →
      (∑ u ∈ Ioc 0 (2 ^ k * q), f u) ≤ (q : ℝ) + t * ((2 ^ k * q : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, one_mul]
    calc
      _ ≤ ∑ u ∈ Ioc 0 q, (1 : ℝ) := sum_le_sum fun u _ ↦ hf u
      _ = (q : ℝ) := by simp
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    intro h
    have hsplit : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ]; ring
    have hlast := h k (Nat.lt_succ_self k)
    have hprev := ih fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k))
    rw [hsplit, ← sum_Ioc_consecutive f (Nat.zero_le (2 ^ k * q)) (by omega)]
    push_cast at *
    linarith

private theorem dyadicPiece (f : ℕ → ℝ) (hf : ∀ u, f u ≤ 1)
    {t : ℝ} (ht : 0 < t) {k q : ℕ} (hq : 0 < q)
    (hsmall : (1 : ℝ) / (2 : ℝ) ^ k < t)
    (hmean : 2 * t ≤ (∑ u ∈ Icc 1 (2 ^ k * q), f u) / ((2 ^ k * q : ℕ) : ℝ)) :
    ∃ r X : ℕ, 1 ≤ r ∧ r ≤ k ∧ 0 < X ∧ 2 ^ r * X = 2 ^ k * q ∧
      t ≤ (∑ u ∈ Ioc X (2 * X), f u) / (X : ℝ) := by
  have hY : (0 : ℝ) < ((2 ^ k * q : ℕ) : ℝ) := by positivity
  have hmass : (q : ℝ) < t * ((2 ^ k * q : ℕ) : ℝ) := by
    have hs := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hsmall
    push_cast
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      mul_lt_mul_of_pos_right hs (show (0 : ℝ) < q by exact_mod_cast hq)
  have hI (n : ℕ) : Icc 1 n = Ioc 0 n := by
    ext u
    simp only [mem_Icc, mem_Ioc]
    omega
  by_contra! hbad
  have hpieces (j : ℕ) (hj : j < k) :
      (∑ u ∈ Ioc (2 ^ j * q) (2 * (2 ^ j * q)), f u) ≤ t * ((2 ^ j * q : ℕ) : ℝ) := by
    let X := 2 ^ j * q
    have hX : 0 < X := by dsimp [X]; positivity
    have heq : 2 ^ (k - j) * X = 2 ^ k * q := by
      rw [show X = 2 ^ j * q from rfl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
    exact ((div_lt_iff₀ (by exact_mod_cast hX)).mp
      (hbad (k - j) X (by omega) (by omega) hX heq)).le
  have hub := prefixSum_bound f hf t ht.le q k hpieces
  rw [hI] at hmean
  have hlb := (le_div_iff₀ hY).mp hmean
  linarith

theorem extraction : extractionStatement := by
  classical
  intro s v N L c₀ K₁ K₂ hs hN hNtop hc₀ hK₁ hK₂ hlim hprefix
  let ρ : ℝ := (c₀ / K₁) ^ (2 ^ s : ℕ)
  let c : ℝ := ρ / 8
  change ∃ (B l : ℕ → ℕ) (r₀ : ℕ) (C a b : ℝ), _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let k (m : ℕ) := Nat.find (existsDilation K₂ ρ m)
  let B (m : ℕ) := 2 ^ k m
  let C : ℝ := 2 * (64 + 4 + 2 * K₂ / ρ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB (m : ℕ) : admissibleDilation K₂ ρ m (B m) :=
    Nat.find_spec (existsDilation K₂ ρ m)
  have hBu (m : ℕ) (hm : 0 < m) : (B m : ℝ) ≤ C * (m : ℝ) :=
    leastDilation_le hK₂ hρ hm (hB m) fun _ hj ↦ Nat.find_min (existsDilation K₂ ρ m) hj
  have hL (m : ℕ) (hm : 0 < m) : c ≤ L m (B m) := by
    obtain ⟨h64, h4m, hK⟩ := hB m
    have hBp : 0 < (B m : ℝ) := by positivity
    have hlim' := hlim m (k m) hm
    have hL₀ : 0 ≤ L m (B m) := ge_of_tendsto' hlim' fun l ↦ by
      unfold prefixMean
      exact div_nonneg (sum_nonneg fun u _ ↦ (wordBounds s m (by omega) v u).1) (by positivity)
    let z := 4 * L m (B m) + K₂ * (m : ℝ) / (B m : ℝ)
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hp : c₀ / K₁ ≤ z ^ (1 / (2 : ℝ) ^ s) :=
      (div_le_iff₀ hK₁).mpr (by
        simpa only [mul_comm K₁] using hprefix m (k m) hm h64 h4m)
    have hpow := Real.rpow_inv_natCast_pow (n := 2 ^ s) hz (by positivity)
    push_cast at hpow
    rw [← one_div] at hpow
    have hr : ρ ≤ z := hpow ▸ (pow_le_pow_left₀ (by positivity) hp (2 ^ s : ℕ))
    have hsmall : K₂ * (m : ℝ) / (B m : ℝ) ≤ ρ / 2 := by
      have hK' := (div_le_iff₀ hρ).mp hK
      apply (div_le_iff₀ hBp).mpr
      linarith [hK']
    dsimp [c, z] at *
    linarith
  have hlog : Tendsto (fun l ↦ Real.log (N l : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hNtop)
  obtain ⟨l, hl, hlate⟩ := extraction_forall_of_eventually
    (P := fun m l ↦ 0 < m → (m : ℝ) ≤ Real.log (N l : ℝ) ∧
      c / 2 ≤ prefixMean s m (B m) (N l) v) (by
    intro m
    by_cases hm : 0 < m
    · have hmean : ∀ᶠ l in atTop, c / 2 < prefixMean s m (B m) (N l) v :=
        (hlim m (k m) hm).eventually (lt_mem_nhds (show c / 2 < L m (B m) by
          linarith [hL m hm]))
      filter_upwards [hlog.eventually_ge_atTop (m : ℝ), hmean] with l hlog' hm'
      exact fun _ ↦ ⟨hlog', hm'.le⟩
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim)
  obtain ⟨r₀, hr₀⟩ := pow_unbounded_of_one_lt (1 / (c / 4)) (by norm_num : (1 : ℝ) < 2)
  have hsmall : (1 : ℝ) / (2 : ℝ) ^ r₀ < c / 4 := by
    have h := (div_lt_iff₀ (by positivity : 0 < c / 4)).mp hr₀
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r₀)).mpr
    simpa only [mul_comm] using h
  refine ⟨B, l, r₀, C, 16 / (2 : ℝ) ^ r₀, 4 * C, hl, by positivity, by positivity, hsmall,
    ?_, ?_⟩
  · intro m hm
    refine ⟨⟨k m, rfl⟩, hB m, ?_, hBu m hm, hL m hm, hlate m hm⟩
    intro j hj
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (Nat.find_min' (existsDilation K₂ ρ m) hj)
  · filter_upwards [eventually_ge_atTop (2 ^ r₀ : ℕ)] with m hm
    have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
    have hkm : r₀ ≤ k m := by
      apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      exact hm.trans ((show m ≤ 4 * m by omega).trans (hB m).2.1)
    let Y := 4 * B m * N (l m)
    have hY : 0 < Y := mul_pos (by dsimp [B]; positivity) (hN (l m))
    have hdB : 2 ^ r₀ ∣ B m := pow_dvd_pow 2 hkm
    have hd : 2 ^ r₀ ∣ Y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdB 4) _
    refine ⟨hd, ?_⟩
    obtain ⟨q, hq⟩ := hd
    have hq₀ : 0 < q := by
      have hprod := hY
      rw [hq] at hprod
      exact Nat.pos_of_ne_zero fun hqz ↦ by simp [hqz] at hprod
    have hmean := (hlate m hm₀).2
    change c / 2 ≤ (∑ u ∈ Icc 1 Y, OrdinaryV89.A s m v.toArithmeticSequence u) / (Y : ℝ) at hmean
    rw [hq] at hmean
    obtain ⟨r, X, hr, hr', hX, heq, hmeanX⟩ :=
      dyadicPiece (OrdinaryV89.A s m v.toArithmeticSequence)
        (fun u ↦ (wordBounds s m (by omega) v u).2) (by positivity) hq₀ hsmall
        (by rwa [show 2 * (c / 4) = c / 2 by ring])
    rw [← hq] at heq
    have heqR : (2 : ℝ) ^ r * (X : ℝ) = 4 * (B m : ℝ) * (N (l m) : ℝ) := by
      exact_mod_cast (show 2 ^ r * X = 4 * B m * N (l m) from heq)
    have hp₁ : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hp₂ : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ r₀ := pow_le_pow_right₀ (by norm_num) hr'
    have hBl : (4 : ℝ) * (m : ℝ) ≤ (B m : ℝ) := by exact_mod_cast (hB m).2.1
    have hN₀ : 0 ≤ (N (l m) : ℝ) := by positivity
    refine ⟨r, X, hr, hr', hX, heq, ?_, ?_, hmeanX⟩
    · have hbound : 16 * (m : ℝ) * (N (l m) : ℝ) ≤ (2 : ℝ) ^ r₀ * X := calc
        _ ≤ 4 * (B m : ℝ) * (N (l m) : ℝ) := by
          rw [show (16 : ℝ) * m = 4 * (4 * m) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBl (by norm_num)) hN₀
        _ = _ := heqR.symm
        _ ≤ _ := by gcongr
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (X : ℝ)] using hbound)
    · calc
        (X : ℝ) ≤ (2 : ℝ) ^ r * (X : ℝ) := le_mul_of_one_le_left (by positivity) hp₁
        _ = _ := heqR
        _ ≤ _ := by
          rw [mul_assoc (4 : ℝ) C (m : ℝ)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hBu m hm₀) (by norm_num)) hN₀

end ShiftLimits.ObservedDyadic
