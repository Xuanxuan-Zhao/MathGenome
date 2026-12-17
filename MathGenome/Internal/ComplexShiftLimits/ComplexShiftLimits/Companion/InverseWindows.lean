import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InverseWindows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WindowIntegral
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeFacts

open Filter
open LocalUniformity (ArithmeticSequence OneBounded zeroExtend)
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.InverseWindows

private theorem window_le_one {s m : ℕ} (hs : 2 ≤ s)
    {v : ArithmeticSequence} (hv : OneBounded v) {u : ℕ} (hu : 0 < u) :
    CubeWindowsSpec.aValue s m v u ≤ 1 := by
  change CubeWindows.A s m v u ≤ 1
  rw [← WindowIntegral.unitCell s m v u ((u : ℝ) - 1) hu le_rfl (by linarith)]
  refine (CubeFacts.intervalBounds _ (zeroExtend v) hs (fun t _ => ?_)).2
  unfold zeroExtend
  split
  · rename_i ht
    exact hv _ (by omega)
  · simp

/-- If every dyadic piece above `q` has small sum, the prefix sum is bounded
by the discarded length plus the threshold times the full length. -/
private theorem sum_dyadic_le (w : ℕ → ℝ) (hw : ∀ u, 0 < u → w u ≤ 1)
    (q : ℕ) (d : ℝ) (hd : 0 ≤ d) (R : ℕ)
    (h : ∀ i < R, ∑ u ∈ Finset.Ioc (2 ^ i * q) (2 * (2 ^ i * q)), w u ≤
      d * ((2 ^ i * q : ℕ) : ℝ)) :
    ∑ u ∈ Finset.Ioc 0 (2 ^ R * q), w u ≤ (q : ℝ) + d * ((2 ^ R * q : ℕ) : ℝ) := by
  induction R with
  | zero =>
      simp only [pow_zero, one_mul]
      calc
        _ ≤ ∑ u ∈ Finset.Ioc 0 q, (1 : ℝ) :=
          Finset.sum_le_sum fun u hu => hw u (Finset.mem_Ioc.mp hu).1
        _ = (q : ℝ) := by simp
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg _))
  | succ R ih =>
      have hh := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have ht := h R (Nat.lt_succ_self R)
      have heq : 2 ^ (R + 1) * q = 2 * (2 ^ R * q) := by rw [pow_succ']; ac_rfl
      rw [heq, ← Finset.sum_Ioc_consecutive w (Nat.zero_le (2 ^ R * q)) (by omega)]
      calc
        _ ≤ ((q : ℝ) + d * ((2 ^ R * q : ℕ) : ℝ)) + d * ((2 ^ R * q : ℕ) : ℝ) :=
          add_le_add hh ht
        _ = _ := by push_cast; ring

private theorem find_dyadic_window {s m R q : ℕ} {v : ArithmeticSequence}
    (hs : 2 ≤ s) (hv : OneBounded v) (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (hR : (2 : ℝ)⁻¹ ^ R < c / 8)
    (hmean : c / 4 ≤ (∑ u ∈ Finset.Icc 1 (2 ^ R * q), CubeWindowsSpec.aValue s m v u) /
      ((2 ^ R * q : ℕ) : ℝ)) :
    ∃ X r : ℕ, 1 ≤ r ∧ r ≤ R ∧ 2 ^ R * q = 2 ^ r * X ∧
      c / 8 ≤ AnalyticDataSpec.meanLocalGowers s v X m := by
  classical
  let w := CubeWindowsSpec.aValue s m v
  have hY : 0 < (2 ^ R * q : ℕ) := by positivity
  have hYreal : 0 < ((2 ^ R * q : ℕ) : ℝ) := by exact_mod_cast hY
  have hsmall : (q : ℝ) < (c / 8) * ((2 ^ R * q : ℕ) : ℝ) := by
    calc
      (q : ℝ) = (2 : ℝ)⁻¹ ^ R * ((2 ^ R * q : ℕ) : ℝ) := by
        push_cast
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ < _ := mul_lt_mul_of_pos_right hR hYreal
  by_contra! hfail
  have hsum := sum_dyadic_le w (fun _ hu => window_le_one hs hv hu) q (c / 8)
      (by positivity) R (fun i hi => by
        let X := 2 ^ i * q
        have hX : 0 < (X : ℝ) := by positivity
        have heq : 2 ^ R * q = 2 ^ (R - i) * X := by
          dsimp [X]
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le]
        have hlt := hfail X (R - i) (by omega) (by omega) heq
        change AnalyticData.meanLocalGowers s v X m < c / 8 at hlt
        rw [WindowIntegral.meanLocalGowers, Finset.expect_eq_sum_div_card, Nat.card_Ioc,
          show 2 * X - X = X by omega] at hlt
        exact ((div_lt_iff₀ hX).mp hlt).le)
  have hindices : Finset.Icc 1 (2 ^ R * q) = Finset.Ioc 0 (2 ^ R * q) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hindices] at hmean
  have hsumLarge := (le_div_iff₀ hYreal).mp hmean
  change (c / 4) * ((2 ^ R * q : ℕ) : ℝ) ≤ ∑ u ∈ Finset.Ioc 0 (2 ^ R * q), w u at hsumLarge
  linarith

theorem select : InverseWindowsSpec.selectStatement := by
  intro s N v B L c hs hNpos hN hv hc hB hcomp hlim
  obtain ⟨a, b, ha, hb, hab⟩ := hcomp
  have hlog : Tendsto (fun j => Real.log (N j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hev (n : ℕ) : ∀ᶠ j in atTop, ((n + 1 : ℕ) : ℝ) ≤ Real.log (N j) ∧
      c / 4 ≤ ArrayDataSpec.windowAverage s (n + 1) (B (n + 1)) (N j) (v j) := by
    obtain ⟨hl, ht⟩ := hlim (n + 1) (Nat.succ_pos n)
    filter_upwards [hlog.eventually_ge_atTop ((n + 1 : ℕ) : ℝ),
        ht.eventually_const_lt (show c / 4 < L (n + 1) by linarith)] with j hj hj'
    exact ⟨hj, hj'.le⟩
  obtain ⟨σ, hσ, hdiag⟩ := extraction_forall_of_eventually hev
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (show 0 < c / 8 by positivity)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ R / a)
  let Y (n : ℕ) := 4 * B (n + 1) * N (σ n)
  let lo : ℝ := 4 * a / (2 : ℝ) ^ R
  let hi : ℝ := 4 * b
  let good (n X : ℕ) : Prop :=
      N (σ n) ≤ X ∧ n + 1 ≤ X ∧
      lo * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ) ≤ (X : ℝ) ∧
      (X : ℝ) ≤ hi * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ) ∧
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ Y n = 2 ^ r * X) ∧
      c / 8 ≤ AnalyticDataSpec.meanLocalGowers s (v (σ n)) X (n + 1 : ℕ)
  have hpick : ∀ᶠ n : ℕ in atTop, ∃ X : ℕ, good n X := by
    have hsuc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    filter_upwards [hsuc.eventually hab, hsuc.eventually_ge_atTop K] with n hn hnK
    have haK : (2 : ℝ) ^ R ≤ a * ((n + 1 : ℕ) : ℝ) := by
      have hnKreal : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hnK
      have h := (div_le_iff₀ ha).mp (hK.trans hnKreal)
      simpa only [mul_comm] using h
    have hpowB : 2 ^ R ≤ B (n + 1) := by exact_mod_cast haK.trans hn.1
    obtain ⟨_, e, he⟩ := hB (n + 1) (Nat.succ_pos n)
    have hRe : R ≤ e := by
      rw [he] at hpowB
      exact (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).le_iff_le.mp hpowB
    let q := 4 * 2 ^ (e - R) * N (σ n)
    have hq : 0 < q := by dsimp [q]; have := hNpos (σ n); positivity
    have hYq : Y n = 2 ^ R * q := by
      dsimp [Y, q]
      have hepow : 2 ^ e = 2 ^ R * 2 ^ (e - R) := by
        rw [← pow_add, Nat.add_sub_of_le hRe]
      rw [he, hepow]
      ring
    have hmean := (hdiag n).2
    change c / 4 ≤ (∑ u ∈ Finset.Icc 1 (Y n), CubeWindowsSpec.aValue s (n + 1) (v (σ n)) u) /
        ((Y n : ℕ) : ℝ) at hmean
    rw [hYq] at hmean
    obtain ⟨X, r, hr, hrR, hXeq, hXmean⟩ :=
      find_dyadic_window hs (hv (σ n)) hq hc hR hmean
    have hYeq : Y n = 2 ^ r * X := hYq.trans hXeq
    have hYr : (Y n : ℝ) = (2 : ℝ) ^ r * (X : ℝ) := by exact_mod_cast hYeq
    have hYreal : (Y n : ℝ) = 4 * (B (n + 1) : ℝ) * (N (σ n) : ℝ) := by
      simp [Y]
    have hYle : (Y n : ℝ) ≤ (2 : ℝ) ^ R * (X : ℝ) := by
      rw [hYr]
      exact mul_le_mul_of_nonneg_right
        ((pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)) hrR) (Nat.cast_nonneg _)
    have hlo : lo * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ) ≤ (X : ℝ) := by
      apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ R by positivity)
      calc
        _ = 4 * (a * ((n + 1 : ℕ) : ℝ)) * (N (σ n) : ℝ) := by
          dsimp [lo]
          field_simp
        _ ≤ (Y n : ℝ) := by rw [hYreal]; gcongr; exact hn.1
        _ ≤ _ := hYle
    have hone : 1 ≤ lo * ((n + 1 : ℕ) : ℝ) := by
      have hh : 1 ≤ (a * ((n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ R :=
        (one_le_div (by positivity)).mpr haK
      calc
        (1 : ℝ) ≤ 4 * ((a * ((n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ R) := by linarith
        _ = _ := by dsimp [lo]; ring
    have hNX : N (σ n) ≤ X := by
      exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (N (σ n))) hone).trans hlo)
    have hmN : n + 1 ≤ N (σ n) := by
      have hlogN := Real.log_le_sub_one_of_pos (show 0 < (N (σ n) : ℝ) by exact_mod_cast hNpos (σ n))
      have hmNreal : ((n + 1 : ℕ) : ℝ) ≤ (N (σ n) : ℝ) :=
        (hdiag n).1.trans (hlogN.trans (sub_le_self _ zero_le_one))
      exact_mod_cast hmNreal
    have hhi : (X : ℝ) ≤ hi * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ) := calc
      _ ≤ (Y n : ℝ) := by
        rw [hYr]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
      _ = _ := hYreal
      _ ≤ _ := by
        change 4 * (B (n + 1) : ℝ) * (N (σ n) : ℝ) ≤ 4 * b * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ)
        rw [mul_assoc (4 : ℝ) b]
        gcongr
        exact hn.2
    exact ⟨X, hNX, hmN.trans hNX, hlo, hhi, ⟨r, hr, hrR, hYeq⟩, hXmean⟩
  classical
  let X (n : ℕ) : ℕ := if h : ∃ x : ℕ, good n x then h.choose else 0
  have hX : ∀ᶠ n : ℕ in atTop, good n (X n) := by
    filter_upwards [hpick] with n hn
    dsimp only [X]
    rw [dite_eq_left hn]
    exact hn.choose_spec
  exact ⟨σ, X, lo, hi, R, hσ, by dsimp [lo]; positivity, by dsimp [hi]; positivity,
    hR, hdiag, hX⟩

end ComplexShiftLimits.Companion.InverseWindows
