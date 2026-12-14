import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SquareRemoval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace LocalUniformity.SquareRemoval

noncomputable section

abbrev cutoff := SquareRemovalSpec.cutoff

theorem cutoff_periodic (P : ℝ) (_ : 2 ≤ P) :
    Function.Periodic (cutoff P) (∏ p ∈ primesUpTo P, p ^ 2) := by
  intro m
  unfold cutoff SquareRemovalSpec.cutoff
  apply Finset.prod_congr rfl
  intro p hp
  have hd := Finset.dvd_prod_of_mem (fun p : ℕ => p ^ 2) hp
  have hiff : p ^ 2 ∣ m + (∏ p ∈ primesUpTo P, p ^ 2) ↔ p ^ 2 ∣ m :=
    (Nat.dvd_add_iff_left hd).symm
  by_cases h : p ^ 2 ∣ m
  · simp only [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · simp only [ite_eq_right (h ∘ hiff.mp), ite_eq_right h]

private theorem cutoff_eq_zero (P : ℝ) {m p : ℕ}
    (hp : p ∈ primesUpTo P) (hd : p ^ 2 ∣ m) : cutoff P m = 0 := by
  unfold cutoff SquareRemovalSpec.cutoff
  exact Finset.prod_eq_zero hp (by simp [hd])

private theorem cutoff_eq_one (P : ℝ) (m : ℕ)
    (h : ∀ p ∈ primesUpTo P, ¬ p ^ 2 ∣ m) : cutoff P m = 1 := by
  unfold cutoff SquareRemovalSpec.cutoff
  exact Finset.prod_eq_one fun p hp => by simp [h p hp]

private def largePrimes (P M : ℝ) : Finset ℕ :=
  (primesUpTo M).filter fun p => P < (p : ℝ)

private theorem cutoff_error_le (P M : ℝ) {m : ℕ} (hm : 0 < m) (hmM : (m : ℝ) ≤ M) :
    ‖cutoff P m - moebius m ^ 2‖ ≤
      ∑ p ∈ largePrimes P M, (if p ^ 2 ∣ m then (1 : ℝ) else 0) := by
  classical
  have hnonneg : ∀ p : ℕ, 0 ≤ (if p ^ 2 ∣ m then (1 : ℝ) else 0) := by
    intro p
    split <;> norm_num
  have hsum_nonneg : 0 ≤ ∑ p ∈ largePrimes P M, (if p ^ 2 ∣ m then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun p _ => hnonneg p
  rw [Arith.moebius_sq m hm]
  by_cases hs : Squarefree m
  · have hu := Nat.squarefree_iff_prime_squarefree.mp hs
    have hc := cutoff_eq_one P m fun p hp => by
      simpa only [pow_two] using hu p ((mem_primesUpTo P p).mp hp).1
    simpa only [ite_eq_left hs, hc, sub_self, norm_zero] using hsum_nonneg
  · rw [ite_eq_right hs]
    by_cases hsmall : ∃ p ∈ primesUpTo P, p ^ 2 ∣ m
    · obtain ⟨p, hp, hd⟩ := hsmall
      simpa only [cutoff_eq_zero P hp hd, sub_self, norm_zero] using hsum_nonneg
    · push Not at hsmall
      rw [cutoff_eq_one P m hsmall, sub_zero, norm_one]
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p, hp, hd⟩ := hs
      have hd' : p ^ 2 ∣ m := by simpa only [pow_two] using hd
      have hpm : p ≤ m := (Nat.le_mul_self p).trans (Nat.le_of_dvd hm hd)
      have hpP : P < (p : ℝ) := lt_of_not_ge fun h =>
        hsmall p ((mem_primesUpTo P p).mpr ⟨hp, h⟩) hd'
      have hmem : p ∈ largePrimes P M := Finset.mem_filter.mpr
        ⟨(mem_primesUpTo M p).mpr ⟨hp, (by exact_mod_cast hpm : (p : ℝ) ≤ m).trans hmM⟩, hpP⟩
      simpa only [ite_eq_left hd'] using
        (Finset.single_le_sum (f := fun q => if q ^ 2 ∣ m then (1 : ℝ) else 0)
          (fun q _ => hnonneg q) hmem)

/-- A finite sum of terms bounded by successive differences. -/
private theorem sum_Ioc_le_sub (f g : ℕ → ℝ) {k l : ℕ} (hkl : k ≤ l)
    (h : ∀ n, k < n → f n ≤ g n - g (n - 1)) :
    (∑ n ∈ Finset.Ioc k l, f n) ≤ g l - g k := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [Finset.sum_Ioc_succ_top hl]
    have hnext := h (l + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hnext
    linarith

private theorem inv_le_log_sub (n : ℕ) (hn : 1 < n) :
    (n : ℝ)⁻¹ ≤ Real.log n - Real.log (↑(n - 1) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (0 : ℝ) < (↑(n - 1) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hn' hp)
  rw [Real.log_div hn'.ne' hp.ne', inv_div] at h
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  convert h using 1
  field_simp
  ring

private theorem harmonic_interval_le (L U ω : ℝ) (hω : 1 ≤ ω)
    (hU : U ≤ ω * L) :
    (∑ n ∈ Finset.Icc (max 1 ⌈L⌉₊) ⌊U⌋₊, (n : ℝ)⁻¹) ≤ 1 + Real.log ω := by
  let k := max 1 ⌈L⌉₊
  let l := ⌊U⌋₊
  change (∑ n ∈ Finset.Icc k l, (n : ℝ)⁻¹) ≤ _
  have hk : 1 ≤ k := le_max_left _ _
  by_cases hkl : k ≤ l
  · have hkL : L ≤ (k : ℝ) := Nat.ceil_le.mp (le_max_right _ _)
    have hlpos : 0 < l := lt_of_lt_of_le (by omega : 0 < k) hkl
    have hlU : (l : ℝ) ≤ U := (Nat.le_floor_iff' hlpos.ne').mp le_rfl
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlpos' : (0 : ℝ) < l := by exact_mod_cast hlpos
    have hrat : (l : ℝ) / k ≤ ω :=
      (div_le_iff₀ hkpos).mpr (hlU.trans (hU.trans (mul_le_mul_of_nonneg_left hkL (by linarith))))
    have hlog := Real.log_le_log (div_pos hlpos' hkpos) hrat
    rw [Real.log_div hlpos'.ne' hkpos.ne'] at hlog
    have hsum := sum_Ioc_le_sub (fun n => (n : ℝ)⁻¹) (fun n => Real.log n) hkl
      (fun n hn => inv_le_log_sub n (by omega))
    have hfirst : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
    have hsplit : Finset.Icc k l = insert k (Finset.Ioc k l) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    linarith
  · rw [Finset.Icc_eq_empty hkl, Finset.sum_empty]
    linarith [Real.log_nonneg hω]

private theorem largePrimes_inv_sq_le (P M : ℝ) (hP : 2 ≤ P) :
    (∑ p ∈ largePrimes P M, ((p : ℝ) ^ 2)⁻¹) ≤ 2 / P := by
  let k := ⌊P⌋₊
  let l := ⌊M⌋₊
  have hsub : largePrimes P M ⊆ Finset.Ioc k l := by
    intro p hp
    obtain ⟨hpM, hpP⟩ := Finset.mem_filter.mp hp
    have h := (mem_primesUpTo M p).mp hpM
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ P)).mpr hpP, Nat.le_floor h.2⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) hsub (fun p _ _ => by positivity)
  have hk : 2 ≤ k := Nat.le_floor (by exact_mod_cast hP)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hPk : P < (k : ℝ) + 1 := Nat.lt_floor_add_one P
  have hkinv : (k : ℝ)⁻¹ ≤ 2 / P := by
    rw [inv_eq_one_div, div_le_div_iff₀ hkpos (by positivity : 0 < P)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  by_cases hkl : k ≤ l
  · have htel := sum_Ioc_le_sub (fun n => ((n : ℝ) ^ 2)⁻¹)
      (fun n => -(n : ℝ)⁻¹) hkl (fun n hn => by
        have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hpr : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
          linarith
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        simp only [inv_eq_one_div]
        field_simp
        nlinarith)
    exact hsum.trans (htel.trans (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) l)]))
  · rw [Finset.Ioc_eq_empty (by omega : ¬ k < l), Finset.sum_empty] at hsum
    exact hsum.trans (by positivity)

private theorem sum_affine_dvd_inv_le {X ω : ℝ} (hω : LogAdmissible X ω)
    {a b d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    (∑ n ∈ logWindow X ω, if d ∣ a * n + b then (n : ℝ)⁻¹ else 0) ≤
      (((a : ℝ) + b) / d) * (1 + Real.log ω) := by
  classical
  let s := (logWindow X ω).filter fun n => d ∣ a * n + b
  let q (n : ℕ) := (a * n + b) / d
  let L := ((a : ℝ) * (X / ω) + b) / d
  let U := ((a : ℝ) * X + b) / d
  let t := Finset.Icc (max 1 ⌈L⌉₊) ⌊U⌋₊
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hω' : 0 < ω := by linarith [hω.1]
  have hωone : 1 ≤ ω := by linarith [hω.1]
  have hU : U ≤ ω * L := by
    dsimp [U, L]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd']
    have hx : X / ω * ω = X := div_mul_cancel₀ _ hω'.ne'
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (show 0 ≤ ω - 1 by linarith),
      congrArg ((a : ℝ) * ·) hx]
  have hdata (n : ℕ) (hn : n ∈ s) :
      0 < n ∧ X / ω ≤ (n : ℝ) ∧ (n : ℝ) ≤ X ∧ q n * d = a * n + b := by
    have hs := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hleft, hright⟩ := (mem_logWindow X ω n).mp hs.1
    exact ⟨hnpos, hleft, hright, Nat.div_mul_cancel hs.2⟩
  have hq (n : ℕ) (hn : n ∈ s) : 0 < q n := by
    obtain ⟨hnpos, _, _, heq⟩ := hdata n hn
    by_contra! hz
    have hz' : q n = 0 := by omega
    rw [hz', zero_mul] at heq
    have := Nat.mul_pos ha hnpos
    omega
  have hqr (n : ℕ) (hn : n ∈ s) :
      (q n : ℝ) * (d : ℝ) = (a : ℝ) * (n : ℝ) + b := by
    exact_mod_cast (hdata n hn).2.2.2
  have hinj : Set.InjOn q (↑s : Set ℕ) := by
    intro n hn m hm heq
    have hnm : a * n = a * m := by
      have hn' := (hdata n hn).2.2.2
      have hm' := (hdata m hm).2.2.2
      rw [heq, hm'] at hn'
      omega
    exact Nat.eq_of_mul_eq_mul_left ha hnm
  have hsubset : s.image q ⊆ t := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, hleft, hright, _⟩ := hdata n hn
    have hcast := hqr n hn
    apply Finset.mem_Icc.mpr
    refine ⟨max_le (hq n hn) (Nat.ceil_le.mpr ?_), Nat.le_floor ?_⟩
    · apply (div_le_iff₀ hd').mpr
      rw [hcast]
      linarith [mul_le_mul_of_nonneg_left hleft ha'.le]
    · apply (le_div_iff₀ hd').mpr
      rw [hcast]
      linarith [mul_le_mul_of_nonneg_left hright ha'.le]
  have hweight (n : ℕ) (hn : n ∈ s) :
      (n : ℝ)⁻¹ ≤ (((a : ℝ) + b) / d) * (q n : ℝ)⁻¹ := by
    have hnpos := (hdata n hn).1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hqrpos : (0 : ℝ) < q n := by exact_mod_cast hq n hn
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hnr hqrpos]
    rw [one_mul, div_mul_eq_mul_div]
    apply (le_div_iff₀ hd').mpr
    rw [hqr n hn]
    have hnone : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    nlinarith [mul_le_mul_of_nonneg_left hnone (Nat.cast_nonneg (α := ℝ) b)]
  calc
    _ = ∑ n ∈ s, (n : ℝ)⁻¹ := by rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ s, ((a : ℝ) + b) / d * (q n : ℝ)⁻¹ := Finset.sum_le_sum hweight
    _ = (((a : ℝ) + b) / d) * ∑ m ∈ s.image q, (m : ℝ)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (((a : ℝ) + b) / d) * (1 + Real.log ω) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg m))).trans
          (harmonic_interval_le L U ω hωone hU)

theorem logAverage_cutoff_error_le (a b : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P X ω : ℝ, 2 ≤ P → LogAdmissible X ω →
      ‖logAverage X ω
        (fun n => (‖cutoff P (a * n + b) - moebius (a * n + b) ^ 2‖ : ℂ))‖ ≤ C / P := by
  classical
  refine ⟨6 * ((a : ℝ) + b), by positivity, ?_⟩
  intro P X ω hP hω
  let M := (a : ℝ) * X + b
  let e (n : ℕ) : ℝ := ‖cutoff P (a * n + b) - moebius (a * n + b) ^ 2‖
  let f (n p : ℕ) : ℝ := if p ^ 2 ∣ a * n + b then (n : ℝ)⁻¹ else 0
  have hlog : 0 < Real.log ω := Real.log_pos (by linarith [hω.1])
  have hsum :
      (∑ n ∈ logWindow X ω, e n / (n : ℝ)) ≤
        (((a : ℝ) + b) * (1 + Real.log ω)) * (2 / P) := by
    calc
      _ ≤ ∑ n ∈ logWindow X ω, ∑ p ∈ largePrimes P M, f n p := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hnpos, _, hnX⟩ := (mem_logWindow X ω n).mp hn
        have hm : 0 < a * n + b := by positivity
        have hmM : (↑(a * n + b) : ℝ) ≤ M := by
          push_cast
          exact add_le_add_left (mul_le_mul_of_nonneg_left hnX (Nat.cast_nonneg a)) _
        calc
          _ ≤ (∑ p ∈ largePrimes P M, if p ^ 2 ∣ a * n + b then (1 : ℝ) else 0) /
              (n : ℝ) := div_le_div_of_nonneg_right (cutoff_error_le P M hm hmM) (by positivity)
          _ = _ := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p _
            by_cases h : p ^ 2 ∣ a * n + b <;> simp [f, h]
      _ = ∑ p ∈ largePrimes P M, ∑ n ∈ logWindow X ω, f n p := Finset.sum_comm
      _ ≤ ∑ p ∈ largePrimes P M, (((a : ℝ) + b) / ((p : ℝ) ^ 2)) *
          (1 + Real.log ω) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := ((mem_primesUpTo M p).mp (Finset.mem_filter.mp hp).1).1
        simpa only [f, Nat.cast_pow] using
          sum_affine_dvd_inv_le (a := a) (b := b) (d := p ^ 2) hω ha (pow_pos hp'.pos _)
      _ = (((a : ℝ) + b) * (1 + Real.log ω)) *
          ∑ p ∈ largePrimes P M, ((p : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (largePrimes_inv_sq_le P M hP) (by positivity)
  have havg :
      ‖logAverage X ω (fun n => (e n : ℂ))‖ ≤
        (∑ n ∈ logWindow X ω, e n / (n : ℝ)) / Real.log ω := by
    rw [logAverage, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
    apply div_le_div_of_nonneg_right _ hlog.le
    calc
      _ ≤ ∑ n ∈ logWindow X ω, ‖(e n : ℂ) / (n : ℂ)‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), Complex.norm_natCast]
  change ‖logAverage X ω (fun n => (e n : ℂ))‖ ≤ _
  apply havg.trans
  apply (div_le_iff₀ hlog).mpr
  apply hsum.trans
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have hωlog : (1 : ℝ) / 2 ≤ Real.log ω :=
    htwo.trans (Real.log_le_log (by norm_num) hω.1)
  have hfac : 0 ≤ ((a : ℝ) + b) / P := by positivity
  have h := mul_le_mul_of_nonneg_left (show 2 * (1 + Real.log ω) ≤ 6 * Real.log ω by linarith) hfac
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

end

end LocalUniformity.SquareRemoval
