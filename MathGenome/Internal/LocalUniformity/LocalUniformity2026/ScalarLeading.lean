import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ScalarLeading
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace LocalUniformity.ScalarLeading

open ScalarLeadingSpec

private theorem norm_sum_sq_le_card_mul (s : Finset ℤ) (f : ℤ → ℂ) :
    ‖∑ t ∈ s, f t‖ ^ 2 ≤ (s.card : ℝ) * ∑ t ∈ s, ‖f t‖ ^ 2 := by
  calc
    _ ≤ (∑ t ∈ s, ‖f t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun t => ‖f t‖)

private theorem norm_sq_as_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * conjugate z).re := by
  rw [Complex.sq_norm]
  simp [conjugate, Complex.mul_re, Complex.normSq_apply]

private theorem correlation_sum_reindex (N : ℕ) (a : IntegerSequence)
    (ha : SupportedOnSegment N a) (H : Finset ℤ) (w : ℤ → ℂ)
    (hw : ∀ m ∈ Icc 1 (N : ℤ), ∀ n ∈ Icc 1 (N : ℤ), m - n ∉ H → w (m - n) = 0) :
    (∑ h ∈ H, w h * correlation a N h) =
      ∑ n ∈ Icc 1 (N : ℤ), ∑ m ∈ Icc 1 (N : ℤ), w (m - n) * (a m * conjugate (a n)) := by
  classical
  simp only [correlation, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  let T := (Icc 1 (N : ℤ)).filter fun m => m - n ∈ H
  calc
    _ = ∑ h ∈ H.filter (fun h => n + h ∈ Icc 1 (N : ℤ)),
          w h * (a (n + h) * conjugate (a n)) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro h hh hnot
      have hnot' : n + h ∉ Icc 1 (N : ℤ) := by simpa [hh] using hnot
      simp [ha _ hnot']
    _ = ∑ m ∈ T, w (m - n) * (a m * conjugate (a n)) := by
      apply sum_bij (fun h _ => n + h)
      · intro h hh
        simp only [mem_filter, T] at hh ⊢
        simpa [add_comm n h] using hh.symm
      · intro i hi j hj hij
        omega
      · intro m hm
        refine ⟨m - n, ?_, by omega⟩
        simp only [mem_filter, T] at hm ⊢
        simpa [add_comm n (m - n)] using hm.symm
      · intro h hh
        rw [show n + h - n = h by omega]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro m hm hnot
      have hnot' : m - n ∉ H := by simpa [T, hm] using hnot
      simp [hw m hm n hn hnot']

private theorem window_count (N K : ℕ) (m n : ℤ)
    (hm : m ∈ Icc 1 (N : ℤ)) (hn : n ∈ Icc 1 (N : ℤ)) :
    (((Icc (2 - (K : ℤ)) (N : ℤ)).filter (fun t =>
      t ∈ Icc (m + 1 - (K : ℤ)) m ∧ t ∈ Icc (n + 1 - (K : ℤ)) n)).card : ℝ) =
      if m - n ∈ Ioo (-(K : ℤ)) (K : ℤ) then (K : ℝ) - |((m - n : ℤ) : ℝ)| else 0 := by
  classical
  simp only [mem_Icc] at hm hn
  have heq : (Icc (2 - (K : ℤ)) (N : ℤ)).filter (fun t =>
      t ∈ Icc (m + 1 - (K : ℤ)) m ∧ t ∈ Icc (n + 1 - (K : ℤ)) n) =
        Icc (max m n + 1 - (K : ℤ)) (min m n) := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [heq, Int.card_Icc]
  rcases le_total n m with h | h
  · rw [max_eq_left h, min_eq_right h, Int.cast_sub,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    by_cases hmem : m - n ∈ Ioo (-(K : ℤ)) (K : ℤ)
    · rw [ite_eq_left hmem, ← Int.cast_natCast, Int.toNat_of_nonneg]
      · push_cast
        ring
      · simp only [mem_Ioo] at hmem
        omega
    · have hz : (n + 1 - (m + 1 - (K : ℤ))).toNat = 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hmem
        omega
      simp [hmem, hz]
  · rw [max_eq_right h, min_eq_left h, Int.cast_sub,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    by_cases hmem : m - n ∈ Ioo (-(K : ℤ)) (K : ℤ)
    · rw [ite_eq_left hmem, ← Int.cast_natCast, Int.toNat_of_nonneg]
      · push_cast
        ring
      · simp only [mem_Ioo] at hmem
        omega
    · have hz : (m + 1 - (n + 1 - (K : ℤ))).toNat = 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hmem
        omega
      simp [hmem, hz]

/-- The finite-window van der Corput inequality, with triangular weights. -/
theorem shiftInequality : shiftInequalityStatement := by
  classical
  intro N K a hK _ ha
  let S := Icc 1 (N : ℤ)
  let T := Icc (2 - (K : ℤ)) (N : ℤ)
  let H := Ioo (-(K : ℤ)) (K : ℤ)
  let W (t n : ℤ) : Prop := t ∈ Icc (n + 1 - (K : ℤ)) n
  let f (t : ℤ) : ℂ := ∑ n ∈ S, if W t n then a n else 0
  let w (h : ℤ) : ℂ := if h ∈ H then ((K : ℝ) - |(h : ℝ)| : ℂ) else 0
  have hT (n : ℤ) (hn : n ∈ S) : T.filter (fun t => W t n) = Icc (n + 1 - (K : ℤ)) n := by
    simp only [S, mem_Icc] at hn
    ext t
    simp only [T, W, mem_filter, mem_Icc]
    omega
  have hsum : ∑ t ∈ T, f t = (K : ℂ) * ∑ n ∈ S, a n := by
    simp only [f, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [← sum_filter, hT n hn, sum_const, Int.card_Icc, nsmul_eq_mul]
    congr 1
    norm_cast
    omega
  have henergy : (∑ t ∈ T, ‖f t‖ ^ 2) = (∑ h ∈ H, w h * correlation a N h).re := by
    simp only [norm_sq_as_mul_conj, ← Complex.re_sum]
    congr 1
    rw [correlation_sum_reindex N a ha H w (fun m _ n _ h => ite_eq_right h)]
    calc
      _ = ∑ t ∈ T, ∑ n ∈ S, ∑ m ∈ S,
          if W t m ∧ W t n then a m * conjugate (a n) else 0 := by
        apply sum_congr rfl
        intro t ht
        simp only [f, conjugate, star_sum, mul_sum, sum_mul]
        apply sum_congr rfl
        intro n hn
        apply sum_congr rfl
        intro m hm
        by_cases h1 : W t m <;> by_cases h2 : W t n <;> simp [h1, h2]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n hn
        rw [sum_comm]
        apply sum_congr rfl
        intro m hm
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        rw [← Complex.ofReal_natCast, window_count N K m n hm hn]
        change ((↑(if m - n ∈ H then (K : ℝ) - |((m - n : ℤ) : ℝ)| else 0) : ℂ)) = w (m - n)
        split <;> simp [w, *]
  have hcard : (T.card : ℝ) ≤ (N : ℝ) + K := by
    exact_mod_cast (show T.card ≤ N + K by dsimp [T]; rw [Int.card_Icc]; omega)
  have hc := norm_sum_sq_le_card_mul T f
  rw [hsum, norm_mul, Complex.norm_natCast, mul_pow] at hc
  have hE : 0 ≤ ∑ t ∈ T, ‖f t‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < (K : ℝ) ^ 2 by positivity)]
  calc
    _ ≤ (T.card : ℝ) * (∑ t ∈ T, ‖f t‖ ^ 2) := by simpa [mul_comm] using hc
    _ ≤ ((N : ℝ) + K) * (∑ t ∈ T, ‖f t‖ ^ 2) := mul_le_mul_of_nonneg_right hcard hE
    _ = _ := by
      rw [henergy]
      congr 2
      apply sum_congr rfl
      intro h hh
      simp [w, hh]

private theorem correlation_restrict (N : ℕ) (a : IntegerSequence)
    (ha : SupportedOnSegment N a) (h : ℤ) :
    correlation a N h = ∑ n ∈ (Icc 1 (N : ℤ)).filter (fun n => n + h ∈ Icc 1 (N : ℤ)),
      a (n + h) * conjugate (a n) := by
  classical
  unfold correlation
  symm
  apply sum_subset (filter_subset _ _)
  intro n hn hnot
  have hn' : n + h ∉ Icc 1 (N : ℤ) := by simpa [hn] using hnot
  simp [ha _ hn']

private theorem correlation_neg (N : ℕ) (a : IntegerSequence)
    (ha : SupportedOnSegment N a) (h : ℤ) :
    correlation a N (-h) = conjugate (correlation a N h) := by
  classical
  rw [correlation_restrict N a ha (-h), correlation_restrict N a ha h]
  simp only [conjugate, star_sum, star_mul, star_star]
  apply sum_bij (fun n _ => n - h)
  · intro n hn
    simp only [mem_filter, ← sub_eq_add_neg] at hn ⊢
    simpa using hn.symm
  · intro n hn m hm he
    omega
  · intro m hm
    refine ⟨m + h, ?_, by omega⟩
    simp only [mem_filter, ← sub_eq_add_neg] at hm ⊢
    simpa using hm.symm
  · intro n hn
    simp [sub_eq_add_neg]

private theorem norm_correlation_le (N h : ℕ) (a : IntegerSequence)
    (ha : SupportedOnSegment N a) (hb : OneBoundedOnIntegers a) :
    ‖correlation a N (h : ℤ)‖ ≤ ((N - h : ℕ) : ℝ) := by
  rw [correlation_restrict N a ha]
  let S := (Icc 1 (N : ℤ)).filter (fun n => n + (h : ℤ) ∈ Icc 1 (N : ℤ))
  have hS : S = Icc (1 : ℤ) ((N : ℤ) - h) := by
    ext n
    simp only [S, mem_filter, mem_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ S, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro n hn
      simp only [norm_mul, conjugate, norm_star]
      exact (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans (by simpa using hb n)
    _ = _ := by simp [hS, Int.card_Icc]

private theorem sum_correlation_norm (N : ℕ) (hN : 0 < N) (a : IntegerSequence)
    (ha : SupportedOnSegment N a) (hb : OneBoundedOnIntegers a) :
    ‖∑ n ∈ Icc 1 (N : ℤ), a n‖ ^ 2 ≤ (N : ℝ) +
      2 * ∑ h ∈ initialSegment (N - 1), ‖correlation a N (h : ℤ)‖ := by
  classical
  let H := Ioo (-(N : ℤ)) (N : ℤ)
  let T := Ioo (0 : ℤ) (N : ℤ)
  have hprod : (∑ h ∈ H, correlation a N h) =
      (∑ n ∈ Icc 1 (N : ℤ), a n) * conjugate (∑ n ∈ Icc 1 (N : ℤ), a n) := by
    have hr := correlation_sum_reindex N a ha H (fun _ => 1) (by
      intro m hm n hn hnot
      simp only [H, mem_Icc, mem_Ioo] at hm hn hnot
      omega)
    simp only [one_mul] at hr
    rw [hr]
    simp only [conjugate, star_sum, mul_sum, sum_mul]
  have hH : H = insert 0 (T ∪ T.image (fun h => -h)) := by
    ext h
    simp only [H, T, mem_Ioo, mem_insert, mem_union, mem_image]
    constructor
    · intro hh
      rcases lt_trichotomy h 0 with hp | hp | hp
      · exact Or.inr (Or.inr ⟨-h, by omega, by omega⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl (by omega))
    · rintro (rfl | hpos | ⟨k, hk, rfl⟩) <;> omega
  have hd : Disjoint T (T.image (fun h => -h)) := by
    refine disjoint_left.mpr ?_
    simp only [T, mem_Ioo, mem_image]
    rintro h hh ⟨k, hk, rfl⟩
    omega
  have hz : (0 : ℤ) ∉ T ∪ T.image (fun h => -h) := by simp [T]
  have hpos : (∑ h ∈ T, ‖correlation a N h‖) =
      ∑ h ∈ initialSegment (N - 1), ‖correlation a N (h : ℤ)‖ := by
    symm
    apply sum_bij (fun (h : ℕ) _ => (h : ℤ))
    · intro h hh
      simp only [initialSegment, mem_Icc] at hh
      simp only [T, mem_Ioo]
      omega
    · intro i hi j hj eq
      exact_mod_cast eq
    · intro h hh
      simp only [T, mem_Ioo] at hh
      refine ⟨h.toNat, ?_, by omega⟩
      simp only [initialSegment, mem_Icc]
      omega
    · intros
      rfl
  have hneg : (∑ h ∈ T.image (fun h => -h), ‖correlation a N h‖) =
      ∑ h ∈ T, ‖correlation a N h‖ := by
    have hinj : Set.InjOn (fun h : ℤ => -h) T := by
      intro i hi j hj eq
      change -i = -j at eq
      omega
    rw [sum_image hinj]
    simp only [correlation_neg N a ha, conjugate, norm_star]
  calc
    _ = ∑ h ∈ H, (correlation a N h).re := by
      rw [norm_sq_as_mul_conj, ← hprod, Complex.re_sum]
    _ ≤ ∑ h ∈ H, ‖correlation a N h‖ := sum_le_sum fun _ _ => Complex.re_le_norm _
    _ ≤ _ := by
      rw [hH, sum_insert hz, sum_union hd, hneg, hpos]
      have hc : ‖correlation a N 0‖ ≤ (N : ℝ) := by simpa using norm_correlation_le N 0 a ha hb
      linarith

/-- A large sum gives many positive shifts with large correlations and overlaps. -/
theorem largePositiveOverlaps : largePositiveOverlapsStatement := by
  classical
  intro N a δ hδ hlarge hb ha hsum
  have hN : 0 < N := by by_contra! hz; norm_num [show N = 0 by omega] at hlarge
  let U := initialSegment (N - 1)
  let F := largePositiveShifts N a δ
  let t : ℝ := δ ^ 2 * N / 16
  have hFn : F = U.filter (fun (h : ℕ) => t ≤ ‖correlation a N (h : ℤ)‖) := rfl
  have hNs : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hU : (U.card : ℝ) ≤ N := by dsimp [U, initialSegment]; rw [Nat.card_Icc]; norm_cast; omega
  have htotal := sum_correlation_norm N hN a ha hb
  have hs : (δ * (N : ℝ)) ^ 2 ≤ ‖∑ n ∈ Icc 1 (N : ℤ), a n‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  constructor
  · change t ≤ (F.card : ℝ)
    have hupper : (∑ h ∈ U, ‖correlation a N (h : ℤ)‖) ≤
        (F.card : ℝ) * N + N * t := by
      rw [← sum_filter_add_sum_filter_not U (fun (h : ℕ) => t ≤ ‖correlation a N (h : ℤ)‖), ← hFn]
      apply add_le_add
      · calc
          _ ≤ ∑ _ ∈ F, (N : ℝ) := sum_le_sum fun h _ =>
            (norm_correlation_le N h a ha hb).trans (by exact_mod_cast Nat.sub_le N h)
          _ = _ := by simp
      · calc
          _ ≤ ∑ _ ∈ U.filter (fun (h : ℕ) => ¬ t ≤ ‖correlation a N (h : ℤ)‖), t :=
            sum_le_sum fun h hh => (lt_of_not_ge (mem_filter.mp hh).2).le
          _ ≤ (U.card : ℝ) * t := by
            rw [sum_const, nsmul_eq_mul]
            gcongr
            exact filter_subset _ _

          _ ≤ _ := mul_le_mul_of_nonneg_right hU ht
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hNs
    have hlarge' := mul_le_mul_of_nonneg_right hlarge hNs.le
    change _ ≤ (N : ℝ) + 2 * ∑ h ∈ U, ‖correlation a N (h : ℤ)‖ at htotal
    dsimp [t] at hbad' hupper
    nlinarith
  · intro h hh
    change h ∈ F at hh
    rw [hFn] at hh
    exact (mem_filter.mp hh).2.trans (norm_correlation_le N h a ha hb)

private theorem card_integer_interval (a b : ℝ) (hab : a ≤ b) :
    ((Icc (Int.ceil a) (Int.floor b)).card : ℝ) ≤ b - a + 1 := by
  by_cases h : Int.ceil a ≤ Int.floor b + 1
  · have hi := Int.card_Icc_of_le _ _ h
    have hc : ((Icc (Int.ceil a) (Int.floor b)).card : ℝ) =
        (Int.floor b : ℝ) + 1 - (Int.ceil a : ℝ) := by exact_mod_cast hi
    rw [hc]
    linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Icc_eq_empty (by omega : ¬ Int.ceil a ≤ Int.floor b)]
    simp
    linarith

private theorem short_step (N : ℕ) (S : Finset ℕ) (α start ε ρ : ℝ)
    (hρ : 0 < ρ) (hlarge : 16 ≤ (N : ℝ) * ρ ^ 2)
    (hρ1 : ρ ≤ 1) (hS : S ⊆ initialSegment N) (hdense : ρ * N ≤ (S.card : ℝ))
    (hhits : ∀ n ∈ S, HitsArc ((n : ℝ) * α) start ε) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 2 / ρ ∧ integerDistance ((q : ℝ) * α) ≤ ε := by
  let Q := Nat.floor (2 / ρ) + 1
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQ' : 2 / ρ < (Q : ℝ) := by
    dsimp [Q]
    push_cast
    exact Nat.lt_floor_add_one _
  have hQρ : 2 < (Q : ℝ) * ρ := (div_lt_iff₀ hρ).mp hQ'
  have hNρ : 16 ≤ (N : ℝ) * ρ := by
    have hsq : ρ ^ 2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
    exact hlarge.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  let T := range (N / Q + 1)
  have hT : (T.card : ℝ) < S.card := by
    have hdiv : ((N / Q : ℕ) : ℝ) * Q ≤ N := by exact_mod_cast Nat.div_mul_le_self N Q
    have hdiv' := mul_le_mul_of_nonneg_right hdiv hρ.le
    have hdiv'' := mul_le_mul_of_nonneg_left hQρ.le (Nat.cast_nonneg (N / Q) : 0 ≤ ((N / Q : ℕ) : ℝ))
    dsimp [T]
    simp only [card_range, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hcard : T.card < S.card := by exact_mod_cast hT
  have hm : Set.MapsTo (fun n : ℕ => n / Q) S T := by
    intro n hn
    have hle := (mem_Icc.mp (hS (show n ∈ S from hn))).2
    simp only [coe_range, Set.mem_Iio, T]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  have hninj : ¬ Set.InjOn (fun n : ℕ => n / Q) S :=
    fun hi => (not_le_of_gt hcard) (card_le_card_of_injOn _ hm hi)
  simp only [Set.InjOn] at hninj
  push Not at hninj
  obtain ⟨u, hu, v, hv, heq, hne⟩ := hninj
  have aux (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) (heq : i / Q = j / Q) :
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 2 / ρ ∧ integerDistance ((q : ℝ) * α) ≤ ε := by
    have hi' := Nat.mod_add_div i Q
    have hj' := Nat.mod_add_div j Q
    have hm' := Nat.mod_lt j hQ
    rw [← heq] at hj'
    have hgap : j - i ≤ Nat.floor (2 / ρ) := by dsimp [Q] at *; omega
    refine ⟨j - i, by omega, (Nat.cast_le.mpr hgap).trans (Nat.floor_le (by positivity)), ?_⟩
    obtain ⟨k, hk₁, hk₂⟩ := hhits i hi
    obtain ⟨l, hl₁, hl₂⟩ := hhits j hj
    apply (round_le _ (l - k)).trans
    rw [Nat.cast_sub hij.le, Int.cast_sub, abs_le]
    constructor <;> linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux u v hu hv h heq
  · exact aux v u hv hu h heq.symm

/-- Count the integer translates of the arc, then the indices within each translate. -/
private theorem affine_arc_count (S : Finset ℕ) (L a β start ε : ℝ)
    (hL : 0 ≤ L) (hβ : 0 < β) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hS : ∀ n ∈ S, (n : ℝ) ≤ L)
    (hHit : ∀ n ∈ S, HitsArc (a + n * β) start ε) :
    (S.card : ℝ) ≤ (β * L + 2) * (1 + ε / β) := by
  classical
  let T := Icc (Int.ceil (a - start - ε)) (Int.floor (a + β * L - start))
  let z (n : ℕ) : ℤ := if hn : n ∈ S then (hHit n hn).choose else 0
  have hz (n : ℕ) (hn : n ∈ S) :
      start ≤ a + n * β - z n ∧ a + n * β - z n ≤ start + ε := by
    simpa only [z, dite_eq_left hn] using (hHit n hn).choose_spec
  have hm (n : ℕ) (hn : n ∈ S) : z n ∈ T := by
    have htop := mul_le_mul_of_nonneg_right (hS n hn) hβ.le
    have hbot := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hβ.le
    have hp := hz n hn
    simp only [T, mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith
  have hf (k : ℤ) :
      ((S.filter (fun n => z n = k)).card : ℝ) ≤ 1 + ε / β := by
    let lo := (start + (k : ℝ) - a) / β
    let hi := (start + ε + (k : ℝ) - a) / β
    have hlen : hi - lo = ε / β := by dsimp [lo, hi]; ring
    have hle : lo ≤ hi := by linarith [div_nonneg hε hβ.le]
    have hi' : (S.filter (fun n => z n = k)).card ≤ (Icc (Int.ceil lo) (Int.floor hi)).card := by
      refine card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) ?_ (by
        intro i _ j _ heq
        change (i : ℤ) = (j : ℤ) at heq
        exact_mod_cast heq)
      intro n hn
      have hp := mem_filter.mp (show n ∈ S.filter (fun n => z n = k) from hn)
      have h := hz n hp.1
      rw [hp.2] at h
      change (n : ℤ) ∈ Icc (Int.ceil lo) (Int.floor hi)
      simp only [mem_Icc, Int.ceil_le, Int.le_floor, Int.cast_natCast, lo, hi]
      constructor
      · apply (div_le_iff₀ hβ).mpr
        linarith
      · apply (le_div_iff₀ hβ).mpr
        linarith
    have hi'' := card_integer_interval lo hi hle
    rw [hlen, add_comm] at hi''
    exact (Nat.cast_le.mpr hi').trans hi''
  calc
    (S.card : ℝ) = ∑ k ∈ T, ((S.filter (fun n => z n = k)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ T, (1 + ε / β) := sum_le_sum fun k _ => hf k
    _ = (T.card : ℝ) * (1 + ε / β) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := mul_nonneg hβ.le hL
      have hc := card_integer_interval (a - start - ε) (a + β * L - start) (by linarith)
      change (T.card : ℝ) ≤ _
      linarith

private theorem hitsArc_neg {x start ε : ℝ} (h : HitsArc x start ε) :
    HitsArc (-x) (-start - ε) ε := by
  obtain ⟨k, h₁, h₂⟩ := h
  refine ⟨-k, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem hitsArc_add_int {x start ε : ℝ} (h : HitsArc x start ε) (k : ℤ) :
    HitsArc (x + k) start ε := by
  obtain ⟨l, h₁, h₂⟩ := h
  refine ⟨l + k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Dense recurrence of a linear phase in a short arc improves the estimate for a small step. -/
theorem shortArcRecurrence : shortArcRecurrenceStatement := by
  classical
  intro N α start ε ρ S hρ hε hεsmall hN hS hdense hhit
  have hlarge := (div_le_iff₀ (sq_pos_of_pos hρ)).mp hN
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hρ1 : ρ ≤ 1 := by
    have hc : (S.card : ℝ) ≤ N := by
      have := card_le_card hS
      simp [initialSegment, Nat.card_Icc] at this
      exact_mod_cast this
    have ht : ρ * (N : ℝ) ≤ 1 * N := by simpa only [one_mul] using hdense.trans hc
    exact (mul_le_mul_iff_of_pos_right hNr).mp ht
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨q, hq, hqρ, hqε⟩ := short_step N S α start ε ρ hρ hlarge hρ1 hS hdense hhit
  refine ⟨q, hq, hqρ, ?_⟩
  let θ := (q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)
  let β := |θ|
  change β ≤ ε at hqε
  change β ≤ _
  by_cases hb : β = 0
  · rw [hb]
    positivity
  have hβ : 0 < β := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hb)
  let r (n : ℕ) := n % q
  let T := range q
  let F (k : ℕ) := S.filter (fun n => r n = k)
  let L : ℝ := (N : ℝ) / q
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hf (k : ℕ) : ((F k).card : ℝ) ≤ (β * L + 2) * (1 + ε / β) := by
    let U := (F k).image (fun n => n / q)
    have hc : U.card = (F k).card := by
      apply card_image_of_injOn
      intro i hi j hj heq
      have hi' := (mem_filter.mp (show i ∈ F k from hi)).2
      have hj' := (mem_filter.mp (show j ∈ F k from hj)).2
      have hi'' := Nat.mod_add_div i q
      have hj'' := Nat.mod_add_div j q
      dsimp [r] at hi' hj'
      change i / q = j / q at heq
      rw [heq] at hi''
      omega
    have hUl (m : ℕ) (hm : m ∈ U) : (m : ℝ) ≤ L := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have hnN := (mem_Icc.mp (hS (mem_filter.mp hn).1)).2
      have hh := (Nat.div_mul_le_self n q).trans hnN
      exact (le_div_iff₀ hq').mpr (by exact_mod_cast hh)
    have hUh (m : ℕ) (hm : m ∈ U) : HitsArc ((k : ℝ) * α + m * θ) start ε := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have hnS := (mem_filter.mp hn).1
      have hnK := (mem_filter.mp hn).2
      have hnq := Nat.mod_add_div n q
      change n % q = k at hnK
      rw [hnK] at hnq
      have hnq' : (k : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) = n := by exact_mod_cast hnq
      have hh := hitsArc_add_int (hhit n hnS)
        (-((n / q : ℕ) : ℤ) * round ((q : ℝ) * α))
      convert hh using 1
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      dsimp only [θ]
      linear_combination α * hnq'
    rw [← hc]
    rcases le_total 0 θ with hp | hn
    · have hθ : β = θ := abs_of_nonneg hp
      apply affine_arc_count U L ((k : ℝ) * α) β start ε hL hβ hε hε1 hUl
      simpa only [hθ] using hUh
    · have hθ : β = -θ := abs_of_nonpos hn
      apply affine_arc_count U L (-((k : ℝ) * α)) β (-start - ε) ε hL hβ hε hε1 hUl
      intro m hm
      simpa only [hθ, mul_neg, neg_add_rev, add_comm] using hitsArc_neg (hUh m hm)
  have hcount : ρ * (N : ℝ) ≤ (β + ε) * N + 2 * q + 2 * q * ε / β := by
    calc
      _ ≤ (S.card : ℝ) := hdense
      _ = ∑ k ∈ T, ((F k).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise
          (fun n (_ : n ∈ S) => mem_range.mpr (Nat.mod_lt n hq) : ∀ n ∈ S, r n ∈ T)
      _ ≤ ∑ _ ∈ T, (β * L + 2) * (1 + ε / β) := sum_le_sum fun k _ => hf k
      _ = _ := by
        simp only [T, sum_const, card_range, nsmul_eq_mul]
        dsimp [L]
        field_simp
        ring
  have hqρ' := (le_div_iff₀ hρ).mp hqρ
  have hquarter : (β + ε) * (N : ℝ) ≤ ρ * N / 4 := by
    have hh : β + ε ≤ ρ / 4 := by linarith
    linarith [mul_le_mul_of_nonneg_right hh hNr.le]
  have hquarter' : 2 * (q : ℝ) ≤ ρ * N / 4 := by
    apply (mul_le_mul_iff_of_pos_right hρ).mp
    nlinarith
  have hmiddle : ρ * (N : ℝ) / 2 ≤ 2 * q * ε / β := by linarith
  have hmiddle' := (le_div_iff₀ hβ).mp hmiddle
  apply (le_div_iff₀ (by positivity : 0 < ρ ^ 2 * (N : ℝ))).mpr
  have he := mul_le_mul_of_nonneg_right hqρ' hε
  nlinarith [mul_le_mul_of_nonneg_right hmiddle' (show 0 ≤ 2 * ρ by positivity)]

private theorem phase_add (x y : ℝ) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem phase_norm (x : ℝ) : ‖additivePhase x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_conj (x : ℝ) : conjugate (additivePhase x) = additivePhase (-x) := by
  unfold conjugate additivePhase
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem phase_int (k : ℤ) : additivePhase (k : ℝ) = 1 := by
  unfold additivePhase
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

private theorem phase_sub_one_lower (x : ℝ) :
    4 * integerDistance x ≤ ‖additivePhase x - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have he : additivePhase x = additivePhase y := by
    calc
      _ = additivePhase (y + (round x : ℝ)) := by congr 1; dsimp [y]; ring
      _ = _ := by rw [phase_add, phase_int, mul_one]
  rw [he]
  change 4 * |y| ≤ ‖Complex.exp _ - 1‖
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have harg : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |Real.pi * y| ≤ Real.pi)]
  have hs := Real.mul_le_sin (abs_nonneg (Real.pi * y)) harg
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs ⊢
  have heq : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by
    field_simp
  rw [heq] at hs
  linarith

private theorem phase_pow (x : ℝ) (n : ℕ) :
    additivePhase (x * n) = additivePhase x ^ n := by
  induction n with
  | zero => simp [additivePhase]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, phase_add, ih, pow_succ]

private theorem sum_integer_segment (L : ℕ) (f : ℝ → ℂ) :
    (∑ n ∈ Icc 1 (L : ℤ), f (n : ℝ)) = ∑ n ∈ initialSegment L, f (n : ℝ) := by
  symm
  apply sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    simp only [initialSegment, mem_Icc] at hn
    simp only [mem_Icc]
    omega
  · intro n _ m _ heq
    exact_mod_cast heq
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n.toNat, ?_, by omega⟩
    simp only [initialSegment, mem_Icc]
    omega
  · intro n hn
    simp

private theorem norm_segment_average (L : ℕ) (f : ℕ → ℂ) :
    ‖finiteAverage (initialSegment L) f‖ =
      ‖∑ n ∈ initialSegment L, f n‖ / (L : ℝ) := by
  rw [finiteAverage, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  simp [initialSegment, Nat.card_Icc]

open Polynomial in
private theorem scalar_linear (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) (N : ℕ)
    (M : ℝ) (hM : 0 < M)
    (havg : 1 / M ≤ ‖finiteAverage (initialSegment N)
      (fun n => additivePhase (P.eval (n : ℝ)))‖) :
    integerDistance (P.coeff 1) * (N : ℝ) ≤ M := by
  let α := P.coeff 1
  let z := additivePhase α
  let G := ∑ i ∈ range N, z ^ i
  have hz : ‖z‖ = 1 := phase_norm _
  have heval (x : ℝ) : P.eval x = P.coeff 0 + P.coeff 1 * x := by
    rw [P.eval_eq_sum_range' (n := 2) (by omega) x]
    simp [sum_range_succ]
  have hS : (∑ i ∈ initialSegment N, additivePhase (P.eval (i : ℝ))) =
      (additivePhase (P.coeff 0) * z) * G := by
    have he : initialSegment N = Ico 1 (N + 1) := by ext n; simp [initialSegment]
    simp only [he, sum_Ico_eq_sum_range, Nat.add_sub_cancel, G, mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [heval, phase_add, show P.coeff 1 = α from rfl]
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, phase_add, phase_pow]
    dsimp only [z]
    ring
  rw [norm_segment_average, hS, norm_mul, norm_mul, hz, phase_norm, one_mul, one_mul] at havg
  have hN : (0 : ℝ) < N := by
    by_contra! hbad
    have hn : N = 0 := by exact_mod_cast (le_antisymm hbad (Nat.cast_nonneg N))
    rw [hn] at havg
    simp only [Nat.cast_zero, div_zero] at havg
    exact (not_le_of_gt (by positivity : 0 < 1 / M)) havg
  have hbig := (le_div_iff₀ hN).mp havg
  have hbig' : (N : ℝ) ≤ ‖G‖ * M := by
    apply (div_le_iff₀ hM).mp
    rw [div_eq_mul_inv, mul_comm]
    simpa only [one_div] using hbig
  have hg : ‖G‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul]
    dsimp only [G]
    rw [geom_sum_mul]
    calc
      _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hz]; norm_num
  have hdist := phase_sub_one_lower α
  have hleft := mul_le_mul_of_nonneg_right hbig' (abs_nonneg (α - (round α : ℝ)))
  change (N : ℝ) * integerDistance α ≤ ‖G‖ * M * integerDistance α at hleft
  have hright := mul_le_mul_of_nonneg_left hdist (norm_nonneg G)
  have hcombined : ‖G‖ * (4 * integerDistance α) ≤ 2 := hright.trans hg
  nlinarith [mul_le_mul_of_nonneg_right hcombined hM.le]

open Polynomial in
private theorem polynomial_difference (P : Polynomial ℝ) (d : ℕ) (hP : P.natDegree ≤ d + 1)
    (h : ℝ) :
    (taylor h P - P).natDegree ≤ d ∧ (taylor h P - P).coeff d = (d + 1 : ℕ) * h * P.coeff (d + 1) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub]
    by_cases hjP : P.natDegree < j
    · rw [coeff_eq_zero_of_natDegree_lt hjP, coeff_eq_zero_of_natDegree_lt]
      · simp
      · rwa [natDegree_taylor]
    · have he : j = P.natDegree := by omega
      rw [he, coeff_taylor_natDegree, coeff_natDegree, sub_self]
  · rw [coeff_sub, taylor_coeff]
    have hd : (hasseDeriv d P).natDegree ≤ 1 :=
      (natDegree_hasseDeriv_le P d).trans (by omega)
    rw [eval_eq_sum_range' (n := 2) (by omega : (hasseDeriv d P).natDegree < 2)]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one,
      hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    rw [add_comm 1 d, Nat.choose_succ_self_right]
    push_cast
    ring

open Polynomial in
private theorem phase_overlap (P : Polynomial ℝ) (N h : ℕ) (hh : h ≤ N) :
    let a (n : ℤ) := if n ∈ Icc 1 (N : ℤ) then additivePhase (P.eval (n : ℝ)) else 0
    correlation a N (h : ℤ) = ∑ n ∈ initialSegment (N - h),
      additivePhase ((taylor (h : ℝ) P - P).eval (n : ℝ)) := by
  dsimp only
  let a (n : ℤ) := if n ∈ Icc 1 (N : ℤ) then additivePhase (P.eval (n : ℝ)) else 0
  change correlation a N _ = _
  have ha : SupportedOnSegment N a := fun n hn => ite_eq_right hn
  rw [correlation_restrict N a ha, ← sum_integer_segment (N - h)
    (fun x => additivePhase ((taylor (h : ℝ) P - P).eval x))]
  have hS : (Icc 1 (N : ℤ)).filter (fun (n : ℤ) => n + (h : ℤ) ∈ Icc 1 (N : ℤ)) =
      Icc 1 ((N - h : ℕ) : ℤ) := by
    ext n
    simp only [mem_filter, mem_Icc, Nat.cast_sub hh]
    omega
  rw [hS]
  apply sum_congr rfl
  intro n hn
  simp only [mem_Icc, Nat.cast_sub hh] at hn
  have h₁ : n + (h : ℤ) ∈ Icc 1 (N : ℤ) := by simp only [mem_Icc]; omega
  have h₂ : n ∈ Icc 1 (N : ℤ) := by simp only [mem_Icc]; omega
  simp only [a, h₁, h₂, ite_true, phase_conj, ← phase_add, Int.cast_add, Int.cast_natCast,
    eval_neg, taylor_apply, eval_comp, eval_add, eval_X, eval_C, sub_eq_add_neg]

private theorem initialSegment_card (N : ℕ) : (initialSegment N).card = N := by
  simp [initialSegment, Nat.card_Icc]

open Polynomial in
/-- Use one scale M to bound the reciprocals of the average thresholds.
The shorter overlaps have normalized average at least 1 / M^3. The size
cutoff ensures that the resulting arc is short enough for linear recurrence. -/
private theorem scalar_at_scale (d : ℕ) (hd : 1 ≤ d) :
    ∃ A : ℕ, ∀ (M : ℝ), 16 ≤ M → (d : ℝ) ≤ M →
    ∀ (P : Polynomial ℝ) (N : ℕ), P.natDegree ≤ d → 0 < N →
      1 / M ≤ ‖finiteAverage (initialSegment N) (fun n => additivePhase (P.eval (n : ℝ)))‖ →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ M ^ A ∧
        integerDistance ((q : ℝ) * P.coeff d) * (N : ℝ) ^ d ≤ M ^ A := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst d
      refine ⟨1, ?_⟩
      intro M hM _ P N hP hN hAvg
      refine ⟨1, by decide, by norm_num; linarith, ?_⟩
      simpa using scalar_linear P hP N M (by linarith) hAvg
    obtain ⟨A, ih⟩ := ih (by omega)
    let B := 3 * A + 3
    let E := 3 * A + 3 * d
    let F := E + 2 * B + 3
    let D := max ((d + 1) * F) (max (3 * A + B + 2) (E + 2 * B + 1))
    refine ⟨D, ?_⟩
    intro M hM hdeg P N hP hN hAvg
    have hM1 : 1 ≤ M := by linarith
    have hMp : 0 < M := by linarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (0 : ℝ) < N := by positivity
    have hpow {i j : ℕ} (h : i ≤ j) : M ^ i ≤ M ^ j := pow_le_pow_right₀ hM1 h
    have hDp (i : ℕ) (hi : i ≤ D) : M ^ i ≤ M ^ D := hpow hi
    by_cases hsmall : (N : ℝ) ≤ M ^ F
    · refine ⟨1, by decide, by simpa using hDp 0 (Nat.zero_le _), ?_⟩
      simp only [Nat.cast_one, one_mul]
      calc
        _ ≤ 1 * (N : ℝ) ^ (d + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (abs_sub_round _).trans (by norm_num)
        _ ≤ M ^ ((d + 1) * F) := by
          rw [one_mul, Nat.mul_comm, pow_mul]
          exact pow_le_pow_left₀ hNp.le hsmall _
        _ ≤ M ^ D := hDp _ (le_max_left _ _)
    have hbig : M ^ F ≤ (N : ℝ) := (le_of_not_ge hsmall)
    have hNpow : (N : ℝ) ≤ (N : ℝ) ^ d := by
      simpa only [pow_one] using pow_le_pow_right₀ hN1 (show 1 ≤ d by omega)
    have hNlarge : 4 ≤ (1 / M) ^ 2 * N := by
      have hF : 3 ≤ F := by dsimp [F]; omega
      have hh := (hpow hF).trans hbig
      have hh' : 4 * M ^ 2 ≤ (N : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ M by linarith) (sq_nonneg M)]
      rw [div_pow, one_pow, one_div, inv_mul_eq_div]
      exact (le_div_iff₀ (by positivity)).mpr hh'
    have hcut : (N : ℝ) / M ^ 3 ≤ (1 / M) ^ 2 * N / 16 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hM hNp.le]
    let a (n : ℤ) := if n ∈ Icc 1 (N : ℤ) then additivePhase (P.eval (n : ℝ)) else 0
    have ha : SupportedOnSegment N a := fun n hn => ite_eq_right hn
    have ha' : OneBoundedOnIntegers a := by
      intro n
      by_cases hn : n ∈ Icc 1 (N : ℤ)
      · rw [show a n = additivePhase (P.eval (n : ℝ)) from ite_eq_left hn, phase_norm]
      · rw [ha n hn, norm_zero]
        exact zero_le_one
    have hsum :
        (1 / M) * (N : ℝ) ≤ ‖∑ n ∈ Icc 1 (N : ℤ), a n‖ := by
      rw [norm_segment_average, le_div_iff₀ hNp] at hAvg
      have he : (∑ n ∈ Icc 1 (N : ℤ), a n) =
          ∑ n ∈ initialSegment N, additivePhase (P.eval (n : ℝ)) := by
        rw [← sum_integer_segment N (fun x => additivePhase (P.eval x))]
        exact sum_congr rfl fun n hn => ite_eq_left hn
      rwa [he]
    let V := largePositiveShifts N a (1 / M)
    obtain ⟨hV, hVlen⟩ := largePositiveOverlaps N a (1 / M) (by positivity) hNlarge ha' ha hsum
    have hsub : V ⊆ initialSegment N := by
      intro h hh
      have hj := (mem_filter.mp (show h ∈ (initialSegment (N - 1)).filter _ from hh)).1
      simp only [initialSegment, mem_Icc] at hj ⊢
      omega
    have hchoice (h : ℕ) (hh : h ∈ V) : ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ M ^ (3 * A) ∧
        integerDistance ((q : ℝ) * (d + 1 : ℕ) * (h : ℝ) * P.coeff (d + 1)) ≤
          M ^ E / (N : ℝ) ^ d := by
      have hhN : h ≤ N := (mem_Icc.mp (hsub hh)).2
      let L := N - h
      let Q := taylor (h : ℝ) P - P
      have hL : (N : ℝ) / M ^ 3 ≤ (L : ℝ) := hcut.trans (hVlen h hh)
      have hLp : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
      have hL0 : 0 < L := by exact_mod_cast hLp
      have hcorr : (1 / M) ^ 2 * N / 16 ≤ ‖correlation a N (h : ℤ)‖ :=
        (mem_filter.mp (show h ∈ (initialSegment (N - 1)).filter _ from hh)).2
      have hsum' := hcut.trans hcorr
      rw [show correlation a N (h : ℤ) =
          ∑ n ∈ initialSegment L, additivePhase (Q.eval (n : ℝ)) from phase_overlap P N h hhN] at hsum'
      have hAvg' : 1 / M ^ 3 ≤ ‖finiteAverage (initialSegment L)
          (fun n => additivePhase (Q.eval (n : ℝ)))‖ := by
        rw [norm_segment_average, le_div_iff₀ hLp]
        have hLN : (L : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N h
        exact (show 1 / M ^ 3 * (L : ℝ) ≤ (N : ℝ) / M ^ 3 by
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hLN (by positivity)).trans hsum'
      have hM3 : M ≤ M ^ 3 := by simpa only [pow_one] using hpow (show 1 ≤ 3 by decide)
      have hdm : (d : ℝ) ≤ M ^ 3 := by
        exact (show (d : ℝ) ≤ M by push_cast at hdeg; linarith).trans hM3
      have hQ := polynomial_difference P d hP (h : ℝ)
      obtain ⟨q, hq, hqM, hqerr⟩ := ih (M ^ 3) (hM.trans hM3) hdm Q L hQ.1 hL0 hAvg'
      rw [← pow_mul] at hqM hqerr
      refine ⟨q, hq, hqM, ?_⟩
      rw [show (q : ℝ) * (d + 1 : ℕ) * (h : ℝ) * P.coeff (d + 1) =
        (q : ℝ) * Q.coeff d by rw [hQ.2]; ring]
      apply (le_div_iff₀ (by positivity : 0 < (N : ℝ) ^ d)).mpr
      have hL' := (div_le_iff₀ (by positivity : 0 < M ^ 3)).mp hL
      have hLd := pow_le_pow_left₀ hNp.le hL' d
      rw [mul_pow, ← pow_mul] at hLd
      have hdist : 0 ≤ integerDistance ((q : ℝ) * Q.coeff d) := abs_nonneg _
      have hs := mul_le_mul_of_nonneg_left hLd hdist
      have ht := mul_le_mul_of_nonneg_right hqerr (by positivity : 0 ≤ M ^ (3 * d))
      rw [← pow_add] at ht
      rw [show E = 3 * A + 3 * d from rfl]
      exact hs.trans (by simpa only [mul_assoc] using ht)
    classical
    let f (h : ℕ) := if hh : h ∈ V then (hchoice h hh).choose else 1
    have hf (h : ℕ) (hh : h ∈ V) := (hchoice h hh).choose_spec
    let T := initialSegment (Nat.floor (M ^ (3 * A)))
    have hm (h : ℕ) (hh : h ∈ V) : f h ∈ T := by
      have hFh := hf h hh
      simp only [T, initialSegment, mem_Icc, f, dite_eq_left hh]
      exact ⟨hFh.1, Nat.le_floor hFh.2.1⟩
    have hTcard : (T.card : ℝ) ≤ M ^ (3 * A) := by
      rw [show T.card = Nat.floor (M ^ (3 * A)) from initialSegment_card _]
      exact Nat.floor_le (by positivity)
    have hT : T.Nonempty := by
      refine ⟨1, ?_⟩
      simp only [T, initialSegment, mem_Icc, le_refl, true_and]
      exact Nat.le_floor (by simpa only [Nat.cast_one, pow_zero] using hpow (Nat.zero_le (3 * A)))
    let ρ : ℝ := 1 / M ^ B
    let e : ℝ := M ^ E / (N : ℝ) ^ d
    have hρp : 0 < ρ := by dsimp [ρ]; positivity
    have hep : 0 ≤ e := by dsimp [e]; positivity
    have hρ : (T.card : ℝ) * (ρ * N) ≤ V.card := by
      calc
        _ ≤ M ^ (3 * A) * (ρ * N) := mul_le_mul_of_nonneg_right hTcard (by positivity)
        _ = (N : ℝ) / M ^ 3 := by
          dsimp [ρ, B]
          rw [pow_add]
          field_simp
        _ ≤ _ := hcut.trans hV
    obtain ⟨q₀, hq₀, hS⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hT
      (by simpa only [nsmul_eq_mul] using hρ)
    let S := V.filter (fun h => f h = q₀)
    have hq₀pos : 0 < q₀ := (mem_Icc.mp hq₀).1
    have hq₀M : (q₀ : ℝ) ≤ M ^ (3 * A) := (Nat.cast_le.mpr (mem_Icc.mp hq₀).2).trans (Nat.floor_le (by positivity))
    have hρN : 16 / ρ ^ 2 ≤ (N : ℝ) := by
      have heq : 16 / ρ ^ 2 = 16 * M ^ (2 * B) := by
        dsimp only [ρ]
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one, ← pow_mul, Nat.mul_comm B 2]
      rw [heq]
      calc
        _ ≤ M * M ^ (2 * B) := mul_le_mul_of_nonneg_right hM (by positivity)
        _ = M ^ (2 * B + 1) := by rw [pow_succ]; ring
        _ ≤ _ := (hpow (by dsimp [F]; omega)).trans hbig
    have hεsmall : 2 * e ≤ ρ / 8 := by
      have hscale : M ^ (E + B + 1) ≤ (N : ℝ) ^ d :=
        ((hpow (by dsimp [F]; omega)).trans hbig).trans hNpow
      dsimp only [e, ρ]
      apply (le_div_iff₀ (by positivity : 0 < (8 : ℝ))).mpr
      apply (le_div_iff₀ (by positivity : 0 < M ^ B)).mpr
      field_simp
      rw [pow_succ, pow_add] at hscale
      nlinarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ M ^ E * M ^ B by positivity)]
    let α := (q₀ : ℝ) * (d + 1 : ℕ) * P.coeff (d + 1)
    have hhits (h : ℕ) (hh : h ∈ S) : HitsArc ((h : ℝ) * α) (-e) (2 * e) := by
      have hp := mem_filter.mp hh
      have hqerr := (hf h hp.1).2.2
      rw [← show f h = (hchoice h hp.1).choose by simp [f, hp.1], hp.2] at hqerr
      change integerDistance _ ≤ e at hqerr
      have hn : integerDistance ((h : ℝ) * α) ≤ e := by
        convert hqerr using 2
        dsimp [α]
        ring
      refine ⟨round ((h : ℝ) * α), (abs_le.mp hn).1, ?_⟩
      linarith [(abs_le.mp hn).2]
    obtain ⟨q₁, hq₁, hq₁M, hq₁err⟩ := shortArcRecurrence N α (-e) (2 * e) ρ S
      hρp (by positivity) hεsmall hρN ((filter_subset _ _).trans hsub) hS hhits
    have hq₁M' : (q₁ : ℝ) ≤ 2 * M ^ B := by
      simpa only [ρ, div_div_eq_mul_div, div_one] using hq₁M
    refine ⟨q₁ * q₀ * (d + 1), by positivity, ?_, ?_⟩
    · push_cast
      calc
        _ ≤ (2 * M ^ B) * M ^ (3 * A) * M := by
          gcongr
          exact_mod_cast hdeg
        _ = (M ^ B * M ^ (3 * A) * M) * 2 := by ring
        _ ≤ (M ^ B * M ^ (3 * A) * M) * M :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = M ^ (3 * A + B + 2) := by
          rw [pow_add, pow_add, pow_two]
          ring
        _ ≤ M ^ D := hDp _ ((le_max_left _ _).trans (le_max_right _ _))
    · have heq : ((q₁ * q₀ * (d + 1) : ℕ) : ℝ) * P.coeff (d + 1) = (q₁ : ℝ) * α := by
        dsimp [α]
        push_cast
        ring
      rw [heq]
      calc
        _ ≤ (8 * (2 * e) / (ρ ^ 2 * N)) * (N : ℝ) ^ (d + 1) :=
          mul_le_mul_of_nonneg_right hq₁err (by positivity)
        _ = 16 * M ^ (E + 2 * B) := by
          dsimp [e, ρ]
          rw [pow_succ, pow_add, pow_mul]
          field_simp
          ring
        _ ≤ M ^ (E + 2 * B + 1) := by
          rw [pow_succ]
          linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ M ^ (E + 2 * B) by positivity)]
        _ ≤ M ^ D := hDp _ ((le_max_right _ _).trans (le_max_right _ _))

/-- Appendix B, Lemma B.2, for polynomials of degree at most d. -/
theorem scalarLeadingCoefficient : scalarLeadingCoefficientStatement := by
  intro d hd
  obtain ⟨A, hA⟩ := scalar_at_scale d hd
  let K : ℝ := 16 + d
  have hK : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨K ^ A, A, by positivity, ?_⟩
  intro P N δ hP hN hδ hAvg
  have hNp : (0 : ℝ) < N := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [norm_segment_average] at hAvg
    refine hAvg.trans ((div_le_iff₀ hNp).mpr ?_)
    calc
      _ ≤ ∑ _ ∈ initialSegment N, (1 : ℝ) := norm_sum_le_of_le _ (fun n _ => (phase_norm _).le)
      _ = 1 * (N : ℝ) := by simp [initialSegment_card]
  let M := K / δ
  have hM : K ≤ M := by
    exact (le_div_iff₀ hδ).mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ K))
  have hM16 : 16 ≤ M := by dsimp [K] at hM; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hMd : (d : ℝ) ≤ M := by dsimp [K] at hM; linarith
  have hMavg : 1 / M ≤ δ := by
    dsimp only [M]
    rw [div_div_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by linarith : 0 < K)).mpr
      (by simpa using mul_le_mul_of_nonneg_left hK hδ.le)
  obtain ⟨q, hq, hqM, hqN⟩ := hA M hM16 hMd P N hP hN (hMavg.trans hAvg)
  have he : M ^ A = K ^ A / δ ^ A := div_pow _ _ _
  refine ⟨q, hq, he ▸ hqM, ?_⟩
  rw [← he]
  exact (le_div_iff₀ (by positivity)).mpr hqN

end LocalUniformity.ScalarLeading
