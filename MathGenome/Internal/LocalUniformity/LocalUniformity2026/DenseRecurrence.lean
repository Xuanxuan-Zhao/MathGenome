import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DenseRecurrence
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvHits
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Real.Pi.Bounds

open scoped BigOperators
open Finset Polynomial

namespace LocalUniformity.DenseRecurrence

open DenseRecurrenceSpec InvHitsSpec ScalarLeadingSpec InvSizeSpec

open private Near near_iff pigeonholeDenominator fiberPolynomial fiberPolynomial_eval
  fiberPolynomial_degree fiberPolynomial_coeff evaluate_scale inputPowerBound natPowerBound
  recurrenceMultivariate Near.mono Near.int_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvHits
open private phase_norm phase_add phase_int scalar_at_scale norm_segment_average
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading

theorem recurrence : DenseRecurrenceSpec.recurrenceStatement := InvHits.recurrence

private theorem interval_card (a : ℤ) (L : ℕ) :
    (Icc (a + 1) (a + (L : ℤ))).card = L := by
  rw [Int.card_Icc]
  omega

private theorem box_card {r : ℕ} (a : Fin r → ℤ) (L : Fin r → ℕ) :
    (box a L).card = ∏ i, L i := by
  simp [box, Fintype.card_piFinset]

private theorem norm_average {X : Type*} (T : Finset X) (f : X → ℂ) :
    ‖finiteAverage T f‖ = ‖∑ x ∈ T, f x‖ / T.card := by
  rw [finiteAverage, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]

private theorem box_sum_cons {r : ℕ} (a : Fin (r + 1) → ℤ) (L : Fin (r + 1) → ℕ)
    (f : (Fin (r + 1) → ℤ) → ℂ) :
    ∑ n ∈ box a L, f n =
      ∑ y ∈ box (Fin.tail a) (Fin.tail L),
        ∑ t ∈ Icc (a 0 + 1) (a 0 + (L 0 : ℤ)), f (Fin.cons t y) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => Fin.cons p.2 p.1)
  · rintro ⟨y,t⟩ hp
    obtain ⟨hy, ht⟩ := Finset.mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ht
    · simpa [Fin.tail] using Fintype.mem_piFinset.mp hy j
  · rintro ⟨y,t⟩ _ ⟨z,s⟩ _ h
    have h1 := congrArg Fin.tail h
    have h2 := congrFun h 0
    simpa using And.intro h1 h2
  · intro x hx
    refine ⟨(Fin.tail x, x 0), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.cons_self_tail x⟩
    · exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hx i.succ)
    · exact Fintype.mem_piFinset.mp hx 0
  · simp

private theorem richSums {X : Type*} (T : Finset X) (f : X → ℂ)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 < M)
    (hcap : ∀ x ∈ T, ‖f x‖ ≤ M)
    (hsum : 2 * δ * M * T.card ≤ ‖∑ x ∈ T, f x‖) :
    ∃ S ⊆ T, δ * T.card ≤ (S.card : ℝ) ∧ ∀ x ∈ S, δ * M ≤ ‖f x‖ := by
  classical
  let S := T.filter (fun x => δ * M ≤ ‖f x‖)
  refine ⟨S, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
  apply (mul_le_mul_iff_right₀ hM).mp
  have h := calc
    ‖∑ x ∈ T, f x‖ ≤ ∑ x ∈ T, ‖f x‖ := norm_sum_le _ _
    _ = (∑ x ∈ S, ‖f x‖) + ∑ x ∈ T \ S, ‖f x‖ := by
      rw [add_comm, sum_sdiff (show S ⊆ T from filter_subset _ _)]
    _ ≤ (S.card : ℝ) * M + (T.card : ℝ) * (δ * M) := by
      apply add_le_add
      · simpa [nsmul_eq_mul] using
          (sum_le_card_nsmul S (fun x => ‖f x‖) M (fun x hx => hcap x (mem_filter.mp hx).1))
      · apply le_trans (sum_le_card_nsmul _ _ _ ?_)
        · simp only [nsmul_eq_mul]
          gcongr
          exact sdiff_subset

        · intro x hx
          obtain ⟨hx, hxs⟩ := mem_sdiff.mp hx
          exact le_of_not_ge (fun h => hxs (mem_filter.mpr ⟨hx,h⟩))
  linarith [hsum.trans h]

private theorem box_average_rich_fibers {r : ℕ} (a : Fin (r + 1) → ℤ)
    (L : Fin (r + 1) → ℕ) (c : Exponent (r + 1) d → ℝ)
    (hL : 0 < L 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : 2 * δ ≤ ‖finiteAverage (box a L) (fun n => additivePhase (evaluate c n))‖) :
    ∃ S ⊆ box (Fin.tail a) (Fin.tail L),
      δ * ((box (Fin.tail a) (Fin.tail L)).card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ y ∈ S, δ ≤ ‖finiteAverage (Icc (a 0 + 1) (a 0 + (L 0 : ℤ)))
        (fun t => additivePhase ((fiberPolynomial c y).eval (t : ℝ)))‖ := by
  let I := Icc (a 0 + 1) (a 0 + (L 0 : ℤ))
  let f := fun y => ∑ t ∈ I, additivePhase ((fiberPolynomial c y).eval (t : ℝ))
  have hLr : 0 < (L 0 : ℝ) := by exact_mod_cast hL
  have hcard : (box a L).card = L 0 * (box (Fin.tail a) (Fin.tail L)).card := by
    simp [box_card, Fin.prod_univ_succ, Fin.tail]
  have hsum :
      2 * δ * (L 0 : ℝ) * ((box (Fin.tail a) (Fin.tail L)).card : ℝ) ≤
        ‖∑ y ∈ box (Fin.tail a) (Fin.tail L), f y‖ := by
    rw [norm_average, hcard, Nat.cast_mul, box_sum_cons] at havg
    have h := mul_le_mul_of_nonneg_right havg
      (by positivity : 0 ≤ (L 0 : ℝ) * ((box (Fin.tail a) (Fin.tail L)).card : ℝ))
    calc
      _ = 2 * δ * ((L 0 : ℝ) * ((box (Fin.tail a) (Fin.tail L)).card : ℝ)) := by ring
      _ ≤ _ := h.trans (by
        by_cases hz : (L 0 : ℝ) * ((box (Fin.tail a) (Fin.tail L)).card : ℝ) = 0
        · simp [hz]
        · simp [div_mul_cancel₀ _ hz, f, I, fiberPolynomial_eval])
  obtain ⟨S, hS, hcount, hrich⟩ := richSums (box (Fin.tail a) (Fin.tail L))
    f hδ hLr (by
      intro y _
      simpa [f, I, interval_card] using
        (norm_sum_le_of_le I (fun t _ => (phase_norm ((fiberPolynomial c y).eval (t : ℝ))).le))) hsum
  refine ⟨S, hS, hcount, fun y hy => ?_⟩
  rw [norm_average, interval_card, le_div_iff₀ hLr]
  exact hrich y hy

private theorem translated_interval_sum (a : ℤ) (L : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f n =
      ∑ n ∈ Icc 1 (L : ℤ), f (a + n) := by
  symm
  apply Finset.sum_bij (fun n _ => a + n)
  · simp only [mem_Icc]
    intro x hx
    omega
  · intro x _ y _ he
    omega
  · intro y hy
    simp only [mem_Icc] at hy
    refine ⟨y - a, ?_, by omega⟩
    simp only [mem_Icc]
    omega
  · simp

private theorem coeff_taylor_top (P : ℝ[X]) (a : ℝ) {d : ℕ} (hP : P.natDegree ≤ d) :
    (P.taylor a).coeff d = P.coeff d := by
  rcases eq_or_lt_of_le hP with h | h
  · rw [← h, coeff_taylor_natDegree, leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by simpa using h)]

private theorem phase_change (x y : ℝ) :
    ‖additivePhase x - additivePhase y‖ ≤ 8 * |x - y| := by
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * (x - y))
  rw [mul_comm Complex.I, ← additivePhase, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  have he : additivePhase x - additivePhase y = additivePhase y * (additivePhase (x - y) - 1) := by
    rw [mul_sub, ← phase_add]
    congr 1
    · congr 1
      ring
    · ring
  rw [he, norm_mul, phase_norm, one_mul]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith [Real.pi_lt_four]

private theorem norm_sum_interval_le (a : ℤ) (L : ℕ) (f : ℤ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f n‖ ≤ (L : ℝ) := by
  simpa [interval_card] using
    (norm_sum_le_of_le (Icc (a + 1) (a + (L : ℤ))) (fun n _ => hf n))

private theorem interval_sum_split (a : ℤ) (L M : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Icc (a + 1) (a + ((L + M : ℕ) : ℤ)), f n =
      (∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f n) +
      ∑ n ∈ Icc (a + (L : ℤ) + 1) (a + (L : ℤ) + (M : ℤ)), f n := by
  rw [← Finset.sum_union (by
    rw [Finset.disjoint_left]
    simp only [mem_Icc]
    intro x hx hy
    omega)]
  congr 1
  ext x
  simp only [mem_union, mem_Icc, Nat.cast_add]
  omega

private theorem shifted_interval_sum_close (a : ℤ) (L h : ℕ) (f : ℤ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f (n + (h : ℤ))) -
      ∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f n‖ ≤ 2 * h := by
  have he : (∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f (n + (h : ℤ))) =
      ∑ n ∈ Icc (a + (h : ℤ) + 1) (a + (h : ℤ) + (L : ℤ)), f n := by
    rw [translated_interval_sum, translated_interval_sum (a + (h : ℤ))]
    apply sum_congr rfl
    intro x _
    congr 1
    omega
  rw [he]
  have hs := interval_sum_split a L h f
  have ht := interval_sum_split a h L f
  rw [Nat.add_comm h L, hs] at ht
  rw [show (∑ n ∈ Icc (a + (h : ℤ) + 1) (a + (h : ℤ) + (L : ℤ)), f n) -
      ∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f n =
      (∑ n ∈ Icc (a + (L : ℤ) + 1) (a + (L : ℤ) + (h : ℤ)), f n) -
      ∑ n ∈ Icc (a + 1) (a + (h : ℤ)), f n by linear_combination -ht]
  have h1 := norm_sum_interval_le (a + (L : ℤ)) h f hf
  have h2 := norm_sum_interval_le a h f hf
  exact (norm_sub_le _ _).trans (by linarith)

private theorem progression_average (a : ℤ) (L q M : ℕ)
    (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hL : 0 < L)
    {δ : ℝ} (havg : 4 * δ * L ≤ ‖∑ n ∈ Icc (a + 1) (a + (L : ℤ)), f n‖)
    (hshift : 2 * (q : ℝ) * M ≤ δ * L) :
    ∃ x ∈ Icc (a + 1) (a + (L : ℤ)),
      3 * δ * M ≤ ‖∑ u ∈ initialSegment M, f (x + (q : ℤ) * (u : ℤ))‖ := by
  let I := Icc (a + 1) (a + (L : ℤ))
  let T := initialSegment M
  let S := ∑ n ∈ I, f n
  let v := fun u : ℕ => ∑ n ∈ I, f (n + (q : ℤ) * (u : ℤ))
  have hcard : T.card = M := by simp [T, initialSegment, Nat.card_Icc]
  have hclose (u : ℕ) (hu : u ∈ T) : ‖v u - S‖ ≤ δ * L := by
    have hu' : u ≤ M := (mem_Icc.mp hu).2
    have hh := shifted_interval_sum_close a L (q * u) f hf
    push_cast at hh
    refine hh.trans (le_trans ?_ hshift)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu') (by positivity : (0 : ℝ) ≤ 2 * q)
  have htotal : ‖(∑ u ∈ T, v u) - (M : ℂ) * S‖ ≤ (M : ℝ) * (δ * L) := by
    have h := norm_sum_le_of_le T hclose
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] using h
  have hbig : (3 * δ * (M : ℝ)) * (L : ℝ) ≤ ‖∑ u ∈ T, v u‖ := by
    have htriangle := norm_sub_norm_le ((M : ℂ) * S) (∑ u ∈ T, v u)
    rw [norm_mul, Complex.norm_natCast, norm_sub_rev] at htriangle
    linarith [mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (α := ℝ) M)]
  change _ ≤ ‖∑ u ∈ T, ∑ n ∈ I, f (n + (q : ℤ) * (u : ℤ))‖ at hbig
  rw [sum_comm] at hbig
  by_contra! hn
  have hI : I.Nonempty := Finset.card_pos.mp (by simpa [I, interval_card] using hL)
  have hh := sum_lt_sum_of_nonempty hI hn
  rw [sum_const, nsmul_eq_mul, show I.card = L by exact interval_card a L] at hh
  have hh' := (norm_sum_le I _).trans_lt hh
  linarith

private theorem phase_change_mod {x y ε : ℝ} (h : Near (x - y) ε) :
    ‖additivePhase x - additivePhase y‖ ≤ 8 * ε := by
  obtain ⟨z, hz⟩ := h
  have he : additivePhase (y + z) = additivePhase y := by
    rw [phase_add, phase_int, mul_one]
  rw [← he]
  apply (phase_change _ _).trans
  rw [show x - (y + z) = x - y - z by ring]
  gcongr

private theorem near_sum {X : Type*} (S : Finset X) (f ε : X → ℝ)
    (h : ∀ i ∈ S, Near (f i) (ε i)) :
    Near (∑ i ∈ S, f i) (∑ i ∈ S, ε i) := by
  classical
  choose z hz using h
  let g := fun i => if hi : i ∈ S then z i hi else 0
  refine ⟨∑ i ∈ S, g i, ?_⟩
  rw [Int.cast_sum, ← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i hi => by simpa only [g, dite_eq_left hi] using hz i hi))

private noncomputable def truncate (P : ℝ[X]) (k : ℕ) : ℝ[X] :=
  ∑ i ∈ range (k + 1), monomial i (P.coeff i)

private theorem truncate_natDegree (P : ℝ[X]) (k : ℕ) : (truncate P k).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem truncate_coeff_top (P : ℝ[X]) (k : ℕ) :
    (truncate P k).coeff k = P.coeff k := by
  simp [truncate, finsetSum_coeff, coeff_monomial]

private theorem eval_sub_truncate (P : ℝ[X]) {d k : ℕ} (hP : P.natDegree ≤ d) (hk : k ≤ d)
    (x : ℝ) :
    P.eval x - (truncate P k).eval x = ∑ i ∈ Ico (k + 1) (d + 1), P.coeff i * x ^ i := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [truncate, eval_finsetSum, eval_monomial]
  have hdis : Disjoint (range (k + 1)) (Ico (k + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    simp only [mem_range, mem_Ico]
    omega
  have hu : range (k + 1) ∪ Ico (k + 1) (d + 1) = range (d + 1) := by
    ext i
    simp only [mem_union, mem_range, mem_Ico]
    omega
  rw [← hu, sum_union hdis]
  ring

private theorem near_high_terms (P : ℝ[X]) {d k : ℕ} (hP : P.natDegree ≤ d) (hk : k ≤ d)
    (B U : ℝ) (N q : ℕ) (x y : ℤ) (hB : 1 ≤ B) (hd : (d : ℝ) ≤ B) (hU : 0 ≤ U)
    (hN : 0 < N) (hq : 0 < q) (hxy : (q : ℤ) ∣ y - x)
    (hx : |(x : ℝ)| ≤ B * N) (hy : |(y : ℝ)| ≤ B * N)
    (hhigh : ∀ i, k < i → i ≤ d → Near ((q : ℝ) * P.coeff i) (U / (N : ℝ) ^ i)) :
    Near ((P.eval (y : ℝ) - (truncate P k).eval (y : ℝ)) -
        (P.eval (x : ℝ) - (truncate P k).eval (x : ℝ)))
      (U * |(y : ℝ) - (x : ℝ)| * B ^ (d + 2) / N) := by
  have hqp : 0 < (q : ℝ) := by positivity
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hNp : 0 < (N : ℝ) := by positivity
  let T := Ico (k + 1) (d + 1)
  let E := U * |(y : ℝ) - (x : ℝ)| * B ^ (d + 1) / N
  have hsingle : ∀ i ∈ T, Near (P.coeff i * (y : ℝ) ^ i - P.coeff i * (x : ℝ) ^ i) E := by
    intro i hi
    have hki : k < i := (mem_Ico.mp hi).1
    have hid : i ≤ d := Nat.le_of_lt_succ (mem_Ico.mp hi).2
    have hip : 0 < i := by omega
    obtain ⟨z, hz⟩ := hhigh i hki hid
    obtain ⟨w, hw⟩ := hxy.trans (sub_dvd_pow_sub_pow y x i)
    have hwR : (y : ℝ) ^ i - (x : ℝ) ^ i = (q : ℝ) * (w : ℝ) := by exact_mod_cast hw
    refine ⟨z * w, ?_⟩
    have herr : |P.coeff i - (z : ℝ) / q| ≤ U / (N : ℝ) ^ i := by
      rw [show P.coeff i - (z : ℝ) / q = ((q : ℝ) * P.coeff i - z) / q by field_simp,
        abs_div, abs_of_pos hqp]
      exact (div_le_self (abs_nonneg _) hq1).trans hz
    have hdiff := abs_pow_sub_pow_le (y : ℝ) (x : ℝ) i
    have hpowdiff : |(y : ℝ) ^ i - (x : ℝ) ^ i| ≤
        |(y : ℝ) - (x : ℝ)| * B * (B * N) ^ (i - 1) := by
      apply hdiff.trans
      gcongr
      · exact (Nat.cast_le.mpr hid).trans hd
      · exact max_le hy hx
    push_cast
    rw [show P.coeff i * (y : ℝ) ^ i - P.coeff i * (x : ℝ) ^ i - (z : ℝ) * w =
      (P.coeff i - (z : ℝ) / q) * ((y : ℝ) ^ i - (x : ℝ) ^ i) by
        rw [← mul_sub, hwR]
        field_simp]
    rw [abs_mul]
    calc
      _ ≤ U / (N : ℝ) ^ i * (|(y : ℝ) - (x : ℝ)| * B * (B * N) ^ (i - 1)) := by
        gcongr
      _ = U * |(y : ℝ) - (x : ℝ)| * B ^ i / N := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
        rw [Nat.succ_sub_one, mul_pow, pow_succ B, pow_succ (N : ℝ)]
        field_simp
      _ ≤ E := by
        dsimp [E]
        gcongr
        omega
  rw [eval_sub_truncate P hP hk, eval_sub_truncate P hP hk, ← sum_sub_distrib]
  refine Near.mono (near_sum T _ (fun _ => E) hsingle) ?_
  simp only [sum_const, nsmul_eq_mul]
  have hcard : (T.card : ℝ) ≤ B := by
    apply le_trans _ hd
    exact_mod_cast (show T.card ≤ d by simp [T, Nat.card_Ico])
  calc
    _ ≤ B * E := by gcongr
    _ = _ := by dsimp [E]; rw [pow_succ]; ring

private theorem floor_between (x : ℝ) (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  refine ⟨?_, Nat.floor_le (by linarith)⟩
  have h := Nat.lt_floor_add_one x
  linarith

private theorem progression_small_shift {B : ℝ} (hB : 16 ≤ B) {N L q M C d : ℕ}
    (hN : 0 < N) (hL : (N : ℝ) / B ≤ L) (hq : (q : ℝ) ≤ B ^ C)
    (hM : (M : ℝ) ≤ (N : ℝ) / B ^ (2 * C + d + 7)) :
    (q : ℝ) * M ≤ (N : ℝ) / B ^ (C + d + 7) ∧
      2 * (q : ℝ) * M ≤ 1 / (4 * B) * L := by
  have h1 : 1 ≤ B := by linarith
  have hBp : 0 < B := by linarith
  have hs : (q : ℝ) * M ≤ (N : ℝ) / B ^ (C + d + 7) := calc
    _ ≤ B ^ C * ((N : ℝ) / B ^ (2 * C + d + 7)) := by gcongr
    _ = _ := by rw [show 2 * C + d + 7 = C + (C + d + 7) by omega, pow_add]; field_simp
  refine ⟨hs, ?_⟩
  rw [mul_assoc]
  calc
    _ ≤ 2 * ((N : ℝ) / B ^ (C + d + 7)) := by gcongr
    _ ≤ 2 * ((N : ℝ) / B ^ 3) := by
      gcongr
      omega
    _ ≤ 1 / (4 * B) * ((N : ℝ) / B) := by
      have hh : 8 ≤ B := by linarith
      apply (mul_le_mul_iff_right₀ (show 0 < (4 * B ^ 3 : ℝ) by positivity)).mp
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := by gcongr

private theorem phase_on_progression (P : ℝ[X]) {d k : ℕ} (hd : P.natDegree ≤ d) (hk : k ≤ d)
    (B : ℝ) (N q M C : ℕ) (x : ℤ) (hB : 16 ≤ B) (hdB : (d : ℝ) ≤ B)
    (hN : 0 < N) (hq : 0 < q)
    (hx : |(x : ℝ)| ≤ (B / 2) * N)
    (hshift : (q : ℝ) * M ≤ (N : ℝ) / B ^ (C + d + 7))
    (hhigh : ∀ i, k < i → i ≤ d → Near ((q : ℝ) * P.coeff i) (B ^ C / (N : ℝ) ^ i)) :
    ∀ t ∈ initialSegment M,
      ‖additivePhase (P.eval ((x : ℝ) + (q : ℝ) * t)) -
        additivePhase ((truncate P k).eval ((x : ℝ) + (q : ℝ) * t) +
          (P.eval (x : ℝ) - (truncate P k).eval (x : ℝ)))‖ ≤ 1 / (4 * B) := by
  intro t ht
  let y := x + (q : ℤ) * (t : ℤ)
  have h1 : 1 ≤ B := by linarith
  have hBp : 0 < B := by linarith
  have hy : (y : ℝ) = (x : ℝ) + (q : ℝ) * t := by simp [y]
  have hdiff : |(y : ℝ) - (x : ℝ)| ≤ (N : ℝ) / B ^ (C + d + 7) := by
    rw [hy, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp ht).2) (by positivity)).trans hshift
  have hdiffN : |(y : ℝ) - (x : ℝ)| ≤ N :=
    hdiff.trans (div_le_self (by positivity) (one_le_pow₀ h1))
  have hx' : |(x : ℝ)| ≤ B * N := hx.trans (by gcongr; linarith)
  have hy' : |(y : ℝ)| ≤ B * N := calc
    _ = |(y : ℝ) - (x : ℝ) + (x : ℝ)| := by rw [sub_add_cancel]
    _ ≤ |(y : ℝ) - (x : ℝ)| + |(x : ℝ)| := abs_add_le _ _
    _ ≤ (N : ℝ) + (B / 2) * N := add_le_add hdiffN hx
    _ ≤ _ := by
      have h := mul_nonneg (show (0 : ℝ) ≤ B / 2 - 1 by linarith)
        (Nat.cast_nonneg (α := ℝ) N)
      nlinarith
  have hnear := near_high_terms P hd hk B (B ^ C) N q x y h1 hdB (by positivity)
    hN hq (by exact ⟨(t : ℤ), by dsimp [y]; ring⟩) hx' hy' hhigh
  rw [← hy]
  have he : P.eval (y : ℝ) -
        ((truncate P k).eval (y : ℝ) + (P.eval (x : ℝ) - (truncate P k).eval (x : ℝ))) =
      (P.eval (y : ℝ) - (truncate P k).eval (y : ℝ)) -
        (P.eval (x : ℝ) - (truncate P k).eval (x : ℝ)) := by ring
  refine (phase_change_mod (show Near _ _ by rw [he]; exact hnear)).trans ?_
  calc
    _ ≤ 8 * (B ^ C * ((N : ℝ) / B ^ (C + d + 7)) * B ^ (d + 2) / N) := by gcongr
    _ = 8 / B ^ 5 := by
      rw [show C + d + 7 = C + (d + 2) + 5 by omega, pow_add B (C + (d + 2)), pow_add B C]
      field_simp
    _ ≤ _ := by
      apply (le_div_iff₀ (show 0 < 4 * B by positivity)).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < B ^ 5 by positivity)).mpr
      rw [pow_succ]
      have hb : (32 : ℝ) ≤ B ^ 4 := (by norm_num : (32 : ℝ) ≤ 16 ^ 4).trans
        (pow_le_pow_left₀ (by norm_num) hB 4)
      nlinarith [mul_le_mul_of_nonneg_right hb hBp.le]

/-- Recover one coefficient from the leading coefficient of the truncated phase on
a short progression. The output denominator is a multiple of the old one. -/
private theorem scalar_step (d k C : ℕ) (hk : 0 < k) (hkd : k ≤ d) :
    ∃ E F : ℕ, ∀ (B : ℝ) (N L q : ℕ) (a : ℤ) (P : ℝ[X]),
      16 ≤ B → (d : ℝ) ≤ B → 0 < N → B ^ F ≤ (N : ℝ) →
      (N : ℝ) / B ≤ L → P.natDegree ≤ d →
      (∀ x ∈ Icc (a + 1) (a + (L : ℤ)), |(x : ℝ)| ≤ B / 2 * N) →
      1 / B ≤ ‖finiteAverage (Icc (a + 1) (a + (L : ℤ)))
        (fun n => additivePhase (P.eval (n : ℝ)))‖ →
      0 < q → (q : ℝ) ≤ B ^ C →
      (∀ i, k < i → i ≤ d → Near ((q : ℝ) * P.coeff i) (B ^ C / (N : ℝ) ^ i)) →
      ∃ q' : ℕ, 0 < q' ∧ (q' : ℝ) ≤ B ^ E ∧
        ∀ i, k ≤ i → i ≤ d → Near ((q' : ℝ) * P.coeff i) (B ^ E / (N : ℝ) ^ i) := by
  obtain ⟨K, hK⟩ := scalar_at_scale k hk
  let G := 2 * C + d + 7
  let F := G + 1
  let E := 2 * K + F * k + C * k + C
  refine ⟨E, F, ?_⟩
  intro B N L q a P hB hdB hN hbig hL hP hbox havg hq hqB hhigh
  have hBp : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  have hNp : 0 < (N : ℝ) := by positivity
  have hLp : 0 < (L : ℝ) := (by positivity : 0 < (N : ℝ) / B).trans_le hL
  have hLnat : 0 < L := by exact_mod_cast hLp
  let M := ⌊(N : ℝ) / B ^ G⌋₊
  let δ := 1 / (4 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have htwo : 2 ≤ (N : ℝ) / B ^ G := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ hbig
    change 2 * B ^ G ≤ B ^ (G + 1)
    rw [pow_succ, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfloor := floor_between _ htwo
  have hMlow : (N : ℝ) / B ^ F ≤ (M : ℝ) := calc
    _ ≤ ((N : ℝ) / B ^ G) / 2 := by
      dsimp [F]
      rw [pow_succ, div_div]
      gcongr
      linarith
    _ ≤ _ := hfloor.1
  have hMp : 0 < (M : ℝ) := (by positivity : 0 < (N : ℝ) / B ^ F).trans_le hMlow
  have hMnat : 0 < M := by exact_mod_cast hMp
  obtain ⟨hshift, hshift'⟩ := progression_small_shift hB hN hL hqB hfloor.2
  have hsum : 4 * δ * (L : ℝ) ≤ ‖∑ n ∈ Icc (a + 1) (a + (L : ℤ)),
      additivePhase (P.eval (n : ℝ))‖ := by
    rw [norm_average, interval_card, le_div_iff₀ hLp] at havg
    convert havg using 1
    dsimp [δ]
    field_simp
  obtain ⟨x, hx, hprog⟩ := progression_average a L q M
    (fun n => additivePhase (P.eval (n : ℝ))) (fun n => (phase_norm _).le) hLnat hsum hshift'
  let D := (truncate P k).taylor (x : ℝ) |>.comp (Polynomial.C (q : ℝ) * X)
  have hD : D.natDegree ≤ k := by
    apply natDegree_comp_le.trans
    rw [natDegree_C_mul_X _ (by positivity : (q : ℝ) ≠ 0), mul_one, natDegree_taylor]
    exact truncate_natDegree P k
  have hDcoeff : D.coeff k = P.coeff k * (q : ℝ) ^ k := by
    dsimp [D]
    rw [comp_C_mul_X_coeff, coeff_taylor_top _ _ (truncate_natDegree P k), truncate_coeff_top]
  have hDeval (t : ℕ) : D.eval (t : ℝ) = (truncate P k).eval ((x : ℝ) + (q : ℝ) * t) := by
    simp [D, taylor_eval, eval_comp, add_comm]
  let f := fun t : ℕ => additivePhase (P.eval ((x : ℝ) + (q : ℝ) * t))
  let c := additivePhase (P.eval (x : ℝ) - (truncate P k).eval (x : ℝ))
  let g := fun t : ℕ => additivePhase (D.eval (t : ℝ)) * c
  have hclose (t : ℕ) (ht : t ∈ initialSegment M) : ‖f t - g t‖ ≤ δ := by
    simpa only [f, g, c, hDeval, ← phase_add] using
      phase_on_progression P hP hkd B N q M C x hB hdB hN hq (hbox x hx) hshift hhigh t ht
  have hdiff := norm_sum_le_of_le (initialSegment M) hclose
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, initialSegment, Nat.card_Icc, Nat.add_sub_cancel] at hdiff
  have hprog' : 3 * δ * (M : ℝ) ≤ ‖∑ t ∈ initialSegment M, f t‖ := by
    simpa only [f, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hprog
  have htwoAvg : 2 * δ ≤ ‖finiteAverage (initialSegment M)
      (fun n => additivePhase (D.eval (n : ℝ)))‖ := by
    rw [norm_segment_average, le_div_iff₀ hMp]
    have h := (norm_sub_norm_le (∑ t ∈ initialSegment M, f t)
      (∑ t ∈ initialSegment M, g t)).trans hdiff
    have hg : ‖∑ t ∈ initialSegment M, g t‖ =
        ‖∑ t ∈ initialSegment M, additivePhase (D.eval (t : ℝ))‖ := by
      simp only [g, ← sum_mul, norm_mul, c, phase_norm, mul_one]
    rw [hg] at h
    linarith
  have hBs : 16 ≤ B ^ 2 := by nlinarith
  have hdeg : (k : ℝ) ≤ B ^ 2 := by
    exact (Nat.cast_le.mpr hkd).trans (hdB.trans (by nlinarith))
  have havgD : 1 / B ^ 2 ≤ ‖finiteAverage (initialSegment M)
      (fun n => additivePhase (D.eval (n : ℝ)))‖ := by
    apply le_trans _ htwoAvg
    dsimp [δ]
    have h : (4 * B : ℝ) ≤ 2 * B ^ 2 := by nlinarith
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using h
  obtain ⟨s, hs, hsB, hsd⟩ := hK (B ^ 2) hBs hdeg D M hD hMnat havgD
  rw [← pow_mul] at hsB hsd
  let q' := s * q ^ k
  have hq' : (q' : ℝ) ≤ B ^ (2 * K + C * k) := by
    dsimp [q']
    push_cast
    rw [pow_add, pow_mul B C]
    gcongr
  refine ⟨q', by dsimp [q']; positivity, hq'.trans (pow_le_pow_right₀ h1 (by dsimp [E]; omega)), ?_⟩
  intro i hi hid
  rcases eq_or_lt_of_le hi with rfl | hi
  · refine near_iff.mpr ?_
    have hcoeff : (s : ℝ) * D.coeff k = (q' : ℝ) * P.coeff k := by
      simp only [hDcoeff, q', Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hcoeff] at hsd
    apply (le_div_iff₀ (by positivity)).mpr
    have hNM : (N : ℝ) ≤ B ^ F * M := by
      simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < B ^ F)).mp hMlow
    calc
      _ ≤ integerDistance ((q' : ℝ) * P.coeff k) * (B ^ F * (M : ℝ)) ^ k := by
        gcongr
        exact abs_nonneg _
      _ = integerDistance ((q' : ℝ) * P.coeff k) * (M : ℝ) ^ k * B ^ (F * k) := by
        rw [mul_pow, pow_mul]
        ring
      _ ≤ B ^ (2 * K + F * k) := by rw [pow_add]; gcongr
      _ ≤ B ^ E := pow_le_pow_right₀ h1 (by dsimp [E]; omega)
  · let m := s * q ^ (k - 1)
    have hm : (m : ℝ) ≤ (q' : ℝ) := by
      dsimp [m, q']
      push_cast
      gcongr
      · exact_mod_cast hq
      · omega
    have he : ((m : ℤ) : ℝ) * ((q : ℝ) * P.coeff i) = (q' : ℝ) * P.coeff i := by
      have hkq : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * q := by
        nth_rw 1 [show k = k - 1 + 1 by omega]
        rw [pow_succ]
      rw [Int.cast_natCast]
      simp only [q', m, Nat.cast_mul, Nat.cast_pow, hkq]
      ring
    have h := Near.int_mul (hhigh i hi hid) (m : ℤ)
    rw [he, Int.cast_natCast, abs_of_nonneg (by positivity)] at h
    refine Near.mono h ?_
    calc
      _ ≤ B ^ (2 * K + C * k) * (B ^ C / (N : ℝ) ^ i) := by gcongr; exact hm.trans hq'
      _ = B ^ (2 * K + C * k + C) / (N : ℝ) ^ i := by rw [pow_add B (2 * K + C * k) C, mul_div_assoc]
      _ ≤ B ^ E / (N : ℝ) ^ i := by
        gcongr
        dsimp [E]
        omega

private theorem scalar_coefficients (d : ℕ) (s : ℕ) (hs : s ≤ d) :
    ∃ C F : ℕ, ∀ (B : ℝ) (N L : ℕ) (a : ℤ) (P : ℝ[X]),
      16 ≤ B → (d : ℝ) ≤ B → 0 < N → B ^ F ≤ (N : ℝ) →
      (N : ℝ) / B ≤ L → P.natDegree ≤ d →
      (∀ x ∈ Icc (a + 1) (a + (L : ℤ)), |(x : ℝ)| ≤ B / 2 * N) →
      1 / B ≤ ‖finiteAverage (Icc (a + 1) (a + (L : ℤ)))
        (fun n => additivePhase (P.eval (n : ℝ)))‖ →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ C ∧
        ∀ i, d - s < i → i ≤ d → Near ((q : ℝ) * P.coeff i) (B ^ C / (N : ℝ) ^ i) := by
  induction s with
  | zero =>
    exact ⟨0, 0, fun B N L a P _ _ _ _ _ _ _ _ =>
      ⟨1, by decide, by simp, fun i h₁ h₂ => by omega⟩⟩
  | succ s ih =>
    obtain ⟨C, F₀, ih⟩ := ih (by omega)
    let k := d - s
    obtain ⟨E, F₁, step⟩ := scalar_step d k C (by dsimp [k]; omega) (by dsimp [k]; omega)
    refine ⟨E, max F₀ F₁, ?_⟩
    intro B N L a P hB hdB hN hsize hL hP hbox havg
    have h1 : 1 ≤ B := by linarith
    obtain ⟨q, hq, hqB, hhigh⟩ := ih B N L a P hB hdB hN
      ((pow_le_pow_right₀ h1 (le_max_left _ _)).trans hsize) hL hP hbox havg
    obtain ⟨q', hq', hq'B, hall⟩ := step B N L q a P hB hdB hN
      ((pow_le_pow_right₀ h1 (le_max_right _ _)).trans hsize) hL hP hbox havg hq hqB hhigh
    exact ⟨q', hq', hq'B, fun i hi hid => hall i (by dsimp [k]; omega) hid⟩

private theorem box_mem_bounds {r R N : ℕ} {a : Fin r → ℤ} {L : Fin r → ℕ}
    (hbox : ∀ i, -((R * N : ℕ) : ℤ) ≤ a i ∧ a i + (L i : ℤ) ≤ (R * N : ℕ))
    {n : Fin r → ℤ} (hn : n ∈ box a L) : InBox (R * N) n := by
  intro i
  have h := mem_Icc.mp (Fintype.mem_piFinset.mp hn i)
  have h' := hbox i
  omega

private theorem box_card_lower {r N : ℕ} {a : Fin r → ℤ} {L : Fin r → ℕ} {B : ℝ}
    (hB : 0 < B) (hL : ∀ i, (N : ℝ) / B ≤ (L i : ℝ)) :
    (N : ℝ) ^ r / B ^ r ≤ ((box a L).card : ℝ) := by
  rw [← div_pow, box_card, Nat.cast_prod]
  calc
    _ = ∏ _ : Fin r, (N : ℝ) / B := by simp only [prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hL i)

private theorem weight_cons {r d : ℕ} (k : Fin (d + 1)) (β : Exponent r d) :
    weight (Fin.cons k β) = k.val + weight β := by
  simp [weight, Fin.sum_univ_succ]

/-- Use a large set of good fibers for the first coordinate, then apply dense
small-values recurrence to each positive-degree coefficient of the fiber. -/
private theorem coefficient_on_box_head (r d : ℕ) :
    ∃ E F : ℕ, ∀ (B : ℝ) (N R : ℕ)
      (a : Fin (r + 1) → ℤ) (L : Fin (r + 1) → ℕ) (c : Exponent (r + 1) d → ℝ),
      16 ≤ B → (d : ℝ) ≤ B → 0 < R → (R : ℝ) ≤ B → 0 < N → B ^ F ≤ (N : ℝ) →
      (∀ i, -((R * N : ℕ) : ℤ) ≤ a i ∧ a i + (L i : ℤ) ≤ (R * N : ℕ)) →
      (∀ i, (N : ℝ) / B ≤ (L i : ℝ)) →
      1 / B ≤ ‖finiteAverage (box a L) (fun n => additivePhase (evaluate c n))‖ →
      ∀ (k : Fin (d + 1)) (β : Exponent r d), 0 < k.val →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ E ∧
          Near ((q : ℝ) * c (Fin.cons k β)) (B ^ E / (N : ℝ) ^ weight (Fin.cons k β)) := by
  obtain ⟨C, F₀, hscalar⟩ := scalar_coefficients d d le_rfl
  obtain ⟨D, F₁, hrec⟩ := recurrenceMultivariate d r
  let W := 2 * C + 2 * r + d + 3
  refine ⟨W * D + 2 * C, max (2 * F₀) (W * F₁), ?_⟩
  intro B N R a L c hB hdB hR hRB hN hsize hbox hL havg k β hk
  have hBp : 0 < B := by linarith
  have h1 : 1 ≤ B := by linarith
  have hNreal : 0 < (N : ℝ) := by positivity
  have hL0 : 0 < L 0 := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (N : ℝ) / B) (hL 0))
  let δ := 1 / (2 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have havg' : 2 * δ ≤ ‖finiteAverage (box a L) (fun n => additivePhase (evaluate c n))‖ := by
    convert havg using 1
    dsimp [δ]
    field_simp
  obtain ⟨S, hS, hdense, hfib⟩ := box_average_rich_fibers a L c hL0 hδ.le havg'
  have hcardS : (N : ℝ) ^ r / B ^ (r + 2) ≤ (S.card : ℝ) := calc
    _ ≤ δ * ((N : ℝ) ^ r / B ^ r) := by
      dsimp [δ]
      rw [pow_add B r 2, div_mul_eq_mul_div, one_mul, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      nlinarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (box_card_lower (a := Fin.tail a) (L := Fin.tail L) hBp (fun i => hL i.succ)) hδ.le).trans hdense
  have hcardpos : (0 : ℝ) < S.card := (by positivity : 0 < (N : ℝ) ^ r / B ^ (r + 2)).trans_le hcardS
  have hne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcardpos)
  let g := fun y => evaluate (fun b : Exponent r d => c (Fin.cons k b)) y
  have hg : ∀ y ∈ S, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ (2 * C) ∧
      Near ((q : ℝ) * g y) (B ^ (2 * C) / (N : ℝ) ^ k.val) := by
    intro y hy
    have hb2 : B ≤ B ^ 2 := by nlinarith
    have hsize₀ : (B ^ 2) ^ F₀ ≤ (N : ℝ) := by
      rw [← pow_mul]
      exact (pow_le_pow_right₀ h1 (le_max_left _ _)).trans hsize
    obtain ⟨q, hq, hqB, hnear⟩ := hscalar (B ^ 2) N (L 0) (a 0) (fiberPolynomial c y)
      (hB.trans hb2) (hdB.trans hb2) hN hsize₀
      ((div_le_div_of_nonneg_left hNreal.le hBp hb2).trans (hL 0))
      (fiberPolynomial_degree c y) (by
        intro x hx
        have ha := mem_Icc.mp hx
        have hb := hbox 0
        have hr : |(x : ℝ)| ≤ (R : ℝ) * N := by
          apply abs_le.mpr
          constructor
          · exact_mod_cast (by omega : -((R : ℤ) * (N : ℤ)) ≤ x)
          · exact_mod_cast (by omega : x ≤ (R : ℤ) * (N : ℤ))
        exact hr.trans (by
          gcongr
          nlinarith))
      ((show 1 / B ^ 2 ≤ δ by
        dsimp [δ]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith).trans (hfib y hy))
    rw [← pow_mul] at hqB
    have hh := hnear k.val (by simpa) (by omega)
    rw [fiberPolynomial_coeff, ← pow_mul] at hh
    exact ⟨q, hq, hqB, hh⟩
  obtain ⟨q, hq, hqB, T, hTS, hTcard, hT⟩ := pigeonholeDenominator S (B ^ (2 * C))
    (B ^ (2 * C) / (N : ℝ) ^ k.val) g hne (by positivity) hg
  let M := R * N
  have hM : 0 < M := Nat.mul_pos hR hN
  have hNM : (N : ℝ) ≤ M := by
    exact_mod_cast (Nat.le_mul_of_pos_left N hR)
  have hMB : (M : ℝ) ≤ B * N := by
    dsimp [M]
    rw [Nat.cast_mul]
    gcongr
  have hsize₁ : (B ^ W) ^ F₁ ≤ (M : ℝ) := by
    rw [← pow_mul]
    exact ((pow_le_pow_right₀ h1 (le_max_right _ _)).trans hsize).trans hNM
  have hTb : ∀ x ∈ T, InBox M x := by
    intro x hx
    exact box_mem_bounds (a := Fin.tail a) (L := Fin.tail L) (fun i => hbox i.succ) (hS (hTS hx))
  have hTd : (M : ℝ) ^ r / B ^ W ≤ (T.card : ℝ) := calc
    _ ≤ (B * (N : ℝ)) ^ r / B ^ W := by gcongr
    _ ≤ (N : ℝ) ^ r / B ^ (r + 2 + 2 * C) := by
      rw [mul_pow]
      have hpow := pow_le_pow_right₀ h1 (show r + (r + 2 + 2 * C) ≤ W by dsimp [W]; omega)
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        _ = (N : ℝ) ^ r * B ^ (r + (r + 2 + 2 * C)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((N : ℝ) ^ r / B ^ (r + 2)) / B ^ (2 * C) := by rw [div_div, ← pow_add]
    _ ≤ _ := (div_le_div_of_nonneg_right hcardS (by positivity)).trans hTcard
  have hTs (x : Fin r → ℤ) (hx : x ∈ T) :
      Near (evaluate (fun b => (q : ℝ) * c (Fin.cons k b)) x) (B ^ W / (M : ℝ) ^ k.val) := by
    rw [evaluate_scale]
    refine Near.mono (hT x hx) ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ B ^ (2 * C) * (B * (N : ℝ)) ^ k.val := by gcongr
      _ = B ^ (2 * C + k.val) * (N : ℝ) ^ k.val := by rw [mul_pow, pow_add, mul_assoc]
      _ ≤ _ := by
        gcongr
        dsimp [W]
        have := k.isLt
        omega
  obtain ⟨q', hq', hq'B, happ⟩ := hrec (B ^ W) M k.val
    (fun b => (q : ℝ) * c (Fin.cons k b)) T
    ((by norm_num : (2 : ℝ) ≤ 16).trans (hB.trans (by
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ W by dsimp [W]; omega)))) hM
    hsize₁ hk hTb hTd hTs β
  rw [← pow_mul] at hq'B happ
  refine ⟨q' * q, by positivity, ?_, ?_⟩
  · rw [Nat.cast_mul, pow_add]
    gcongr
  · rw [Nat.cast_mul, mul_assoc, weight_cons]
    refine Near.mono happ ?_
    calc
      _ ≤ B ^ (W * D) / (N : ℝ) ^ (k.val + weight β) := by gcongr
      _ ≤ _ := by gcongr; omega

private theorem evaluate_permute {r d : ℕ} (e : Equiv.Perm (Fin r))
    (c : Exponent r d → ℝ) (n : Fin r → ℤ) :
    evaluate (fun b : Exponent r d => c (b ∘ e.symm)) (n ∘ e) = evaluate c n := by
  let E : Exponent r d ≃ Exponent r d := e.symm.arrowCongr (Equiv.refl _)
  unfold evaluate
  rw [← E.sum_comp]
  apply sum_congr rfl
  intro β _
  congr 1
  · simp [E, Function.comp_def, Equiv.arrowCongr]
  · calc
      _ = ∏ i, (n (e i) : ℝ) ^ (β (e i)).val := by
        apply prod_congr rfl
        intro i _
        rfl
      _ = _ := Equiv.prod_comp e (fun i => (n i : ℝ) ^ (β i).val)

private theorem box_average_permute {r d : ℕ} (e : Equiv.Perm (Fin r))
    (a : Fin r → ℤ) (L : Fin r → ℕ) (c : Exponent r d → ℝ) :
    ‖finiteAverage (box (a ∘ e) (L ∘ e))
      (fun n => additivePhase (evaluate (fun b : Exponent r d => c (b ∘ e.symm)) n))‖ =
      ‖finiteAverage (box a L) (fun n => additivePhase (evaluate c n))‖ := by
  have hcard : (∏ i, (L ∘ e) i) = ∏ i, L i := Equiv.prod_comp e L
  rw [norm_average, norm_average, box_card, box_card, hcard]
  congr 2
  symm
  apply Finset.sum_bij (fun x _ => x ∘ e)
  · intro x hx
    exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hx (e i))
  · intro x _ y _ h
    funext i
    simpa using congrFun h (e.symm i)
  · intro x hx
    refine ⟨x ∘ e.symm, Fintype.mem_piFinset.mpr ?_, by ext i; simp⟩
    intro i
    simpa using Fintype.mem_piFinset.mp hx (e.symm i)
  · intro x _
    rw [evaluate_permute]

/-- A large polynomial phase mean forces controlled rational approximations at
the order of every positive-degree monomial. -/
theorem exponentialSum : DenseRecurrenceSpec.exponentialSumStatement := by
  intro r d R p
  cases r with
  | zero =>
      exact ⟨0, 0, fun A N _ _ a L c _ _ _ β hβ => by simp [weight] at hβ⟩
  | succ r =>
    obtain ⟨E, F, hcoeff⟩ := coefficient_on_box_head r d
    let u := p + (16 + d + R)
    refine ⟨u + E, u + F, ?_⟩
    intro A N hA hN a L c hbox hL havg β hβ
    let B := Q A u
    have hBpos : 0 < B := Real.exp_pos _
    have hNpos : 0 < (N : ℝ) := by have := hN.1; positivity
    have hBlarge : ((16 + d + R : ℕ) : ℝ) ≤ B := by
      have hpow := natPowerBound hA (16 + d + R)
      unfold B Q power
      apply hpow.trans
      apply le_trans (pow_le_pow_right₀ (by linarith) (show 16 + d + R ≤ u by dsimp [u]; omega))
      linarith [Real.add_one_le_exp (A ^ u)]
    push_cast at hBlarge
    have hpB : Q A p ≤ B :=
      (InvSize.boundsMonotone A p u hA (by dsimp [u]; omega)).2
    have hL' (i : Fin (r + 1)) : (N : ℝ) / B ≤ (L i : ℝ) :=
      (div_le_div_of_nonneg_left hNpos.le (Real.exp_pos _) hpB).trans (hL i)
    have hR : 0 < R := by
      by_contra! hz
      have he : R = 0 := by omega
      obtain ⟨hlo, hhi⟩ := hbox 0
      simp only [he, zero_mul, Nat.cast_zero, neg_zero] at hlo hhi
      have hL0 : 0 < L 0 := by
        have h := (by positivity : 0 < (N : ℝ) / B).trans_le (hL' 0)
        exact_mod_cast h
      omega
    have hsize : B ^ F ≤ (N : ℝ) := (inputPowerBound A hA u F).trans (by
      rw [← Real.exp_log hNpos]
      exact Real.exp_le_exp.mpr hN.2)
    have hAvg' : 1 / B ≤ ‖finiteAverage (box a L) (fun n => additivePhase (evaluate c n))‖ :=
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (Real.exp_pos _) hpB).trans havg
    have hex : ∃ i : Fin (r + 1), 0 < (β i).val := by
      by_contra! h
      have he : weight β = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))
      omega
    obtain ⟨i, hi⟩ := hex
    let e := Equiv.swap (0 : Fin (r + 1)) i
    let b : Exponent (r + 1) d := β ∘ e
    have hb : 0 < (b 0).val := by simpa [b, e] using hi
    have hweight : weight b = weight β := by
      exact Equiv.sum_comp e (fun j => (β j).val)
    have hc : (Fin.cons (b 0) (Fin.tail b)) ∘ e.symm = β := by
      rw [Fin.cons_self_tail]
      ext j
      simp [b]
    obtain ⟨q, hq, hqB, hnear⟩ := hcoeff B N R (a ∘ e) (L ∘ e)
      (fun γ => c (γ ∘ e.symm)) (by linarith) (by linarith) hR (by linarith) hN.1 hsize
      (fun j => hbox (e j)) (fun j => hL' (e j)) (by rw [box_average_permute]; exact hAvg')
      (b 0) (Fin.tail b) hb
    rw [hc, Fin.cons_self_tail, hweight] at hnear
    obtain ⟨z, hz⟩ := hnear
    have hQE := inputPowerBound A hA u E
    refine ⟨hN.1, hβ, q, fun _ => z, fun _ => c β - (z : ℝ) / q, hq,
      hqB.trans hQE, fun j => ⟨by ring, ?_⟩⟩
    have hqpos : 0 < (q : ℝ) := by positivity
    have hqone : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [show c β - (z : ℝ) / q = ((q : ℝ) * c β - z) / q by field_simp, abs_div, abs_of_pos hqpos]
    exact ((div_le_self (abs_nonneg _) hqone).trans hz).trans
      (div_le_div_of_nonneg_right hQE (by positivity))

/-- The exponential-sum assertion on the product of the integer intervals
`[1, N]`, with the same reference length in each coordinate. -/
theorem exponentialSum_on_initial_box (r d p : ℕ) :
    ∃ E F : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A F N →
      ∀ (c : Exponent r d → ℝ),
        precision A p ≤ ‖finiteAverage (Fintype.piFinset (fun _ : Fin r => Icc 1 (N : ℤ)))
          (fun n => additivePhase (evaluate c n))‖ →
        ∀ β, 0 < weight β → Rj A E N (weight β) (fun _ : Fin 1 => c β) := by
  obtain ⟨E, F, h⟩ := exponentialSum r d 1 p
  refine ⟨E, F, fun A N hA hN c havg => ?_⟩
  have hQ : 1 ≤ Q A p := Real.one_le_exp (by unfold power; positivity)
  exact h A N hA hN (fun _ => 0) (fun _ => N) c (by simp)
    (fun _ => div_le_self (by positivity) hQ) (by simpa [box] using havg)

end LocalUniformity.DenseRecurrence
