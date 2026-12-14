import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LogChowla
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Affine
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SquareRemoval
import Mathlib.Data.Fintype.EquivFin

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Affine
open scoped BigOperators

namespace LocalUniformity.LogChowla

private theorem norm_prod_le_one {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) : ‖∏ i ∈ s, u i‖ ≤ 1 :=
  (Finset.norm_prod_le s u).trans (Finset.prod_le_one₀ (fun i _ => norm_nonneg (u i)) hu)

private theorem norm_prod_sub_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hus : ∀ j ∈ s, ‖u j‖ ≤ 1 := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hvs : ∀ j ∈ s, ‖v j‖ ≤ 1 := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖(u i - v i) * (∏ j ∈ s, u j) +
          v i * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_le_one s u hus))
          ((mul_le_of_le_one_left (norm_nonneg _) (hv i (Finset.mem_insert_self _ _))).trans
            (ih hus hvs)))

private theorem norm_cutoff_le_one (P : ℝ) (m : ℕ) :
    ‖SquareRemovalSpec.cutoff P m‖ ≤ 1 := by
  unfold SquareRemovalSpec.cutoff
  apply norm_prod_le_one
  intro p _
  split <;> simp

private theorem positive_period_mul (w : ArithmeticSequence) {q : ℕ}
    (hw : ∀ n, 0 < n → w (n + q) = w n) (d n : ℕ) (hn : 0 < n) :
    w (n + q * d) = w n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hw _ (by omega), ih]

private theorem logAverage_real_norm {X ω : ℝ} (hlog : 0 < Real.log ω)
    (D : ℕ → ℝ) (hD : ∀ n ∈ logWindow X ω, 0 ≤ D n) :
    ‖logAverage X ω (fun n => (D n : ℂ))‖ =
      (∑ n ∈ logWindow X ω, D n / (n : ℝ)) / Real.log ω := by
  have hsum : 0 ≤ ∑ n ∈ logWindow X ω, D n / (n : ℝ) :=
    Finset.sum_nonneg fun n hn => div_nonneg (hD n hn) (Nat.cast_nonneg n)
  have hcast : logAverage X ω (fun n => (D n : ℂ)) =
      (((∑ n ∈ logWindow X ω, D n / (n : ℝ)) / Real.log ω : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsum hlog.le)]

private theorem logAverage_sub_bound {ι : Type*} [Fintype ι] {X ω M : ℝ}
    (hω : LogAdmissible X ω) (u v : ArithmeticSequence)
    (D : ι → ℕ → ℝ) (hD : ∀ i n, 0 ≤ D i n)
    (hpoint : ∀ n ∈ logWindow X ω, ‖u n - v n‖ ≤ M * ∑ i, D i n) :
    ‖logAverage X ω u - logAverage X ω v‖ ≤
      M * ∑ i, ‖logAverage X ω (fun n => (D i n : ℂ))‖ := by
  have hlog : 0 < Real.log ω := Real.log_pos (by linarith [hω.1])
  simp_rw [logAverage_real_norm hlog _ (fun _ _ => hD _ _)]
  unfold logAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hlog]
  calc
    _ ≤ (∑ n ∈ logWindow X ω, M * (∑ i, D i n) / (n : ℝ)) / Real.log ω := by
      apply div_le_div_of_nonneg_right _ hlog.le
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [← sub_div, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hpoint n hn) (Nat.cast_nonneg n)
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro n _
      ring

theorem chowla_conditional (affine : AffineSpec.affineStatement) :
    LogChowlaSpec.chowlaStatement := by
  classical
  intro k a b e ha hab he hodd f hf w hw
  obtain ⟨⟨M, hM, hwM⟩, q, hq, hwq⟩ := hw
  let m (i : Fin (k + 1)) (n : ℕ) := a i * n + b i
  have hm (i) {n : ℕ} (hn : 0 < n) : 0 < m i n :=
    Nat.add_pos_left (Nat.mul_pos (ha i) hn) _
  -- Reindex the nonempty odd-exponent family for the affine theorem.
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => Odd (e i))
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hodd
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, S.card = l + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hS).ne'
  let equiv : Fin (l + 1) ≃ S := (S.equivFinOfCardEq hl).symm
  let L (n : ℕ) := ∏ i ∈ S, liouville (m i n)
  have hL (n : ℕ) : L n = ∏ j : Fin (l + 1), liouville (m (equiv j).val n) := by
    change (∏ i ∈ S, liouville (m i n)) = _
    rw [← Finset.prod_coe_sort S (fun i => liouville (m i n))]
    exact Fintype.prod_equiv equiv.symm (fun i => liouville (m i.val n))
      (fun j => liouville (m (equiv j).val n)) (fun i => by simp)
  have hLn (n : ℕ) (hn : 0 < n) : ‖L n‖ ≤ 1 :=
    norm_prod_le_one _ _ fun i _ => Arith.liouville_one_bounded _ (hm i hn)

  -- Fix the square-divisor cutoff before choosing the logarithmic threshold.
  choose C _hC herror using fun i => SquareRemoval.logAverage_cutoff_error_le
    (a i) (b i) (ha i)
  intro ε hε
  obtain ⟨P, hP⟩ := exists_gt (max 2 (2 * (M * ∑ i, C i) / ε))
  have hPtwo : 2 ≤ P := (le_max_left _ _).trans hP.le
  have hPpos : 0 < P := by linarith
  have hsmall : M * (∑ i, C i) / P < ε / 2 := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hP)
    apply (div_lt_iff₀ hPpos).mpr
    linarith
  -- Only Möbius factors contribute squarefree indicators.
  let U (i : Fin (k + 1)) (n : ℕ) :=
    if f i = liouville then (1 : ℂ) else moebius (m i n) ^ 2
  let V (i : Fin (k + 1)) (n : ℕ) :=
    if f i = liouville then (1 : ℂ) else SquareRemovalSpec.cutoff P (m i n)
  let W (n : ℕ) := w n * ∏ i, V i n
  have hU (i n) (hn : 0 < n) : ‖U i n‖ ≤ 1 := by
    unfold U
    split
    · simp
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Arith.moebius_one_bounded _ (hm i hn))
  have hV (i n) : ‖V i n‖ ≤ 1 := by
    unfold V
    split
    · simp
    · exact norm_cutoff_le_one _ _
  have hW : BoundedPeriodic W := by
    refine ⟨⟨M, hM, fun n hn => ?_⟩, ?_⟩
    · dsimp [W]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_prod_le_one _ _ fun i _ => hV i n)).trans (hwM n hn)
    · let d := ∏ p ∈ primesUpTo P, p ^ 2
      have hd : 0 < d := Finset.prod_pos fun p hp =>
        pow_pos ((mem_primesUpTo P p).mp hp).1.pos _
      refine ⟨q * d, Nat.mul_pos hq hd, fun n hn => ?_⟩
      dsimp [W]
      rw [positive_period_mul w hwq d n hn]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : f i = liouville
      · simp [V, hi]
      · have harg : m i (n + q * d) = m i n + (a i * q) * d := by
          dsimp [m]
          ring
        simp only [V, ite_eq_right hi, harg]
        exact (SquareRemoval.cutoff_periodic P hPtwo).nat_mul (a i * q) (m i n)

  have hfactor (n : ℕ) (hn : 0 < n) :
      (∏ i, f i (m i n) ^ e i) = (∏ i, U i n) * L n := by
    dsimp [L, S]
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Arith.liouville_pow _ (hm i hn)]
    by_cases hi : f i = liouville
    · simp [U, hi]
    · simp only [U, ite_eq_right hi]
      rw [(hf i).resolve_left hi, Arith.moebius_pow _ (hm i hn) _ (he i)]

  let u (n : ℕ) := w n * ∏ i, f i (m i n) ^ e i
  let v (n : ℕ) := W n * L n
  let D (i : Fin (k + 1)) (n : ℕ) := ‖SquareRemovalSpec.cutoff P (m i n) - moebius (m i n) ^ 2‖
  have hpoint (n : ℕ) (hn : 0 < n) : ‖u n - v n‖ ≤ M * ∑ i, D i n := by
    have hD (i) : ‖U i n - V i n‖ ≤ D i n := by
      by_cases hi : f i = liouville
      · simp [U, V, hi, D]
      · simp [U, V, hi, D, norm_sub_rev]
    have hprod := (norm_prod_sub_le Finset.univ (fun i => U i n) (fun i => V i n)
      (fun i _ => hU i n hn) (fun i _ => hV i n)).trans
      (Finset.sum_le_sum fun i _ => hD i)
    dsimp [u, v, W]
    rw [hfactor n hn]
    calc
      _ = ‖(w n * ((∏ i, U i n) - ∏ i, V i n)) * L n‖ := by ring_nf
      _ ≤ ‖w n * ((∏ i, U i n) - ∏ i, V i n)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hLn n hn)
      _ ≤ _ := by
        rw [norm_mul]
        exact mul_le_mul (hwM n hn) hprod (norm_nonneg _) hM

  obtain ⟨threshold, hthreshold⟩ := affine l (fun j => a (equiv j).val)
    (fun j => b (equiv j).val) (fun j => ha _) (fun i j hij =>
      hab (fun h => hij (equiv.injective (Subtype.ext h)))) W hW (ε / 2) (by positivity)
  refine ⟨threshold, fun x hx htx => ?_⟩
  have hv : ‖logAverage x.1 x.2 v‖ < ε / 2 := by
    simpa only [v, hL, abs_of_nonneg (norm_nonneg _)] using hthreshold x hx htx
  have huv : ‖logAverage x.1 x.2 u - logAverage x.1 x.2 v‖ < ε / 2 := by
    apply (logAverage_sub_bound hx u v D (fun _ _ => norm_nonneg _)
      (fun n hn => hpoint n ((mem_logWindow x.1 x.2 n).mp hn).1)).trans_lt
    calc
      _ ≤ M * ∑ i, C i / P := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => herror i P x.1 x.2 hPtwo hx) hM
      _ < ε / 2 := by simpa only [div_eq_mul_inv, Finset.sum_mul, mul_assoc] using hsmall
  change |‖logAverage x.1 x.2 u‖| < ε
  rw [abs_of_nonneg (norm_nonneg _)]
  have htriangle := norm_add_le (logAverage x.1 x.2 u - logAverage x.1 x.2 v)
    (logAverage x.1 x.2 v)
  rw [sub_add_cancel] at htriangle
  linarith

end LocalUniformity.LogChowla

theorem _root_.«LocalUniformity».«LogChowla».«chowla» : _root_.«LocalUniformity».«LogChowlaSpec».«chowlaStatement» :=
  @_root_.«LocalUniformity».«LogChowla».«chowla_conditional» (@_root_.«LocalUniformity».«Affine».«affine»)
