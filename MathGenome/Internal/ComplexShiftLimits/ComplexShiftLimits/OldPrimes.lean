import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeFlow
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace ComplexShiftLimits.OldPrimes

noncomputable section

abbrev discrepancy := OldPrimesSpec.discrepancy
abbrev targetTime := OldPrimesSpec.targetTime

theorem fitOldValues : OldPrimesSpec.fitOldValues := by
  intro B τ hτ
  let P := (Finset.Icc 1 B).filter Nat.Prime
  let ε : ℝ := τ / ((P.card : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let U (p : P) : Set Circle :=
    {z | ‖(1 : ℂ) - (z : ℂ)‖ / ((p.val : ℝ) - 1) < ε}
  have hprime : ∀ p ∈ P, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hopen (p : P) : IsOpen (U p) :=
    isOpen_lt (((continuous_const.sub continuous_subtype_val).norm).div_const _)
      continuous_const
  have hnonempty (p : P) : (U p).Nonempty := ⟨1, by simpa [U] using hε⟩
  obtain ⟨c, hc, L, hL, hvisit⟩ := PrimeFlow.uniformBoxFraction P hprime U hopen hnonempty
  refine ⟨L, hL, fun old χ w T => ?_⟩
  let a : ℕ → Circle := fun p => ResidueSpec.characterStar χ p * w p
  let z : P → Circle := fun p => (old p)⁻¹ * a p
  have hmass := hvisit (T - L) L le_rfl z
  rw [sub_add_cancel] at hmass
  obtain ⟨t, ht, hbox⟩ := nonempty_of_measure_ne_zero
    ((ENNReal.ofReal_pos.mpr (mul_pos hc hL)).trans_le hmass).ne'
  refine ⟨t, ht.1, ht.2.le, ?_⟩
  change (∑ p ∈ P, ‖(old p : ℂ) - (a p * ShiftSpec.twist t p : Circle)‖ /
    ((p : ℝ) - 1)) < τ
  have hterm (p : P) :
      ‖(old p : ℂ) - (a p * ShiftSpec.twist t p : Circle)‖ /
        ((p.val : ℝ) - 1) ≤ ε := by
    let v := z p * ShiftSpec.twist t p
    have hv : old p * v = a p * ShiftSpec.twist t p := by
      simp [v, z, ← mul_assoc]
    have hnorm : ‖(old p : ℂ) - (a p * ShiftSpec.twist t p : Circle)‖ =
        ‖(1 : ℂ) - (v : ℂ)‖ := by
      calc
        _ = ‖(old p : ℂ) * (1 - (v : ℂ))‖ := by
          rw [mul_sub, mul_one, ← Circle.coe_mul, hv]
        _ = _ := by rw [norm_mul, Circle.norm_coe, one_mul]
    rw [hnorm]
    exact (show ‖(1 : ℂ) - (v : ℂ)‖ / ((p.val : ℝ) - 1) < ε from hbox p).le
  calc
    _ ≤ ∑ _p ∈ P, ε := Finset.sum_le_sum fun p hp => hterm ⟨p, hp⟩
    _ = (P.card : ℝ) * ε := by simp
    _ < τ := by
      have hmul : ((P.card : ℝ) + 1) * ε = τ := by
        dsimp [ε]
        field_simp
      linarith

theorem restorePrimeValues : OldPrimesSpec.restorePrimeValues := by
  intro B N hBN old future ideal
  let values : ℕ → Circle := fun p => if p ≤ B then old p else if p ≤ N then ideal p else future p
  refine ⟨ShiftSpec.ofPrimeValues values, ?_, ?_, ?_⟩
  · intro p hp hpB
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime values p hp]
    simp [values, hpB]
  · intro p hp hpB hpN
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime values p hp]
    simp [values, hpB.not_ge, hpN]
  · intro p hp hpN
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime values p hp]
    simp [values, hpN.not_ge, ((lt_of_le_of_lt hBN hpN)).not_ge]

theorem boundedAdjustmentScale : OldPrimesSpec.boundedAdjustmentScale := by
  intro d β α hα hα' N t hN hbounded
  obtain ⟨L, hL⟩ := hbounded
  let x (j : ℕ) : ℝ := ((N j : ℕ) : ℝ)
  let k : ℕ := (d : ℕ) - 1
  let T := fun j => targetTime d β α (N j)
  have hd : (d : ℕ) = k + 1 := by dsimp [k]; have := d.pos; omega
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hx₁ (j : ℕ) : 1 ≤ x j := by
    change (1 : ℝ) ≤ ((N j : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ (N j : ℕ) from (N j).pos)
  have hx₀ (j : ℕ) : 0 < x j := zero_lt_one.trans_le (hx₁ j)
  have hlo : Tendsto (fun j => |T j| / x j ^ k) atTop atTop := by
    by_cases hβ : β = 0
    · have he (j : ℕ) : |T j| / x j ^ k = x j ^ α := by
        change |if β = 0 then x j ^ ((k : ℝ) + α) else β * x j ^ (d : ℕ)| / x j ^ k = _
        rw [ite_eq_left hβ, abs_of_nonneg (Real.rpow_nonneg (hx₀ j).le _),
          Real.rpow_add (hx₀ j), Real.rpow_natCast, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
      simp only [he]
      exact (tendsto_rpow_atTop hα).comp hx
    · have he (j : ℕ) : |T j| / x j ^ k = |β| * x j := by
        change |if β = 0 then x j ^ ((k : ℝ) + α) else β * x j ^ (d : ℕ)| / x j ^ k = _
        rw [ite_eq_right hβ, abs_mul, abs_of_nonneg (pow_nonneg (hx₀ j).le _), hd, pow_succ]
        field_simp [(hx₀ j).ne']
      simpa only [he] using hx.const_mul_atTop (abs_pos.mpr hβ)
  have hhi : Tendsto (fun j => T j / x j ^ (d : ℕ)) atTop (𝓝 β) := by
    by_cases hβ : β = 0
    · have he (j : ℕ) : T j / x j ^ (d : ℕ) = x j ^ (-(1 - α)) := by
        change (if β = 0 then x j ^ ((k : ℝ) + α) else β * x j ^ (d : ℕ)) / x j ^ (d : ℕ) = _
        rw [ite_eq_left hβ, ← Real.rpow_natCast (x j) (d : ℕ), ← Real.rpow_sub (hx₀ j), hd]
        push_cast
        congr 1
        ring
      simp only [he, hβ]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hα')).comp hx
    · have he (j : ℕ) : T j / x j ^ (d : ℕ) = β := by
        change (if β = 0 then x j ^ ((k : ℝ) + α) else β * x j ^ (d : ℕ)) / x j ^ (d : ℕ) = _
        rw [ite_eq_right hβ, mul_div_cancel_right₀ _ (by positivity)]
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => β) atTop (𝓝 β))
  constructor
  · change Tendsto (fun j => |t j| / x j ^ k) atTop atTop
    refine tendsto_atTop_mono (f := fun j => |T j| / x j ^ k - L) ?_ ?_
    · intro j
      have habs : |T j| ≤ |t j| + L := by
        have ht' := abs_add_le (t j) (T j - t j)
        rw [show t j + (T j - t j) = T j by ring, abs_sub_comm (T j)] at ht'
        linarith [hL j]
      have hpow : 1 ≤ x j ^ k := one_le_pow₀ (hx₁ j)
      have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL j)
      have hdiv : L / x j ^ k ≤ L := (div_le_iff₀ (by positivity)).mpr
        (by simpa using mul_le_mul_of_nonneg_left hpow hL₀)
      have ht' := div_le_div_of_nonneg_right habs (show 0 ≤ x j ^ k by positivity)
      rw [add_div] at ht'
      linarith
    · refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_atTop.1 hlo (b + L)] with j hj
      exact le_sub_iff_add_le.mpr hj
  · change Tendsto (fun j => t j / x j ^ (d : ℕ)) atTop (𝓝 β)
    have he : Tendsto (fun j => (t j - T j) / x j ^ (d : ℕ)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx₀ _) _)]
      refine squeeze_zero (g := fun j => L / x j ^ (d : ℕ)) (fun j => by positivity) (fun j => ?_) ?_
      · exact div_le_div_of_nonneg_right (hL j) (by positivity)
      · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop d.ne_zero).comp hx)
    convert hhi.add he using 1
    · funext j
      rw [← add_div, show T j + (t j - T j) = t j by ring]
    · simp

private theorem norm_circle_mul_sub (a b c d : Circle) :
    ‖((a * b : Circle) : ℂ) - (c * d : Circle)‖ ≤ ‖(a : ℂ) - c‖ + ‖(b : ℂ) - d‖ := by
  simp only [Circle.coe_mul]
  rw [show (a : ℂ) * b - (c : ℂ) * d = ((a : ℂ) - c) * b + (c : ℂ) * ((b : ℂ) - d) by ring]
  simpa only [norm_mul, Circle.norm_coe, mul_one, one_mul] using
    norm_add_le (((a : ℂ) - c) * b) ((c : ℂ) * ((b : ℂ) - d))

private theorem norm_circle_pow_sub (a b : Circle) (k : ℕ) :
    ‖((a ^ k : Circle) : ℂ) - (b ^ k : Circle)‖ ≤ (k : ℝ) * ‖(a : ℂ) - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (norm_circle_mul_sub _ _ _ _).trans (add_le_add_left ih _)

private theorem norm_circle_prod_sub (s : Finset ℕ) (a b : ℕ → Circle) :
    ‖((∏ p ∈ s, a p : Circle) : ℂ) - (∏ p ∈ s, b p : Circle)‖ ≤
      ∑ p ∈ s, ‖(a p : ℂ) - b p‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp]
    exact (norm_circle_mul_sub _ _ _ _).trans (add_le_add_right ih _)

private theorem phase_factorization (f : ShiftSpec.Phase) (n : ℕ) :
    f n = ∏ p ∈ n.factorization.support, f p ^ n.factorization p := by
  have hf : ShiftSpec.ofPrimeValues (fun p => f p) = f :=
    ShiftLimits.Phase.ext_on_primes (ShiftLimits.Phase.ofPrimeValues_apply_prime _)
  exact congrArg (fun g : ShiftSpec.Phase => g n) hf.symm

private theorem sum_prefix_factorization (N p : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, n.factorization p) = N.factorial.factorization p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp), ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    rfl

private theorem sum_prefix_factorization_le (N p : ℕ) (hp : p.Prime) :
    (∑ n ∈ Finset.Icc 1 N, (n.factorization p : ℝ)) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
  rw [← Nat.cast_sum, sum_prefix_factorization]
  have hk := Nat.factorization_factorial_le_div_pred hp N
  have hp' : 0 < p - 1 := by have := hp.two_le; omega
  have hm := (Nat.le_div_iff_mul_le hp').mp hk
  have hp₁ : 1 ≤ p := hp.one_lt.le
  have hm' : (N.factorial.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hm
  rw [Nat.cast_sub hp₁, Nat.cast_one] at hm'
  have hp₂ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact (le_div_iff₀ (sub_pos.mpr hp₂)).mpr hm'

private theorem sum_prefix_eq_range (N : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, g n) = ∑ n ∈ Finset.range N, g (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private theorem shift_sum_le (N : ℕ) (g : ℤ → ℝ) (h₀ : ∀ x, 0 ≤ g x)
    (h₂ : ∀ x, g x ≤ 2) (h : ℤ) :
    (∑ n ∈ Finset.Icc 1 N, g ((n : ℤ) + h)) ≤
      (∑ n ∈ Finset.Icc 1 N, g (n : ℤ)) + 2 * (h.natAbs : ℝ) := by
  simp only [sum_prefix_eq_range, Nat.cast_add, Nat.cast_one]
  let S (k : ℤ) := ∑ n ∈ Finset.range N, g ((n : ℤ) + 1 + k)
  have step (k : ℤ) : S (k + 1) + g (1 + k) = S k + g ((N : ℤ) + 1 + k) := by
    let f (n : ℕ) := g ((n : ℤ) + 1 + k)
    have he : (∑ n ∈ Finset.range N, f (n + 1)) + f 0 =
        (∑ n ∈ Finset.range N, f n) + f N :=
      (Finset.sum_range_succ' f N).symm.trans (Finset.sum_range_succ f N)
    simpa [f, S, Nat.cast_add, add_right_comm, add_assoc, add_comm, add_left_comm] using he
  have hpos (m : ℕ) : S (m : ℤ) ≤ S 0 + 2 * (m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      linarith [step (m : ℤ), h₀ (1 + (m : ℤ)), h₂ ((N : ℤ) + 1 + m)]
  have hneg (m : ℕ) : S (-(m : ℤ)) ≤ S 0 + 2 * (m : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      have hs := step (-((m : ℤ) + 1))
      rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring] at hs
      linarith [h₂ (1 + -((m : ℤ) + 1)), h₀ ((N : ℤ) + 1 + -((m : ℤ) + 1))]
  change S h ≤ S 0 + _
  rcases Int.eq_nat_or_neg h with ⟨m, rfl | rfl⟩
  · simpa using hpos m
  · simpa using hneg m

theorem restorationCost : OldPrimesSpec.restorationCost := by
  intro B N actual ideal hagree h
  let P := (Finset.Icc 1 B).filter Nat.Prime
  let D (p : ℕ) := ‖(actual p : ℂ) - ideal p‖
  let g (x : ℤ) := ‖(actual.circleExtend x : ℂ) - ideal.circleExtend x‖
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 (N : ℕ)) :
      g n ≤ ∑ p ∈ P, (n.factorization p : ℝ) * D p := by
    have hnN := (Finset.mem_Icc.mp hn).2
    change ‖(actual n : ℂ) - ideal n‖ ≤ _
    rw [phase_factorization actual n, phase_factorization ideal n]
    refine (norm_circle_prod_sub _ _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * D p :=
        Finset.sum_le_sum fun p _ => norm_circle_pow_sub (actual p) (ideal p) _
      _ = ∑ p ∈ n.factorization.support, if p ∈ P then (n.factorization p : ℝ) * D p else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hpP : p ∈ P
        · simp [hpP]
        · have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
          have hpn : p ≤ n := Nat.le_of_mem_primeFactors (by simpa using hp)
          have hpB : B < p := by
            have hp_pos : 1 ≤ p := hp'.one_lt.le
            simpa [P, hp', hp_pos, not_le] using hpP
          simp [hpP, D, hagree p hp' hpB (hpn.trans hnN)]
      _ = ∑ p ∈ P, (n.factorization p : ℝ) * D p := by
        rw [← Finset.sum_filter]
        refine Finset.sum_subset (fun p hp => (Finset.mem_filter.mp hp).2) ?_
        intro p hp hp'
        have hpz : p ∉ n.factorization.support := fun hs => hp' (Finset.mem_filter.mpr ⟨hs, hp⟩)
        simp [Finsupp.notMem_support_iff.mp hpz]
  have hsum : (∑ n ∈ Finset.Icc 1 (N : ℕ), g n) ≤
      ((N : ℕ) : ℝ) * discrepancy B actual ideal := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 (N : ℕ), ∑ p ∈ P, (n.factorization p : ℝ) * D p :=
        Finset.sum_le_sum hpoint
      _ = ∑ p ∈ P, (∑ n ∈ Finset.Icc 1 (N : ℕ), (n.factorization p : ℝ)) * D p := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ ≤ ∑ p ∈ P, (((N : ℕ) : ℝ) / ((p : ℝ) - 1)) * D p := by
        exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
          (sum_prefix_factorization_le N p (Finset.mem_filter.mp hp).2) (norm_nonneg _)
      _ = _ := by
        change _ = ((N : ℕ) : ℝ) * ∑ p ∈ P, D p / ((p : ℝ) - 1)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
  have hshift := shift_sum_le (N : ℕ) g (fun _ => norm_nonneg _) (fun x => by
    dsimp [g]
    simpa only [Circle.norm_coe, one_add_one_eq_two] using
      norm_sub_le (actual.circleExtend x : ℂ) (ideal.circleExtend x : ℂ)) h
  have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  change (∑ n ∈ Finset.Icc 1 (N : ℕ), g ((n : ℤ) + h)) / ((N : ℕ) : ℝ) ≤ _
  calc
    _ ≤ (((N : ℕ) : ℝ) * discrepancy B actual ideal + 2 * (h.natAbs : ℝ)) / ((N : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (hshift.trans (add_le_add_left hsum _)) hN.le
    _ = _ := by rw [add_div, mul_comm ((N : ℕ) : ℝ), mul_div_cancel_right₀ _ hN.ne']

end
end ComplexShiftLimits.OldPrimes
