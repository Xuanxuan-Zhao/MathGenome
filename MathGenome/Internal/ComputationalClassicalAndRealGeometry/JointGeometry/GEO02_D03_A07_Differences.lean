import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Recurrence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Differences
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset Polynomial
open Specs.JointGeometry (ConeBinomialIdentity ConeEndpointHypotheses
  ConeEndpointSignedRecurrence ConeEndpointLast ConeEndpointDegreeBound)

namespace JointGeometry

private noncomputable def chooseDifference (x y z : ℚ) (k : ℕ) : ℚ :=
  Ring.choose x k + Ring.choose y k - 2 * Ring.choose z k

private lemma chooseDifference_step (x y z : ℚ) (k : ℕ) :
    chooseDifference (x + 1) (y + 1) (z + 1) (k + 1) -
      chooseDifference x y z (k + 1) = chooseDifference x y z k := by
  simp only [chooseDifference, Ring.choose_succ_succ]
  ring

private lemma chooseDifference_zero (x y z : ℚ) :
    chooseDifference x y z 0 = 0 := by
  norm_num [chooseDifference, Ring.choose_zero_right]

private noncomputable def shiftedChooseDifference (a b : ℕ → ℕ) (e i k : ℕ) (t : ℚ) : ℚ :=
  chooseDifference (t - a i + i - 1) (t - b i + i - 1) (t - e + i - 1) k

private lemma shiftedChooseDifference_step (a b : ℕ → ℕ) (e i k : ℕ) (t : ℚ) :
    shiftedChooseDifference a b e i (k + 1) (t + 1) -
      shiftedChooseDifference a b e i (k + 1) t =
    shiftedChooseDifference a b e i k t := by
  unfold shiftedChooseDifference
  have shift (u : ℕ) : t + 1 - u + i - 1 = (t - u + i - 1) + 1 := by ring
  simp only [shift, chooseDifference_step]

/-- The identity after taking q forward differences and evaluating at t.
The summands of order zero cancel, so the remaining indices start at q+1. -/
private lemma chooseDifference_sum_eq_zero {N e : ℕ} {a b : ℕ → ℕ}
    (h : ConeBinomialIdentity N e a b) (q : ℕ) (t : ℚ) :
    ∑ i ∈ Icc (q + 1) (N - 1), shiftedChooseDifference a b e i (i - q) t = 0 := by
  induction q generalizing t with
  | zero =>
    have heval := congrArg (evalRingHom t) h
    simp only [map_sum, map_add, map_sub, map_mul, map_ofNat,
      map_one, Ring.map_choose, map_zero] at heval
    simpa [shiftedChooseDifference, chooseDifference]
      using heval
  | succ q ih =>
    have hd :
        ∑ i ∈ Icc (q + 1) (N - 1),
          (shiftedChooseDifference a b e i (i - q) (t + 1) -
            shiftedChooseDifference a b e i (i - q) t) = 0 := by
      rw [sum_sub_distrib, ih, ih, sub_zero]
    have hstep :
        (∑ i ∈ Icc (q + 1) (N - 1),
          (shiftedChooseDifference a b e i (i - q) (t + 1) -
            shiftedChooseDifference a b e i (i - q) t)) =
        ∑ i ∈ Icc (q + 1) (N - 1), shiftedChooseDifference a b e i (i - (q + 1)) t := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := (mem_Icc.mp hi).1
      have hk : i - q = i - (q + 1) + 1 := by omega
      rw [hk, shiftedChooseDifference_step]
    rw [hstep] at hd
    rw [← hd]
    refine sum_subset ?_ ?_
    · exact Icc_subset_Icc_left (by omega)
    · intro i hi hnot
      have hi' := mem_Icc.mp hi
      have hk : i - (q + 1) = 0 := by
        have hh : ¬ q + 2 ≤ i := fun hh => hnot (mem_Icc.mpr ⟨hh, hi'.2⟩)
        omega
      simp [hk, shiftedChooseDifference, chooseDifference_zero]

private lemma choose_reflection (u k : ℕ) :
    Ring.choose ((k : ℚ) - 1 - u) k = (-1 : ℚ) ^ k * (u.choose k : ℚ) := by
  rw [show (k : ℚ) - 1 - u = -((u : ℚ) - k + 1) by ring, Ring.choose_neg,
    show (u : ℚ) - k + 1 + k - 1 = (u : ℚ) by ring, Ring.choose_natCast,
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private noncomputable def signedChooseDifference (a b e k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * ((a.choose k : ℚ) + b.choose k - 2 * (e.choose k : ℚ))

private lemma shiftedChooseDifference_reflection (a b : ℕ → ℕ) (e i j : ℕ)
    (hj : 1 ≤ j) (hji : j ≤ i) :
    shiftedChooseDifference a b e i (i - (j - 1)) (1 - (j : ℚ)) =
      signedChooseDifference (a i) (b i) e (i - j + 1) := by
  have hk : i - (j - 1) = i - j + 1 := by omega
  have hx (u : ℕ) :
      1 - (j : ℚ) - u + i - 1 = ((i - j + 1 : ℕ) : ℚ) - 1 - u := by
    push_cast [Nat.cast_sub hji]
    ring
  simp only [shiftedChooseDifference, chooseDifference, signedChooseDifference, hk, hx,
    choose_reflection]
  ring

theorem coneEndpointSignedRecurrence : ConeEndpointSignedRecurrence := by
  intro N e a b h j hj hjN
  have hd := chooseDifference_sum_eq_zero h.2.2.2.2.2.2 (j - 1) (1 - (j : ℚ))
  rw [show j - 1 + 1 = j by omega] at hd
  have hr :
      ∑ i ∈ Icc j (N - 1),
        shiftedChooseDifference a b e i (i - (j - 1)) (1 - (j : ℚ)) =
      ∑ i ∈ Icc j (N - 1), signedChooseDifference (a i) (b i) e (i - j + 1) := by
    exact sum_congr rfl fun i hi =>
      shiftedChooseDifference_reflection a b e i j hj (mem_Icc.mp hi).1
  rw [hr, ← insert_Icc_add_one_left_eq_Icc hjN,
    sum_insert (by simp)] at hd
  simp only [Nat.sub_self, zero_add, signedChooseDifference, pow_one, Nat.choose_one_right] at hd
  linarith only [hd]

theorem coneEndpointLast : ConeEndpointLast := by
  intro N e a b h
  have hr := coneEndpointSignedRecurrence N e a b h (N - 1) (by have := h.1; omega) le_rfl
  rw [Icc_eq_empty (by omega : ¬ N - 1 + 1 ≤ N - 1), sum_empty, add_zero] at hr
  exact_mod_cast hr

/-- Compare equal-length increments of the binomial coefficient from two starting points. -/
private lemma choose_increment_le {a b : ℕ} (h : a ≤ b) (d k : ℕ) :
    (a + d).choose (k + 1) + b.choose (k + 1) ≤
      a.choose (k + 1) + (b + d).choose (k + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    change (a + d + 1).choose (k + 1) + b.choose (k + 1) ≤
      a.choose (k + 1) + (b + d + 1).choose (k + 1)
    rw [Nat.choose_succ_succ' (a + d) k, Nat.choose_succ_succ' (b + d) k]
    have hd := Nat.choose_le_choose k (Nat.add_le_add_right h d)
    omega

private lemma choose_add_upper (a b k : ℕ) :
    a.choose (k + 1) + b.choose (k + 1) ≤ (a + b).choose (k + 1) := by
  simpa [add_comm] using choose_increment_le (Nat.zero_le a) b k

private lemma choose_pair_lower {a b e : ℕ} (hs : 2 * e ≤ a + b) (k : ℕ) :
    2 * e.choose (k + 1) ≤ a.choose (k + 1) + b.choose (k + 1) := by
  have balance (x y : ℕ) (hx : x ≤ e) (hxy : 2 * e ≤ x + y) :
      2 * e.choose (k + 1) ≤ x.choose (k + 1) + y.choose (k + 1) := by
    have h := choose_increment_le hx (e - x) k
    rw [show x + (e - x) = e by omega] at h
    have hy : e + (e - x) ≤ y := by omega
    have hmono := Nat.choose_le_choose (k + 1) hy
    omega
  by_cases ha : a ≤ e
  · exact balance a b ha hs
  by_cases hb : b ≤ e
  · simpa [add_comm] using balance b a hb (by omega)
  have h₁ := Nat.choose_le_choose (k + 1) (show e ≤ a by omega)
  have h₂ := Nat.choose_le_choose (k + 1) (show e ≤ b by omega)
  omega

private lemma endpoint_lower {N e : ℕ} {a b : ℕ → ℕ}
    (h : ConeEndpointHypotheses N e a b) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N - 1) :
    2 * e ≤ a i + b i := by
  have hm : i ∈ Set.Icc 1 N := ⟨hi, by omega⟩
  have hlast : N - 1 ∈ Set.Icc 1 N := ⟨by omega, by omega⟩
  rw [← coneEndpointLast N e a b h]
  exact Nat.add_le_add (h.2.2.1 hm hlast hiN) (h.2.2.2.1 hm hlast hiN)

private lemma coneEndpoint_offset {N e : ℕ} {a b : ℕ → ℕ}
    (h : ConeEndpointHypotheses N e a b) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    (a j : ℚ) + b j = 2 * (e : ℚ) +
      ∑ ell ∈ Icc 1 (N - 1 - j), signedChooseDifference (a (j + ell)) (b (j + ell)) e (ell + 1) := by
  have hr := coneEndpointSignedRecurrence N e a b h j hj hjN
  change _ = 2 * (e : ℚ) +
    ∑ i ∈ Icc (j + 1) (N - 1), signedChooseDifference (a i) (b i) e (i - j + 1) at hr
  rw [hr]
  congr 1
  refine sum_nbij' (fun i => i - j) (fun ell => j + ell) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  · intro ell hell
    rw [mem_Icc] at hell ⊢
    omega
  · intro i hi
    have := (mem_Icc.mp hi).1
    omega
  · intro ell _
    omega
  · intro i hi
    rw [show j + (i - j) = i by have := (mem_Icc.mp hi).1; omega]

/-- The first positive term keeps its subtraction. The term of offset two is
nonpositive and each remaining term is bounded by the binomial of the sum. -/
private lemma coneEndpoint_estimate {N e : ℕ} {a b : ℕ → ℕ}
    (h : ConeEndpointHypotheses N e a b) {j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N - 1) :
    (a j : ℚ) + b j ≤ 2 * (e : ℚ) + ((a (j + 1) + b (j + 1)).choose 2 : ℚ) -
      2 * (e.choose 2 : ℚ) +
      ∑ ell ∈ Icc 3 (N - 1 - j), ((a (j + ell) + b (j + ell)).choose (ell + 1) : ℚ) := by
  let f (ell : ℕ) := signedChooseDifference (a (j + ell)) (b (j + ell)) e (ell + 1)
  have hr := coneEndpoint_offset h hj (by omega : j ≤ N - 1)
  change _ = 2 * (e : ℚ) + ∑ ell ∈ Icc 1 (N - 1 - j), f ell at hr
  rw [← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ N - 1 - j),
    sum_insert (by simp)] at hr
  change _ = 2 * (e : ℚ) + (f 1 + ∑ ell ∈ Icc 2 (N - 1 - j), f ell) at hr
  have hlower (ell : ℕ) (hell : ell ≤ N - 1 - j) :
      (0 : ℚ) ≤ ((a (j + ell)).choose (ell + 1) : ℚ) + (b (j + ell)).choose (ell + 1) -
        2 * (e.choose (ell + 1) : ℚ) := by
    have hc := choose_pair_lower (endpoint_lower h (by omega : 1 ≤ j + ell)
      (by omega : j + ell ≤ N - 1)) ell
    exact sub_nonneg.mpr (by exact_mod_cast hc)
  have hsum :
      ∑ ell ∈ Icc 2 (N - 1 - j), f ell ≤
        ∑ ell ∈ Icc 3 (N - 1 - j), ((a (j + ell) + b (j + ell)).choose (ell + 1) : ℚ) := by
    calc
      _ ≤ ∑ ell ∈ Icc 3 (N - 1 - j), f ell := by
        refine sum_le_sum_of_subset_of_nonpos (Icc_subset_Icc_left (by decide)) ?_
        intro ell hell hnot
        have hmem := mem_Icc.mp hell
        have heq : ell = 2 := by
          by_contra hn
          exact hnot (mem_Icc.mpr ⟨by omega, hmem.2⟩)
        subst ell
        have hl := hlower 2 hmem.2
        norm_num [f, signedChooseDifference]
        linarith only [hl]
      _ ≤ _ := by
        refine sum_le_sum fun ell hell => ?_
        have hl := hlower ell (mem_Icc.mp hell).2
        have hu : ((a (j + ell)).choose (ell + 1) : ℚ) + (b (j + ell)).choose (ell + 1) ≤
            ((a (j + ell) + b (j + ell)).choose (ell + 1) : ℚ) := by
          exact_mod_cast choose_add_upper (a (j + ell)) (b (j + ell)) ell
        have he : 0 ≤ (e.choose (ell + 1) : ℚ) := by positivity
        have hc : 0 ≤ ((a (j + ell) + b (j + ell)).choose (ell + 1) : ℚ) := by positivity
        rcases neg_one_pow_eq_or ℚ (ell + 1) with hp | hp <;>
          simp only [f, signedChooseDifference, hp, one_mul, neg_one_mul] <;>
          linarith only [hl, hu, he, hc]
  have hfirst : f 1 ≤ ((a (j + 1) + b (j + 1)).choose 2 : ℚ) - 2 * (e.choose 2 : ℚ) := by
    have hu : ((a (j + 1)).choose 2 : ℚ) + (b (j + 1)).choose 2 ≤
        ((a (j + 1) + b (j + 1)).choose 2 : ℚ) := by
      exact_mod_cast choose_add_upper (a (j + 1)) (b (j + 1)) 1
    norm_num [f, signedChooseDifference]
    linarith only [hu]
  linarith only [hr, hsum, hfirst]

private lemma coneEndpoint_penultimate {N e : ℕ} {a b : ℕ → ℕ}
    (h : ConeEndpointHypotheses N e a b) :
    a (N - 2) + b (N - 2) ≤ e ^ 2 + 2 * e := by
  have hN := h.1
  have hr := coneEndpoint_estimate h (j := N - 2) (by omega) (by omega)
  rw [show N - 2 + 1 = N - 1 by omega, coneEndpointLast N e a b h,
    Icc_eq_empty (by omega : ¬ 3 ≤ N - 1 - (N - 2)), sum_empty, add_zero] at hr
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_mul, Nat.cast_ofNat] at hr
  have hc : (a (N - 2) : ℚ) + b (N - 2) ≤ (e : ℚ) ^ 2 + 2 * (e : ℚ) := by
    linarith only [hr, show (2 : ℚ) * e + 2 * e * (2 * e - 1) / 2 -
      2 * (e * ((e : ℚ) - 1) / 2) = (e : ℚ) ^ 2 + 2 * e by ring]
  exact_mod_cast hc

private lemma coneEndpoint_budget {e : ℕ} (he : 2 ≤ e) :
    2 * (e : ℚ) - 2 * (e.choose 2 : ℚ) ≤ 2 := by
  rw [Nat.cast_choose_two]
  have he' : (2 : ℚ) ≤ e := by exact_mod_cast he
  nlinarith only [mul_nonneg (show (0 : ℚ) ≤ e - 1 by linarith)
    (show (0 : ℚ) ≤ e - 2 by linarith)]

theorem coneEndpointDegreeBound : ConeEndpointDegreeBound := by
  intro N e a b h
  have hN := h.1
  have hb (d : ℕ) : ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 → N - 1 - j = d →
      a j + b j ≤ homogeneousDegreeBound e d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj hjN hd
      by_cases hzero : d = 0
      · rw [hzero, show j = N - 1 by omega, coneEndpointLast N e a b h,
          homogeneousDegreeBound_negOne]
      by_cases hone : d = 1
      · rw [hone, show j = N - 2 by omega, homogeneousDegreeBound_zero]
        exact coneEndpoint_penultimate h
      have hr := coneEndpoint_estimate h hj (by omega : j + 1 ≤ N - 1)
      rw [hd] at hr
      have hstep : a j + b j ≤ 2 + (a (j + 1) + b (j + 1)).choose 2 +
          ∑ ell ∈ Icc 3 d, (a (j + ell) + b (j + ell)).choose (ell + 1) := by
        have hh := coneEndpoint_budget h.2.1
        have hc : (a j : ℚ) + b j ≤ 2 + ((a (j + 1) + b (j + 1)).choose 2 : ℚ) +
            ∑ ell ∈ Icc 3 d, ((a (j + ell) + b (j + ell)).choose (ell + 1) : ℚ) := by
          linarith only [hr, hh]
        exact_mod_cast hc
      have hrec := homogeneousDegreeBound_step e (d - 1) (by omega)
      rw [show d - 1 + 1 = d by omega] at hrec
      rw [hrec]
      apply hstep.trans
      refine Nat.add_le_add (Nat.add_le_add_left (Nat.choose_le_choose 2 ?_) 2) ?_
      · exact ih (d - 1) (by omega) (j + 1) (by omega) (by omega) (by omega)
      · refine sum_le_sum fun ell hell => Nat.choose_le_choose (ell + 1) ?_
        have hmem := mem_Icc.mp hell
        exact ih (d - ell) (by omega) (j + ell) (by omega) (by omega) (by omega)
  exact fun j hj hjN => hb (N - 1 - j) j hj hjN rfl

end JointGeometry
