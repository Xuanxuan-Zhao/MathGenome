import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Order
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LogChowla
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SquareRemoval
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw
import Mathlib.Topology.UniformSpace.HeineCantor

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LogChowla
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OrbitBound
open Filter Finset
open scoped BigOperators ENat
open LocalUniformity.LoglawSpec LocalUniformity.SignMaximumSpec

namespace LocalUniformity.Order

open OrderSpec OrbitBoundSpec

noncomputable section

private theorem log_pos {X ω : ℝ} (h : LogAdmissible X ω) :
    0 < Real.log ω := Real.log_pos (by linarith [h.1])

private def realMean (X ω : ℝ) (g : ℕ → ℝ) : ℝ :=
  (∑ n ∈ logWindow X ω, g n / n) / Real.log ω

private theorem mean_mono {X ω : ℝ} (h : LogAdmissible X ω) {g k : ℕ → ℝ}
    (hle : ∀ n ∈ logWindow X ω, g n ≤ k n) :
    realMean X ω g ≤ realMean X ω k := by
  apply div_le_div_of_nonneg_right _ (log_pos h).le
  exact Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_right (hle n hn) (by positivity)

private theorem mean_cast (X ω : ℝ) (g : ℕ → ℝ) :
    (realMean X ω g : ℂ) = logAverage X ω (fun n => (g n : ℂ)) := by
  simp [realMean, logAverage]

private theorem mean_norm {X ω : ℝ} (h : LogAdmissible X ω) (g : ArithmeticSequence) :
    ‖logAverage X ω g‖ ≤ realMean X ω (fun n => ‖g n‖) := by
  simp only [logAverage, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (log_pos h)]
  apply div_le_div_of_nonneg_right _ (log_pos h).le
  refine (norm_sum_le _ _).trans ?_
  simp

private theorem mean_nonneg {X ω : ℝ} (h : LogAdmissible X ω) {g : ℕ → ℝ}
    (hg : ∀ n ∈ logWindow X ω, 0 ≤ g n) :
    0 ≤ realMean X ω g := by
  apply div_nonneg _ (log_pos h).le
  exact Finset.sum_nonneg fun n hn => div_nonneg (hg n hn) (by positivity)

private theorem mean_norm_eq {X ω : ℝ} (h : LogAdmissible X ω) {g : ℕ → ℝ}
    (hg : ∀ n ∈ logWindow X ω, 0 ≤ g n) :
    ‖logAverage X ω (fun n => (g n : ℂ))‖ = realMean X ω g := by
  rw [← mean_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mean_nonneg h hg)]

private theorem log_sub (X ω : ℝ) (g k : ArithmeticSequence) :
    logAverage X ω (fun n => g n - k n) = logAverage X ω g - logAverage X ω k := by
  simp only [logAverage, sub_div, Finset.sum_sub_distrib]

private theorem log_const_mul (X ω : ℝ) (c : ℂ) (g : ArithmeticSequence) :
    logAverage X ω (fun n => c * g n) = c * logAverage X ω g := by
  simp only [logAverage, mul_div_assoc, ← Finset.mul_sum]

private theorem log_sum {ι : Type*} (X ω : ℝ) (s : Finset ι) (g : ι → ArithmeticSequence) :
    logAverage X ω (fun n => ∑ i ∈ s, g i n) = ∑ i ∈ s, logAverage X ω (g i) := by
  simp only [logAverage, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem mean_sum {ι : Type*} (X ω : ℝ) (s : Finset ι) (g : ι → ℕ → ℝ) :
    realMean X ω (fun n => ∑ i ∈ s, g i n) = ∑ i ∈ s, realMean X ω (g i) := by
  simp only [realMean, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem mean_const_mul (X ω : ℝ) (c : ℝ) (g : ℕ → ℝ) :
    realMean X ω (fun n => c * g n) = c * realMean X ω g := by
  simp only [realMean, mul_div_assoc, ← Finset.mul_sum]

private theorem mean_one (X ω : ℝ) :
    realMean X ω (fun _ => 1) = LoglawSpec.harmonicMass X ω / Real.log ω := by
  simp only [realMean, LoglawSpec.harmonicMass, one_div]

private theorem log_to_harmonic {X ω : ℝ} (h : LogAdmissible X ω) (g : ArithmeticSequence) :
    logAverage X ω g = (LoglawSpec.harmonicMass X ω / Real.log ω : ℝ) * harmonicExpectation X ω g := by
  have hm := (Loglaw.probability X ω h).1
  push_cast
  unfold logAverage harmonicExpectation
  have hm' : (↑(LoglawSpec.harmonicMass X ω) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

private theorem log_shift_constant (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ω g, LogAdmissible X ω → OneBounded g →
      ‖logAverage X ω (fun n => g (n + j)) - logAverage X ω g‖ ≤ C / Real.log ω := by
  obtain ⟨C, hC, hb⟩ := Loglaw.shift j
  refine ⟨C, hC, fun X ω g h hg => ?_⟩
  have hm := (Loglaw.probability X ω h).1
  have hratio : 0 ≤ LoglawSpec.harmonicMass X ω / Real.log ω := by positivity [log_pos h]
  rw [log_to_harmonic h, log_to_harmonic h, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hratio]
  calc
    _ ≤ (LoglawSpec.harmonicMass X ω / Real.log ω) * (C / LoglawSpec.harmonicMass X ω) :=
      mul_le_mul_of_nonneg_left (hb X ω g h hg) hratio
    _ = C / Real.log ω := by field_simp

private def signWord (J n : ℕ) (j : Fin J) : Bool :=
  decide (liouville (n + (j.val + 1)) = 1)

private theorem sign_word_eq (J n : ℕ) (j : Fin J) :
    (sign (signWord J n j) : ℂ) = liouville (n + (j.val + 1)) := by
  have hs := Arith.liouville_sq (n + (j.val + 1)) (by omega)
  rcases (sq_eq_one_iff).mp hs with h | h <;> norm_num [sign, signWord, h]

private theorem prod_sign_indicator (J n : ℕ) (σ : Fin J → Bool) :
    (∏ j : Fin J, (1 + (sign (σ j) : ℂ) * liouville (n + (j.val + 1)))) =
      if signWord J n = σ then (2 : ℂ) ^ J else 0 := by
  classical
  simp_rw [← sign_word_eq J n]
  by_cases h : signWord J n = σ
  · simp only [h, ite_true]
    have heq (j : Fin J) : 1 + (sign (σ j) : ℂ) * (sign (σ j) : ℂ) = 2 := by
      cases σ j <;> norm_num [sign]
    simp [heq]
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ : ∃ j, signWord J n j ≠ σ j := by
      by_contra! hc
      exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases h₁ : signWord J n j <;> cases h₂ : σ j <;> simp_all [sign]

private def pattern {J : ℕ} (σ : Fin J → Bool) (n : ℕ) : ℝ :=
  if signWord J n = σ then 1 else 0

private theorem pattern_error (X ω : ℝ) (J : ℕ)
    (σ : Fin J → Bool) {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ s : Finset (Fin J), s.Nonempty → ‖correlation s X ω‖ ≤ τ) :
    |realMean X ω (pattern σ) - ((2 : ℝ) ^ J)⁻¹| ≤
      (|LoglawSpec.harmonicMass X ω / Real.log ω - 1| + (2 : ℝ) ^ J * τ) / (2 : ℝ) ^ J := by
  classical
  let U := (Finset.univ : Finset (Fin J)).powerset
  let c : Finset (Fin J) → ℂ := fun s => ∏ j ∈ s, (sign (σ j) : ℂ)
  have hU : (∅ : Finset (Fin J)) ∈ U := by simp [U]
  have hcard : U.card = 2 ^ J := by simp [U]
  have hexpand (n : ℕ) : (2 : ℂ) ^ J * (pattern σ n : ℂ) =
      ∑ s ∈ U, c s * ∏ j ∈ s, liouville (n + (j.val + 1)) := by
    have he := Finset.prod_one_add (R := ℂ) (f := fun j : Fin J =>
      (sign (σ j) : ℂ) * liouville (n + (j.val + 1))) Finset.univ
    rw [prod_sign_indicator J n σ] at he
    simp only [Finset.prod_mul_distrib] at he
    simpa [pattern, U, c, apply_ite] using he
  have hlin : (2 : ℂ) ^ J * (realMean X ω (pattern σ) : ℂ) =
      ∑ s ∈ U, c s * correlation s X ω := by
    rw [mean_cast, ← log_const_mul]
    simp_rw [hexpand]
    rw [log_sum]
    simp only [correlation, log_const_mul]
  have hsplit : (∑ s ∈ U, c s * correlation s X ω) =
      ∑ s ∈ U.erase ∅, c s * correlation s X ω +
        (LoglawSpec.harmonicMass X ω / Real.log ω : ℝ) := by
    rw [← Finset.sum_erase_add U (fun s => c s * correlation s X ω) hU]
    congr 1
    simp only [c, correlation, prod_empty, one_mul, ← mean_one, mean_cast, Complex.ofReal_one]
  have hcoeff (s : Finset (Fin J)) : ‖c s‖ = 1 := by
    simp only [c, norm_prod]
    exact Finset.prod_eq_one fun j _ => by cases σ j <;> norm_num [sign]
  have hrest : ‖∑ s ∈ U.erase ∅, c s * correlation s X ω‖ ≤ (2 : ℝ) ^ J * τ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _s ∈ U.erase ∅, τ := Finset.sum_le_sum fun s hs => by
        rw [norm_mul, hcoeff, one_mul]
        exact hc s (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1)
      _ ≤ (2 : ℝ) ^ J * τ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hτ
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset ∅ U)).trans_eq hcard
  rw [hsplit] at hlin
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hcast : (2 : ℂ) ^ J = ((2 : ℝ) ^ J : ℝ) := by push_cast; norm_num
  rw [hcast, ← Complex.ofReal_mul] at hlin
  have heq : (((2 : ℝ) ^ J * (realMean X ω (pattern σ) - ((2 : ℝ) ^ J)⁻¹) : ℝ) : ℂ) =
      (∑ s ∈ U.erase ∅, c s * correlation s X ω) +
        ((LoglawSpec.harmonicMass X ω / Real.log ω - 1 : ℝ) : ℂ) := by
    rw [mul_sub, mul_inv_cancel₀ hp.ne', Complex.ofReal_sub, hlin, Complex.ofReal_sub,
      Complex.ofReal_one]
    abel
  have ht := norm_add_le (∑ s ∈ U.erase ∅, c s * correlation s X ω)
    ((LoglawSpec.harmonicMass X ω / Real.log ω - 1 : ℝ) : ℂ)
  rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp,
    Complex.norm_real, Real.norm_eq_abs] at ht
  exact (le_div_iff₀ hp).mpr (by nlinarith only [ht, hrest])

private theorem word_mean_le (X ω : ℝ) (J : ℕ)
    (ψ : (Fin J → Bool) → ℝ) (hψ : ∀ σ, 0 ≤ ψ σ ∧ ψ σ ≤ 1)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ s : Finset (Fin J), s.Nonempty → ‖correlation s X ω‖ ≤ τ) :
    realMean X ω (fun n => ψ (signWord J n)) ≤
      finiteAverage Finset.univ ψ + |LoglawSpec.harmonicMass X ω / Real.log ω - 1| + (2 : ℝ) ^ J * τ := by
  classical
  let D : ℝ := |LoglawSpec.harmonicMass X ω / Real.log ω - 1| + (2 : ℝ) ^ J * τ
  have hD : 0 ≤ D := by positivity [abs_nonneg (LoglawSpec.harmonicMass X ω / Real.log ω - 1)]
  have hcard : ((Fintype.card (Fin J → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ J := by
    simp
  have hexpand (n : ℕ) : ψ (signWord J n) =
      ∑ σ : Fin J → Bool, ψ σ * pattern σ n := by
    symm
    rw [Finset.sum_eq_single (signWord J n)]
    · simp [pattern]
    · intro σ _ hne
      simp [pattern, Ne.symm hne]
    · simp
  simp_rw [hexpand, mean_sum, mean_const_mul]
  change (∑ σ : Fin J → Bool, ψ σ * realMean X ω (pattern σ)) ≤ _
  calc
    _ ≤ ∑ σ : Fin J → Bool, (ψ σ * ((2 : ℝ) ^ J)⁻¹ + D / (2 : ℝ) ^ J) := by
      apply Finset.sum_le_sum
      intro σ _
      have hd := (abs_le.mp (pattern_error X ω J σ hτ hc)).2
      have ha : realMean X ω (pattern σ) ≤ ((2 : ℝ) ^ J)⁻¹ + D / (2 : ℝ) ^ J := by
        dsimp [D] at *
        linarith
      calc
        _ ≤ ψ σ * (((2 : ℝ) ^ J)⁻¹ + D / (2 : ℝ) ^ J) :=
          mul_le_mul_of_nonneg_left ha (hψ σ).1
        _ ≤ _ := by
          rw [mul_add]
          have hb := mul_le_of_le_one_left
            (div_nonneg hD (show 0 ≤ (2 : ℝ) ^ J by positivity)) (hψ σ).2
          linarith only [hb]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, hcard, finiteAverage, Finset.expect_eq_sum_div_card,
        div_eq_mul_inv]
      have hp : (2 : ℝ) ^ J ≠ 0 := by positivity
      rw [mul_comm ((2 : ℝ) ^ J) D, mul_assoc D, mul_inv_cancel₀ hp, mul_one]
      dsimp [D]
      ring

private theorem add_period_mul {w : ArithmeticSequence} {q : ℕ}
    (hw : ∀ n, 0 < n → w (n + q) = w n)
    (n k : ℕ) (hn : 0 < n) : w (n + k * q) = w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hw _ (by omega), ih]

private theorem weight_phase {w : ArithmeticSequence} {q : ℕ} (hq : 0 < q)
    (hw : ∀ n, 0 < n → w (n + q) = w n) {n : ℕ} (hn : 0 < n) :
    ∃ r : Fin q, ∀ j : ℕ, w (n + j) = w ((r.val + 1) + j) := by
  let r : Fin q := ⟨(n - 1) % q, Nat.mod_lt _ hq⟩
  have heq : n = (r.val + 1) + ((n - 1) / q) * q := by
    have hs := Nat.mod_add_div (n - 1) q
    rw [Nat.mul_comm q] at hs
    dsimp [r]
    omega
  refine ⟨r, fun j => ?_⟩
  conv_lhs => rw [heq]
  rw [Nat.add_right_comm]
  exact add_period_mul hw _ _ (by omega)

private theorem orbit_bound_of_correlations
    {Y : Type*} [Nonempty Y] (T : Y → Y) (F : Y → ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (w : ArithmeticSequence) (hw : OneBounded w) (q J : ℕ) (hq : 0 < q)
    (hp : ∀ n, 0 < n → w (n + q) = w n) (hJ : 0 < J) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ω, LogAdmissible X ω → ∀ τ : ℝ, 0 ≤ τ →
      (∀ s : Finset (Fin J), s.Nonempty → ‖correlation s X ω‖ ≤ τ) →
      ∀ y, ‖logAverage X ω (orbitSequence T F w y)‖ ≤
        signOrbitMean T F w q J + K / Real.log ω + (2 : ℝ) ^ J * τ := by
  classical
  obtain ⟨M, hM, hm⟩ := Loglaw.massEstimate
  choose C hC hs using fun j : Fin J => log_shift_constant (j.val + 1)
  refine ⟨M + (∑ j, C j) / J + 1, ?_, fun X ω h τ hτ hc y => ?_⟩
  · linarith [div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ => hC j) (Nat.cast_nonneg J)]
  let u := orbitSequence T F w y
  have hu : OneBounded u := by
    intro n hn
    simp only [u, orbitSequence, norm_mul]
    calc
      _ ≤ ‖w n‖ * 1 * 1 := by
        gcongr
        · exact Arith.liouville_one_bounded n hn
        · exact hF _
      _ ≤ 1 := by simpa using hw n hn
  let a : ArithmeticSequence := fun n => (∑ j : Fin J, u (n + (j.val + 1))) / (J : ℂ)
  have hjc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hjr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hdiff : logAverage X ω a - logAverage X ω u =
      (∑ j : Fin J, (logAverage X ω (fun n => u (n + (j.val + 1))) -
        logAverage X ω u)) / (J : ℂ) := by
    have hlin : logAverage X ω a =
        (∑ j : Fin J, logAverage X ω (fun n => u (n + (j.val + 1)))) / (J : ℂ) := by
      simp only [a, div_eq_inv_mul, log_const_mul, log_sum]
    rw [hlin, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have he : ‖logAverage X ω a - logAverage X ω u‖ ≤
      ((∑ j, C j) / J) / Real.log ω := by
    rw [hdiff, norm_div, Complex.norm_natCast]
    calc
      _ ≤ (∑ j : Fin J, ‖logAverage X ω (fun n => u (n + (j.val + 1))) -
          logAverage X ω u‖) / (J : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) hjr.le
      _ ≤ (∑ j : Fin J, C j / Real.log ω) / (J : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hs j X ω u h hu) hjr.le
      _ = _ := by
        rw [div_right_comm (∑ j, C j)]
        simp only [Finset.sum_div]
  let B (σ : Fin J → Bool) (z : Y) (r : Fin q) :=
    ‖(∑ j : Fin J, (sign (σ j) : ℂ) *
      (w ((r.val + 1) + (j.val + 1)) * F ((T^[j.val + 1]) z))) / (J : ℂ)‖
  have hb (σ : Fin J → Bool) (z : Y) (r : Fin q) : B σ z r ≤ 1 := by
    dsimp [B]
    rw [norm_div, Complex.norm_natCast, div_le_one hjr]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : Fin J, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have hsign : ‖(sign (σ j) : ℂ)‖ = 1 := by cases σ j <;> norm_num [sign]
        rw [norm_mul, hsign, one_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_right (hw _ (by omega)) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hF _)
      _ = _ := by simp
  have hb' (σ) (z) : (⨆ r, B σ z r) ≤ 1 := by
    let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    exact ciSup_le (hb σ z)
  have hsup (σ) (z) (r) : B σ z r ≤ signOrbitMaximum T F w q J σ :=
    (le_ciSup (f := B σ z) ⟨1, fun b ⟨i, hi⟩ => hi ▸ hb σ z i⟩ r).trans
      (le_ciSup (f := fun i : Y => ⨆ r, B σ i r)
        ⟨1, fun b ⟨i, hi⟩ => hi ▸ hb' σ i⟩ z)
  have hψ (σ) : 0 ≤ signOrbitMaximum T F w q J σ ∧ signOrbitMaximum T F w q J σ ≤ 1 :=
    ⟨(norm_nonneg _).trans (hsup σ (Classical.choice ‹Nonempty Y›) ⟨0, hq⟩), ciSup_le (hb' σ)⟩
  have ha : ‖logAverage X ω a‖ ≤ realMean X ω (fun n =>
      signOrbitMaximum T F w q J (signWord J n)) := by
    apply (mean_norm h a).trans
    apply mean_mono h
    intro n hn
    obtain ⟨r, hr⟩ := weight_phase hq hp ((mem_logWindow X ω n).mp hn).1
    refine le_trans (le_of_eq ?_) (hsup (signWord J n) ((T^[n]) y) r)
    have heq : (∑ j : Fin J, u (n + (j.val + 1))) =
        ∑ j : Fin J, (sign (signWord J n j) : ℂ) *
          (w ((r.val + 1) + (j.val + 1)) * F ((T^[j.val + 1]) ((T^[n]) y))) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [sign_word_eq, u, orbitSequence, ← Function.iterate_add_apply, hr]
      rw [Nat.add_comm (j.val + 1) n]
      ring
    simp only [a, B, heq]
  have hm' : |LoglawSpec.harmonicMass X ω / Real.log ω - 1| ≤ M / Real.log ω := by
    have heq : LoglawSpec.harmonicMass X ω / Real.log ω - 1 =
        (LoglawSpec.harmonicMass X ω - Real.log ω) / Real.log ω := by field_simp [ (log_pos h).ne' ]
    rw [heq, abs_div, abs_of_pos (log_pos h)]
    exact div_le_div_of_nonneg_right (hm X ω h) (log_pos h).le
  have htri := norm_sub_le (logAverage X ω a) (logAverage X ω a - logAverage X ω u)
  rw [sub_sub_cancel] at htri
  have hword := word_mean_le X ω J _ hψ hτ hc
  change _ ≤ signOrbitMean T F w q J + |LoglawSpec.harmonicMass X ω / Real.log ω - 1| +
    (2 : ℝ) ^ J * τ at hword
  rw [add_div, add_div]
  linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (log_pos h).le]

private theorem correlation_eventual (chowla : LogChowlaSpec.chowlaStatement)
    {J : ℕ} (s : Finset (Fin J)) (hs : s.Nonempty) :
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖correlation s x.1 x.2‖) := by
  let k := s.card - 1
  let e : s ≃ Fin (k + 1) := s.equivFinOfCardEq (by have hcard := Finset.card_pos.mpr hs; dsimp [k]; omega)
  let b : Fin (k + 1) → ℕ := fun i => (e.symm i).val.val + 1
  have hb : Function.Injective b := by
    intro i j hij
    apply e.symm.injective
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_right_cancel hij
  have hc := chowla k (fun _ => 1) b (fun _ => 1) (fun _ => Nat.one_pos)
    (fun i j hij => by simpa using fun h => hij (hb h).symm) (fun _ => Nat.one_pos)
    ⟨⟨0, by omega⟩, by decide⟩ (fun _ => liouville) (fun _ => Or.inl rfl)
    (fun _ => 1) ⟨⟨1, by norm_num, by simp⟩, ⟨1, by decide, by simp⟩⟩
  have heq (n : ℕ) : (∏ i : Fin (k + 1), liouville (n + b i)) =
      ∏ j ∈ s, liouville (n + (j.val + 1)) := by
    rw [← Finset.prod_coe_sort s]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  simpa only [correlation, one_mul, pow_one, heq] using hc

private theorem eventual_budget (chowla : LogChowlaSpec.chowlaStatement)
    (J : ℕ) {K t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    ∃ Ω : ℝ, ∀ X ω, LogAdmissible X ω → Ω ≤ ω →
      K / Real.log ω ≤ t ∧
        ∀ s : Finset (Fin J), s.Nonempty → ‖correlation s X ω‖ ≤ τ := by
  classical
  have hcut (s : Finset (Fin J)) : ∃ Ω : ℝ, s.Nonempty →
      ∀ X ω, LogAdmissible X ω → Ω ≤ ω → ‖correlation s X ω‖ ≤ τ := by
    by_cases hs : s.Nonempty
    · obtain ⟨Ω, hΩ⟩ := correlation_eventual chowla s hs τ hτ
      exact ⟨Ω, fun _ X ω h hw => by simpa using (hΩ (X, ω) h hw).le⟩
    · exact ⟨0, fun hn => (hs hn).elim⟩
  choose Ω hΩ using hcut
  let U : Finset (Finset (Fin J)) := Finset.univ
  have hU : U.Nonempty := ⟨∅, Finset.mem_univ _⟩
  refine ⟨max (Real.exp (K / t)) (U.sup' hU Ω), fun X ω h hw => ⟨?_, ?_⟩⟩
  · have hlog : K / t ≤ Real.log ω := by
      rw [← Real.log_exp (K / t)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hw)
    exact (div_le_iff₀ (log_pos h)).mpr (by
      have he := (div_le_iff₀ ht).mp hlog
      simpa [mul_comm] using he)
  · intro s hs
    exact hΩ s hs X ω h ((Finset.le_sup' Ω (Finset.mem_univ s)).trans
      ((le_max_right _ _).trans hw))

private theorem cutoff_norm_le (p : Option ℝ) (n : ℕ) :
    ‖p.elim (1 : ℂ) (fun P => SquareRemovalSpec.cutoff P n)‖ ≤ 1 := by
  cases p with
  | none => simp
  | some P =>
    change ‖SquareRemovalSpec.cutoff P n‖ ≤ 1
    rw [SquareRemovalSpec.cutoff, norm_prod]
    have hp (m : ℕ) : ‖(1 : ℂ) - if m ^ 2 ∣ n then 1 else 0‖ ≤ 1 := by
      split <;> simp
    calc
      _ ≤ ∏ _m ∈ primesUpTo P, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun m _ => hp m)
      _ = _ := by simp

private theorem choose_cutoff
    (f : ArithmeticSequence) (hf : f = liouville ∨ f = moebius) {t : ℝ} (ht : 0 < t) :
    ∃ p : Option ℝ, ((f = liouville ∧ p = none) ∨
        (f = moebius ∧ ∃ P, p = some P ∧ 2 ≤ P)) ∧
      ∀ X ω, LogAdmissible X ω →
        ‖logAverage X ω (fun n => (‖f n -
          cutoffWeight p (fun _ => 1) n * liouville n‖ : ℂ))‖ ≤ t := by
  rcases hf with rfl | rfl
  · refine ⟨none, Or.inl ⟨rfl, rfl⟩, fun X ω _ => ?_⟩
    simpa [cutoffWeight, logAverage] using ht.le
  · obtain ⟨C, hC, hc⟩ := SquareRemoval.logAverage_cutoff_error_le 1 0 (by decide)
    let P := max 2 (C / t)
    have hP : 2 ≤ P := le_max_left _ _
    refine ⟨some P, Or.inr ⟨rfl, P, rfl, hP⟩, fun X ω h => ?_⟩
    have hbound : C / P ≤ t := by
      apply (div_le_iff₀ (by linarith : 0 < P)).2
      have hp := (div_le_iff₀ ht).mp (le_max_right (2 : ℝ) (C / t))
      simpa [mul_comm] using hp
    refine le_trans ?_ ((hc P X ω hP h).trans hbound)
    rw [mean_norm_eq h (g := fun n => ‖moebius n - cutoffWeight (some P) (fun _ => 1) n * liouville n‖)
      (fun _ _ => norm_nonneg _),
      mean_norm_eq h (g := fun n => ‖SquareRemovalSpec.cutoff P (1 * n + 0) -
        moebius (1 * n + 0) ^ 2‖) (fun _ _ => norm_nonneg _)]
    apply mean_mono h
    intro n hn
    have hpos := ((mem_logWindow X ω n).mp hn).1
    simp only [one_mul, add_zero, cutoffWeight, Option.elim_some]
    nth_rewrite 1 [Arith.moebius_eq_sq_mul_liouville n hpos]
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) (Arith.liouville_one_bounded n hpos)

private theorem cutoff_period
    (w : ArithmeticSequence) (hw : ∃ q : ℕ, 0 < q ∧ ∀ n, 0 < n → w (n + q) = w n)
    (p : Option ℝ) (hp : ∀ P, p = some P → 2 ≤ P) :
    ∃ q : ℕ, 0 < q ∧ ∀ n, 0 < n → cutoffWeight p w (n + q) = cutoffWeight p w n := by
  obtain ⟨q, hq, hw⟩ := hw
  cases p with
  | none => simpa [cutoffWeight] using ⟨q, hq, hw⟩
  | some P =>
    let r := ∏ m ∈ primesUpTo P, m ^ 2
    have hr : 0 < r := Finset.prod_pos fun m hm => pow_pos ((Finset.mem_filter.mp hm).2.pos) _
    have hp' : Function.Periodic (SquareRemovalSpec.cutoff P) (q * r) :=
      (SquareRemoval.cutoff_periodic P (hp P rfl)).nat_mul q
    refine ⟨q * r, Nat.mul_pos hq hr, fun n hn => ?_⟩
    change w (n + q * r) * SquareRemovalSpec.cutoff P (n + q * r) =
      w n * SquareRemovalSpec.cutoff P n
    rw [hp', mul_comm q r, add_period_mul hw _ _ hn]

private theorem number_antitone {Y : Type*} [MetricSpace Y] (T : Y → Y)
    {δ δ' : ℝ} (hδ : δ ≤ δ') (J : ℕ) :
    orbitBallCoverNumber T δ' J ≤ orbitBallCoverNumber T δ J := by
  unfold orbitBallCoverNumber
  apply le_iInf
  intro s
  apply le_iInf
  intro hs
  have hs' : (Set.univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall T J δ' x := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (hs hy) with ⟨x, hx, hxy⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, lt_of_lt_of_le hxy hδ⟩
  exact (iInf_le _ s).trans (iInf_le _ hs')

universe u

private theorem cover_choices {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hzero : HasZeroOrbitBallEntropy T)
    (F : Y → ℂ) (hF : Continuous F) (hbF : ∀ y, ‖F y‖ ≤ 1)
    (w : ArithmeticSequence) (hw : OneBounded w) (q : ℕ) (hq : 0 < q)
    (hp : ∀ n, 0 < n → w (n + q) = w n) {t : ℝ} (ht : 0 < t)
    (cover : OrbitBoundSpec.orbitCoverBoundStatement.{u}) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ y z, dist y z < δ → ‖F y - F z‖ ≤ t) ∧
      ∃ J : ℕ, 0 < J ∧ coverError T q δ J ≤ t ∧ signOrbitMean T F w q J ≤ t + t := by
  obtain ⟨δ₀, hδ₀, hb⟩ := cover T hT hzero F hF hbF w hw q hq hp t ht
  obtain ⟨δ₁, hδ₁, hc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF) t ht
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  refine ⟨δ, hδ, fun y z hyz => ?_, ?_⟩
  · simpa only [dist_eq_norm] using (hc (hyz.trans_le (min_le_right _ _))).le
  let a := (t / 8) ^ 2
  have ha : 0 < a := by positivity
  obtain ⟨L : ℕ, hL⟩ := exists_nat_gt (Real.log (4 * (q : ℝ)) / a)
  have he : ∀ᶠ J : ℕ in atTop, (orbitBallCoverNumber T δ (J + 1)).toENNReal ≤
      ENNReal.ofReal (Real.exp (a * (J + 1))) :=
    by simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_nat 1).eventually (hzero δ hδ a ha)
  obtain ⟨J, hJ, hJL, hg⟩ : ∃ J : ℕ, 1 ≤ J ∧ L ≤ J ∧
      (orbitBallCoverNumber T δ (J + 1)).toENNReal ≤
        ENNReal.ofReal (Real.exp (a * (J + 1))) := by
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop L, he] with i h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hJ' : 0 < J := hJ
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  let N := orbitBallCoverNumber T δ (J + 1)
  let N₀ := orbitBallCoverNumber T δ₀ (J + 1)
  have hN : N ≠ ⊤ := by
    intro h
    change N.toENNReal ≤ _ at hg
    rw [h, ENat.toENNReal_top] at hg
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hg)
  have hNg : (N.toNat : ℝ) ≤ Real.exp (a * (J + 1)) := by
    change N.toENNReal ≤ _ at hg
    rw [← ENat.natCast_toNat hN, ENat.toENNReal_coe] at hg
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  have hlog : Real.log (4 * (q : ℝ)) ≤ a * J := by
    have hh := (div_lt_iff₀ ha).mp hL
    have hLJ : (L : ℝ) ≤ J := by exact_mod_cast hJL
    exact hh.le.trans (by rw [mul_comm a]; exact mul_le_mul_of_nonneg_right hLJ ha.le)
  have hlogN : Real.log (4 * (q : ℝ) * (N.toNat : ℝ)) ≤ a * J + a * (J + 1) := by
    by_cases hN0 : N.toNat = 0
    · simp [hN0]
      positivity
    have hnp : (0 : ℝ) < (N.toNat : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    rw [Real.log_mul (by positivity) hnp.ne']
    exact add_le_add hlog ((Real.log_le_iff_le_exp hnp).mpr hNg)
  have hcov : coverError T q δ J ≤ t := by
    change 2 * Real.sqrt (2 * Real.log (4 * (q : ℝ) * (N.toNat : ℝ)) / J) ≤ t
    have hsq : 2 * Real.log (4 * (q : ℝ) * (N.toNat : ℝ)) / (J : ℝ) ≤ (t / 2) ^ 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (J : ℝ))).2
      have hsmall : a ≤ a * J := by simpa using mul_le_mul_of_nonneg_left hJr ha.le
      calc
        _ ≤ 6 * a * J := by nlinarith only [hlogN, hsmall]
        _ ≤ 16 * a * J := by gcongr; norm_num
        _ = _ := by dsimp [a]; ring
    have := (Real.sqrt_le_left (show 0 ≤ t / 2 by positivity)).mpr hsq
    linarith
  have hNN : N₀ ≤ N := number_antitone T (min_le_left _ _) (J + 1)
  have hnats : N₀.toNat ≤ N.toNat := by
    have h := (ENat.natCast_toNat_le_self N₀).trans hNN
    rw [← ENat.natCast_toNat hN] at h
    exact_mod_cast h
  have hmono : coverError T q δ₀ J ≤ coverError T q δ J := by
    unfold coverError
    gcongr 2 * Real.sqrt (2 * ?_ / (J : ℝ))
    change Real.log (4 * (q : ℝ) * (N₀.toNat : ℝ)) ≤
      Real.log (4 * (q : ℝ) * (N.toNat : ℝ))
    by_cases hz : N₀.toNat = 0
    · simp [hz]
      by_cases hzz : N.toNat = 0
      · simp [hzz]
      · apply Real.log_nonneg
        have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hn' : (1 : ℝ) ≤ (N.toNat : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzz
        nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hn')]
    · have hpos : (0 : ℝ) < (N₀.toNat : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      exact Real.log_le_log (by positivity) (by gcongr)
  exact ⟨J, hJ', hcov, (hb J hJ').trans (add_le_add_right (hmono.trans hcov) t)⟩

theorem parameterOrder_conditional (chowla : LogChowlaSpec.chowlaStatement)
    (cover : OrbitBoundSpec.orbitCoverBoundStatement.{u}) :
    OrderSpec.parameterOrderStatement.{u} := by
  intro Y _ _ _ T hT hzero F hF w hw f hf ε hε
  obtain ⟨A₀, hA₀⟩ := (isCompact_range hF.norm).bddAbove
  obtain ⟨B₀, _, hB₀⟩ := hw.1
  let A := max 1 A₀
  let B := max 1 B₀
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hpA : 0 < A := by linarith
  have hpB : 0 < B := by linarith
  have hbF (y : Y) : ‖F y‖ ≤ A := (hA₀ ⟨y, rfl⟩).trans (le_max_right _ _)
  have hbw (n : ℕ) (hn : 0 < n) : ‖w n‖ ≤ B := (hB₀ n hn).trans (le_max_right _ _)
  let W : ArithmeticSequence := fun n => w n / (B : ℂ)
  let G : Y → ℂ := fun y => F y / (A : ℂ)
  have hG : Continuous G := hF.div_const _
  have hbG (y : Y) : ‖G y‖ ≤ 1 := by
    simpa [G, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpA, div_le_one hpA]
      using hbF y
  have hbW : OneBounded W := by
    intro n hn
    simpa [W, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpB, div_le_one hpB]
      using hbw n hn
  refine ⟨A, B, hA, hB, hbF, hbw, ?_⟩
  let E := ε / (A * B)
  let t := E / 8
  have ht : 0 < t := by positivity
  obtain ⟨p, hp, hpError⟩ := choose_cutoff f hf ht
  have hp' (P : ℝ) (he : p = some P) : 2 ≤ P := by
    rcases hp with ⟨_, hp⟩ | ⟨_, P', hp, hP'⟩
    · rw [hp] at he
      cases he
    · have hPP : P' = P := Option.some.inj (hp.symm.trans he)
      exact hPP ▸ hP'
  obtain ⟨q, hq, hperiod⟩ := cutoff_period w hw.2 p hp'
  let v := cutoffWeight p W
  have hv : OneBounded v := by
    intro n hn
    rw [show v n = W n * p.elim 1 (fun P => SquareRemovalSpec.cutoff P n) from rfl,
      norm_mul]
    exact (mul_le_mul_of_nonneg_right (hbW n hn) (norm_nonneg _)).trans
      (by simpa only [one_mul] using cutoff_norm_le p n)
  have hvp (n : ℕ) (hn : 0 < n) : v (n + q) = v n := by
    have heq (m : ℕ) : v m = cutoffWeight p w m / (B : ℂ) := by
      simp only [v, cutoffWeight, W, div_eq_mul_inv]
      ring
    simp only [heq, hperiod n hn]
  obtain ⟨δ, hδ, hcont, J, hJ, hcov, hmean⟩ :=
    cover_choices T hT hzero G hG hbG v hv q hq hvp ht cover
  obtain ⟨K, hK, hfinite⟩ := orbit_bound_of_correlations T G hbG v hv q J hq hvp hJ
  let τ := t / (2 : ℝ) ^ J
  have hτ : 0 < τ := by positivity
  have hτeq : (2 : ℝ) ^ J * τ = t := by
    dsimp [τ]
    field_simp
  refine ⟨p, hp, hpError, q, hq, hperiod, t, δ, ht, le_rfl, hδ,
    hcont, J, hJ, hcov, K, τ, hK, hτ, hτeq, ?_, eventual_budget chowla J ht hτ⟩
  intro X ω h hEnd hCorr
  have hpoint (y : Y) : ‖logAverage X ω (fun n => w n * f n * F ((T^[n]) y))‖ ≤
      A * B * (5 * t) := by
    let g : ArithmeticSequence := fun n => W n * f n * G ((T^[n]) y)
    let k := orbitSequence T G v y
    have hdiff : ‖logAverage X ω g - logAverage X ω k‖ ≤ t := by
      rw [← log_sub]
      refine (mean_norm h _).trans ((mean_mono h (k := fun n => ‖f n -
        cutoffWeight p (fun _ => 1) n * liouville n‖) ?_).trans ?_)
      · intro n hn
        have hn' := ((mem_logWindow X ω n).mp hn).1
        have heq : g n - k n =
            (W n * G ((T^[n]) y)) * (f n - cutoffWeight p (fun _ => 1) n * liouville n) := by
          simp only [g, k, orbitSequence, v, cutoffWeight, one_mul]
          ring
        rw [heq, norm_mul, norm_mul]
        have hprod : ‖W n‖ * ‖G ((T^[n]) y)‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_right (hbW n hn') (norm_nonneg _)).trans
            (by simpa only [one_mul] using hbG ((T^[n]) y))
        exact mul_le_of_le_one_left (norm_nonneg _) hprod
      · rw [← mean_norm_eq h (g := fun n => ‖f n -
          cutoffWeight p (fun _ => 1) n * liouville n‖) (fun _ _ => norm_nonneg _)]
        exact hpError X ω h
    have hlarge : ‖logAverage X ω g‖ ≤ 5 * t := by
      have hb := hfinite X ω h τ hτ.le hCorr y
      change ‖logAverage X ω k‖ ≤ _ at hb
      have hsum := norm_add_le (logAverage X ω g - logAverage X ω k) (logAverage X ω k)
      rw [sub_add_cancel] at hsum
      change K / Real.log ω ≤ t at hEnd
      linarith only [hsum, hdiff, hb, hmean, hEnd, hτeq]
    have heq (n : ℕ) : w n * f n * F ((T^[n]) y) = ((A * B : ℝ) : ℂ) * g n := by
      have hnA : (A : ℂ) ≠ 0 := by exact_mod_cast hpA.ne'
      have hnB : (B : ℂ) ≠ 0 := by exact_mod_cast hpB.ne'
      simp only [g, W, G, Complex.ofReal_mul]
      field_simp
    simp_rw [heq]
    rw [log_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hlarge (by positivity)
  apply (ciSup_le hpoint).trans_lt
  have hAB : 0 < A * B := mul_pos hpA hpB
  have ht_eq : (A * B) * (5 * t) = 5 * ε / 8 := by
    dsimp [t, E]
    field_simp
  rw [ht_eq]
  linarith

end
end LocalUniformity.Order

universe v8_closure_37f55c7ad29bb625_u0
theorem _root_.«LocalUniformity».«Order».«parameterOrder» : _root_.«LocalUniformity».«OrderSpec».«parameterOrderStatement».{v8_closure_37f55c7ad29bb625_u0} :=
  @_root_.«LocalUniformity».«Order».«parameterOrder_conditional».{v8_closure_37f55c7ad29bb625_u0} (@_root_.«LocalUniformity».«LogChowla».«chowla») (@_root_.«LocalUniformity».«OrbitBound».«orbitCoverBound».{v8_closure_37f55c7ad29bb625_u0})
