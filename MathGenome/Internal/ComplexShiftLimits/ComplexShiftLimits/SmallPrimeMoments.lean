import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SmallPrimeMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set Finset
open scoped BigOperators Topology NNReal

namespace ComplexShiftLimits

noncomputable section

open SmallPrimeMomentsSpec

private theorem smallPrimes_prime {N δ p} (hp : p ∈ smallPrimes N δ) : p.Prime :=
  (mem_filter.mp (mem_filter.mp hp).1).2

private theorem norm_primeAngle_le (g : ShiftSpec.Phase) (p : ℕ) :
    |primeAngle g p| ≤ Real.pi :=
  abs_le.mpr (NoiseDataSpec.principalAngle (g p)).property

private theorem smallPrimes_card_le (N : ShiftSpec.Positive) (δ : ℝ) :
    ((smallPrimes N δ).card : ℝ) ≤ ((N : ℕ) : ℝ) ^ δ := by
  classical
  let X := ((N : ℕ) : ℝ) ^ δ
  have hsub : smallPrimes N δ ⊆ Icc 1 ⌊X⌋₊ := by
    intro p hp
    have hpp := smallPrimes_prime hp
    have hpN : p ≤ (N : ℕ) :=
      Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
    have hN' : 1 < ((N : ℕ) : ℝ) := by exact_mod_cast hpp.one_lt.trans_le hpN
    have hlog : Real.log p ≤ δ * Real.log (N : ℕ) :=
      (div_le_iff₀ (Real.log_pos hN')).mp (mem_filter.mp hp).2
    have hpc : (p : ℝ) ≤ X := by
      rw [show X = Real.exp (Real.log (N : ℕ) * δ) from
        Real.rpow_def_of_pos (by positivity) _, ← Real.exp_log (by exact_mod_cast hpp.pos : (0 : ℝ) < p)]
      apply Real.exp_le_exp.mpr
      simpa [mul_comm] using hlog
    exact mem_Icc.mpr ⟨hpp.pos, (Nat.le_floor_iff (by positivity)).mpr hpc⟩
  have hc : (smallPrimes N δ).card ≤ ⌊X⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity : 0 ≤ X))

private theorem bernoulli_product {F : Type*} [Field F] (s : Finset ℕ)
    (f : s → Bool → F) :
    bernoulliAverage s (fun b => ∏ p : s, f p (b p)) =
      ∏ p : s, ((p.val : F)⁻¹ * f p true + (1 - (p.val : F)⁻¹) * f p false) := by
  classical
  simp only [bernoulliAverage, ← Finset.prod_mul_distrib]
  let w (p : s) (b : Bool) := (if b then (p.val : F)⁻¹ else 1 - (p.val : F)⁻¹) * f p b
  change (∑ b : s → Bool, ∏ p : s, w p (b p)) = _
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset (univ : Finset Bool) w]
  apply Finset.prod_congr rfl
  intro p _
  rw [Fintype.sum_bool]
  simp [w]

private theorem prod_indicators {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    (∏ i ∈ s, (if P i then 1 else 0 : ℝ)) = if ∀ i ∈ s, P i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => ite_eq_left (h i hi)
  · push Not at h
    obtain ⟨i, hi, hPi⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hPi)

private theorem inclusionProbability (s : Finset ℕ) (t : Finset s) :
    bernoulliAverage s (fun b => if ∀ p ∈ t, b p = true then (1 : ℝ) else 0) =
      (↑(∏ p ∈ t, p.val) : ℝ)⁻¹ := by
  classical
  have h (b : s → Bool) :
      (if ∀ p ∈ t, b p = true then (1 : ℝ) else 0) =
        ∏ p : s, (if p ∈ t → b p = true then 1 else 0) := by
    rw [prod_indicators]
    simp
  rw [show (fun b : s → Bool => if ∀ p ∈ t, b p = true then (1 : ℝ) else 0) = _ from funext h]
  rw [bernoulli_product s (fun p b => if p ∈ t → b = true then 1 else 0)]
  have hfac (p : s) :
      (p.val : ℝ)⁻¹ * (if p ∈ t → true = true then 1 else 0) +
        (1 - (p.val : ℝ)⁻¹) * (if p ∈ t → false = true then 1 else 0) =
      if p ∈ t then (p.val : ℝ)⁻¹ else 1 := by
    by_cases hp : p ∈ t <;> simp [hp]
  trans ∏ p : s, if p ∈ t then (p.val : ℝ)⁻¹ else 1
  · exact Finset.prod_congr rfl fun p _ => hfac p
  · rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [Nat.cast_prod, Finset.prod_inv_distrib]

private theorem floorError (M q : ℕ) (hM : 0 < M) (hq : 0 < q) :
    |((M / q : ℕ) : ℝ) / M - (q : ℝ)⁻¹| ≤ (M : ℝ)⁻¹ := by
  have hc : (0 : ℝ) < M := by exact_mod_cast hM
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (q : ℝ)⁻¹ = ((M : ℝ) / q) / M := by field_simp
  rw [he, ← sub_div, abs_div, abs_of_pos hc, inv_eq_one_div, div_le_div_iff_of_pos_right hc]
  have hf : ⌊(M : ℝ) / q⌋₊ = M / q := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [← hf]
  have hnon : 0 ≤ (M : ℝ) / q := by positivity
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((M : ℝ) / q)],
    by linarith [Nat.floor_le hnon]⟩

private theorem tupleJointError {ι : Type*} [DecidableEq ι]
    (M : ShiftSpec.Positive) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (u : ι → s) (t : Finset ι) :
    |(∑ n ∈ range (M : ℕ), if ∀ i ∈ t, (u i).val ∣ n + 1 then (1 : ℝ) else 0) / (M : ℕ) -
      bernoulliAverage s (fun b => if ∀ i ∈ t, b (u i) = true then 1 else 0)| ≤
      ((M : ℕ) : ℝ)⁻¹ := by
  classical
  let v := t.image u
  let q := ∏ p ∈ v, p.val
  have hq : 0 < q := Finset.prod_pos fun p _ => (hs p p.property).pos
  have hdvd (n : ℕ) : (∀ i ∈ t, (u i).val ∣ n + 1) ↔ q ∣ n + 1 := by
    have hi : (∀ i ∈ t, (u i).val ∣ n + 1) ↔ (∀ p ∈ v, p.val ∣ n + 1) := by
      simp [v]
    rw [hi]
    constructor
    · intro h
      change (∏ p ∈ v, p.val) ∣ n + 1
      clear hq q hi
      clear_value v
      induction v using Finset.induction_on with
      | empty => simp
      | insert p v hp ih =>
        rw [Finset.prod_insert hp]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · exact Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes (hs p p.property) (hs r r.property)).mpr
              (fun e => hp (Subtype.ext e ▸ hr))
        · exact h p (mem_insert_self _ _)
        · exact ih fun r hr => h r (mem_insert_of_mem hr)
    · exact fun h p hp => (Finset.dvd_prod_of_mem Subtype.val hp).trans h
  have hb (b : s → Bool) : (∀ i ∈ t, b (u i) = true) ↔ ∀ p ∈ v, b p = true := by
    simp [v]
  simp_rw [hdvd, hb]
  rw [Finset.sum_boole, Nat.card_multiples, inclusionProbability]
  exact floorError M q M.property hq

private def weightedAverage {A : Type*} (s : Finset A) (w : A → ℝ) :
    (A → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a ∈ s, w a • LinearMap.proj a

private theorem weightedAverage_apply {A : Type*} (s : Finset A) (w f : A → ℝ) :
    weightedAverage s w f = ∑ a ∈ s, w a * f a := by
  simp [weightedAverage, LinearMap.sum_apply]

private def prefixAverage (M : ShiftSpec.Positive) : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
  weightedAverage (range (M : ℕ)) (fun _ => ((M : ℕ) : ℝ)⁻¹)

private theorem prefixAverage_apply (M : ShiftSpec.Positive) (f : ℕ → ℝ) :
    prefixAverage M f = (∑ a ∈ range (M : ℕ), f a) / (M : ℕ) := by
  rw [prefixAverage, weightedAverage_apply, ← mul_sum, div_eq_mul_inv, mul_comm]

private def independentAverage (s : Finset ℕ) : ((s → Bool) → ℝ) →ₗ[ℝ] ℝ :=
  weightedAverage univ (fun b => ∏ p : s, if b p then (p.val : ℝ)⁻¹ else 1 - (p.val : ℝ)⁻¹)

private theorem independentAverage_apply (s : Finset ℕ) (f : (s → Bool) → ℝ) :
    independentAverage s f = bernoulliAverage s f :=
  weightedAverage_apply _ _ _

private theorem centredTuple_expansion {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (A → ℝ) →ₗ[ℝ] ℝ) (P : ι → A → Prop) [∀ i a, Decidable (P i a)]
    (c d : ι → ℝ) :
    L (fun a => ∏ i, c i * ((if P i a then 1 else 0) - d i)) =
      (∏ i, c i) * ∑ t ∈ (univ : Finset ι).powerset,
        (∏ i ∈ univ \ t, -d i) * L (fun a => if ∀ i ∈ t, P i a then 1 else 0) := by
  classical
  have hfun : (fun a => ∏ i, c i * ((if P i a then 1 else 0) - d i)) =
      (∏ i, c i) • ∑ t ∈ (univ : Finset ι).powerset,
        (∏ i ∈ univ \ t, -d i) • (fun a => if ∀ i ∈ t, P i a then 1 else 0) := by
    funext a
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.prod_mul_distrib, sub_eq_add_neg]
    rw [Finset.prod_add]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [prod_indicators, mul_comm]
    split_ifs <;> rfl
  rw [hfun, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem centredTupleError {ι : Type*} [Fintype ι]
    (M : ShiftSpec.Positive) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (u : ι → s) (g : ShiftSpec.Phase) :
    |prefixAverage M (fun n =>
      ∏ i, primeAngle g (u i) * ((if (u i).val ∣ n + 1 then 1 else 0) - ((u i).val : ℝ)⁻¹)) -
    independentAverage s (fun b =>
      ∏ i, primeAngle g (u i) * ((if b (u i) then 1 else 0) - ((u i).val : ℝ)⁻¹))| ≤
      Real.pi ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι / (M : ℕ) := by
  classical
  simp_rw [centredTuple_expansion, ← mul_sub, ← sum_sub_distrib, abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
  rw [mul_div_assoc]
  apply mul_le_mul
  · rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _i : ι, Real.pi :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg (primeAngle g (u i)))
          (fun i _ => norm_primeAngle_le g (u i))
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · calc
      _ ≤ ∑ _t ∈ (univ : Finset ι).powerset, ((M : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro t _
        rw [← mul_sub, abs_mul]
        have hb : |∏ i ∈ univ \ t, -((u i).val : ℝ)⁻¹| ≤ 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
            have hp : 0 < ((u i).val : ℝ) := by
              exact_mod_cast (hs (u i) (u i).property).pos
            rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_le_one₀ hp]
            exact_mod_cast (hs (u i) (u i).property).one_lt.le
        have hj := tupleJointError M s hs u t
        rw [← prefixAverage_apply, ← independentAverage_apply] at hj
        convert (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans
          (mul_le_of_le_one_left (by positivity) hb) using 1
        congr 4 <;> funext a <;> split_ifs <;> rfl
      _ = (2 : ℝ) ^ Fintype.card ι / (M : ℕ) := by
        simp [div_eq_mul_inv]
  · positivity
  · positivity

theorem smallPrimeMomentComparison : SmallPrimeMomentsSpec.momentComparison := by
  classical
  intro k
  refine ⟨Real.pi ^ k * 2 ^ k, by positivity, ?_⟩
  intro N M g δ α hα hM hMN
  let s := smallPrimes N δ
  let c (p : s) : ℝ := primeAngle g p
  let d (p : s) : ℝ := (p.val : ℝ)⁻¹
  have hE : empiricalMoment N M g δ k =
      prefixAverage M (fun n => (∑ p : s, c p *
        ((if p.val ∣ n + 1 then 1 else 0) - d p)) ^ k) := by
    rw [prefixAverage_apply, empiricalMoment]
    apply congrArg (fun x : ℝ => x / ((M : ℕ) : ℝ))
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    exact (Finset.sum_coe_sort s
      (fun p => primeAngle g p * ((if p ∣ n + 1 then 1 else 0) - (p : ℝ)⁻¹))).symm
  have hI : independentMoment N g δ k =
      independentAverage s (fun b => (∑ p : s, c p *
        ((if b p then 1 else 0) - d p)) ^ k) := by
    rw [independentAverage_apply]
    rfl
  rw [hE, hI]
  have hexpand {X : Type} (L : (X → ℝ) →ₗ[ℝ] ℝ) (f : s → X → ℝ) :
      L (fun a => (∑ p : s, f p a) ^ k) = ∑ u : Fin k → s, L (fun a => ∏ i, f (u i) a) := by
    rw [← map_sum]
    congr 1
    funext a
    simp only [Finset.sum_apply, Finset.sum_pow', Fintype.piFinset_univ]
  let f (p : s) (n : ℕ) := c p * ((if p.val ∣ n + 1 then 1 else 0) - d p)
  let h (p : s) (b : s → Bool) := c p * ((if b p then 1 else 0) - d p)
  change |prefixAverage M (fun n => (∑ p : s, f p n) ^ k) -
      independentAverage s (fun b => (∑ p : s, h p b) ^ k)| ≤ _
  have hEf : prefixAverage M (fun n => (∑ p : s, f p n) ^ k) =
      ∑ u : Fin k → s, prefixAverage M (fun n => ∏ i, f (u i) n) :=
    hexpand (prefixAverage M) f
  have hIh : independentAverage s (fun b => (∑ p : s, h p b) ^ k) =
      ∑ u : Fin k → s, independentAverage s (fun b => ∏ i, h (u i) b) :=
    hexpand (independentAverage s) h
  rw [hEf, hIh, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _u : Fin k → s, Real.pi ^ k * (2 : ℝ) ^ k / (M : ℕ) := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [f, h, c, d, Fintype.card_fin] using
        centredTupleError M s (fun _ => smallPrimes_prime) u g
    _ = (Real.pi ^ k * (2 : ℝ) ^ k) * (s.card : ℝ) ^ k / (M : ℕ) := by
      simp [Fintype.card_coe, mul_div_assoc, mul_comm]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm (k : ℝ) δ, Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (smallPrimes_card_le N δ) k


private theorem independentExponentialMoment_prod (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (z : ℂ) :
    independentExponentialMoment N g δ z =
      ∏ p ∈ smallPrimes N δ,
        Complex.exp (-(z * (primeAngle g p : ℂ) / p)) * (1 + bernoulliIncrement g p z) := by
  classical
  let s := smallPrimes N δ
  let f (p : s) (b : Bool) : ℂ := Complex.exp
    (z * ((primeAngle g p * ((if b then 1 else 0) - (p.val : ℝ)⁻¹) : ℝ) : ℂ))
  have h (b : s → Bool) :
      Complex.exp (z * (independentSum g s b : ℂ)) = ∏ p : s, f p (b p) := by
    rw [independentSum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  change bernoulliAverage s (fun b => Complex.exp (z * (independentSum g s b : ℂ))) = _
  simp_rw [h]
  rw [bernoulli_product s f]
  change _ = ∏ p ∈ s, Complex.exp (-(z * (primeAngle g p : ℂ) / p)) *
    (1 + bernoulliIncrement g p z)
  rw [← Finset.prod_coe_sort s
    (fun p : ℕ => Complex.exp (-(z * (primeAngle g p : ℂ) / p)) *
      (1 + bernoulliIncrement g p z))]
  apply Finset.prod_congr rfl
  intro p _
  let w : ℂ := z * (primeAngle g p : ℂ)
  have ht : f p true = Complex.exp (-(w / p.val)) * Complex.exp w := by
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [w, ite_true, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have hf : f p false = Complex.exp (-(w / p.val)) := by
    apply congrArg Complex.exp
    simp only [w, Bool.false_eq_true, ite_false, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_zero, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  rw [ht, hf]
  simp only [w, bernoulliIncrement]
  ring

private theorem exp_independentLog (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (δ : ℝ)
    (z : ℂ) (hz : ∀ p ∈ smallPrimes N δ, ‖bernoulliIncrement g p z‖ ≤ 1 / 2) :
    Complex.exp (independentLog N g δ z) = independentExponentialMoment N g δ z := by
  rw [independentExponentialMoment_prod, independentLog, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  rw [sub_eq_neg_add, Complex.exp_add, Complex.exp_log]
  intro h
  have he : bernoulliIncrement g p z = -1 := by linear_combination h
  have := hz p hp
  rw [he, norm_neg, norm_one] at this
  norm_num at this

private theorem norm_bernoulliIncrement_le (g : ShiftSpec.Phase) (p : ℕ) {R : ℝ}
    (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖bernoulliIncrement g p z‖ ≤
      (Real.exp (R * Real.pi) * R) * |primeAngle g p| / (p : ℝ) := by
  let w := z * (primeAngle g p : ℂ)
  have hw : ‖w‖ ≤ R * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz (norm_primeAngle_le g p) (abs_nonneg _) hR
  have he : ‖Complex.exp w - 1‖ ≤ Real.exp (R * Real.pi) * ‖w‖ := by
    simpa using (Convex.norm_image_sub_le_of_norm_deriv_le
      (f := Complex.exp) (s := Metric.closedBall 0 (R * Real.pi))
      (fun x _ => Complex.differentiable_exp x)
      (fun x hx => by
        rw [Complex.deriv_exp]
        exact (Complex.norm_exp_le_exp_norm x).trans
          (Real.exp_le_exp.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)))
      (convex_closedBall _ _) (show (0 : ℂ) ∈ Metric.closedBall 0 (R * Real.pi) from
        Metric.mem_closedBall_self (mul_nonneg hR Real.pi_pos.le))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
  rw [bernoulliIncrement, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine he.trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  gcongr

private theorem primeAngle_tendsto_zero {g : ℕ → ShiftSpec.Phase} {p : ℕ}
    (h : Tendsto (fun j => g j p) atTop (𝓝 1)) :
    Tendsto (fun j => primeAngle (g j) p) atTop (𝓝 0) := by
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  have h' : Tendsto (fun j => (g j p : ℂ)) atTop (𝓝 1) := by
    exact hc.continuousAt.tendsto.comp h
  have h'' := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp
    h'
  simpa [Function.comp_def, primeAngle, NoiseDataSpec.principalAngle] using h''

private theorem squaredAngleError_tendsto (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (δ : ℕ → ℝ) (hg : ∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) :
    Tendsto (fun j => ∑ p ∈ smallPrimes (N j) (δ j),
      primeAngle (g j) p ^ 2 / (p : ℝ) ^ 2) atTop (𝓝 0) := by
  classical
  let f (j p : ℕ) : ℝ := if p ∈ smallPrimes (N j) (δ j) then
    primeAngle (g j) p ^ 2 / (p : ℝ) ^ 2 else 0
  have hb : ∀ j p, ‖f j p‖ ≤ Real.pi ^ 2 / (p : ℝ) ^ 2 := by
    intro j p
    dsimp [f]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_primeAngle_le (g j) p) 2
    · simpa using (show 0 ≤ Real.pi ^ 2 / (p : ℝ) ^ 2 by positivity)
  have hp (p : ℕ) : Tendsto (fun j => f j p) atTop (𝓝 0) := by
    by_cases hpp : p.Prime
    · have ht := ((primeAngle_tendsto_zero (hg p hpp)).pow 2).div_const ((p : ℝ) ^ 2)
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
      · intro j
        dsimp [f]
        split_ifs <;> positivity
      · intro j
        dsimp [f]
        split_ifs <;> first | exact le_rfl | positivity
    · have hf : ∀ j, p ∉ smallPrimes (N j) (δ j) := fun _ hp => hpp (smallPrimes_prime hp)
      simp [f, hf]
  have hs : Summable (fun p : ℕ => Real.pi ^ 2 / (p : ℝ) ^ 2) := by
    simp_rw [div_eq_mul_inv]
    exact ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left _)
  have ht := tendsto_tsum_of_dominated_convergence hs hp (Eventually.of_forall hb)
  have hsum (j : ℕ) : ∑' p, f j p = ∑ p ∈ smallPrimes (N j) (δ j),
      primeAngle (g j) p ^ 2 / (p : ℝ) ^ 2 := by
    rw [tsum_eq_sum (s := smallPrimes (N j) (δ j)) (fun p hp => by simp [f, hp])]
    exact Finset.sum_congr rfl fun p hp => by simp [f, hp]
  simpa only [hsum, tsum_zero] using ht

open private exponentialTail exponentialTail_entire jumpIntegrand_eq_tail
  continuousJumpExponent jumpExponent_atom jumpExponent_finsetSum from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw

private theorem continuous_uncurry_jumpIntegrand :
    Continuous (fun x : ℂ × Angle => jumpIntegrand x.1 x.2) := by
  simp_rw [jumpIntegrand_eq_tail]
  exact (continuous_fst.pow 2).mul
    (exponentialTail_entire.continuous.comp (by fun_prop))

private theorem continuous_uncurry_jumpExponent :
    Continuous (fun x : JumpMeasure × ℂ => jumpExponent x.1 x.2) := by
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [continuous_iff_continuousAt]
  rintro ⟨B, z⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let K := (B.mass : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let η := ε / (2 * K)
  have hη : 0 < η := by dsimp [η]; positivity
  have hnear : ∀ᶠ w in 𝓝 z, ∀ θ : Angle,
      ‖jumpIntegrand w θ - jumpIntegrand z θ‖ < η := by
    have hh := (isCompact_univ (X := Angle)).eventually_forall_of_forall_eventually
      (x₀ := z) (P := fun w θ => ‖jumpIntegrand w θ - jumpIntegrand z θ‖ < η)
      (fun θ _ => by
        have hc : Continuous (fun x : ℂ × Angle =>
            ‖jumpIntegrand x.1 x.2 - jumpIntegrand z x.2‖) :=
          (continuous_uncurry_jumpIntegrand.sub ((continuousJumpIntegrand z).comp continuous_snd)).norm
        exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hη)))
    simpa using hh
  have hmass : ∀ᶠ C in 𝓝 B, (C.mass : ℝ) < K :=
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  have hweak : ∀ᶠ C in 𝓝 B, ‖jumpExponent C z - jumpExponent B z‖ < ε / 2 :=
    (Metric.tendsto_nhds.mp (continuousJumpExponent z).continuousAt.tendsto _
      (by positivity : 0 < ε / 2)).mono (fun _ => by simp [dist_eq_norm])
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hnear,
    continuous_fst.continuousAt.tendsto.eventually hmass,
    continuous_fst.continuousAt.tendsto.eventually hweak] with x hx hxm hxw
  have hi (w : ℂ) : Integrable (jumpIntegrand w) (x.1 : Measure Angle) :=
    (continuousJumpIntegrand w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff : ‖jumpExponent x.1 x.2 - jumpExponent x.1 z‖ ≤ η * K := by
    change ‖(∫ θ, jumpIntegrand x.2 θ ∂(x.1 : Measure Angle)) -
      ∫ θ, jumpIntegrand z θ ∂(x.1 : Measure Angle)‖ ≤ _
    rw [← integral_sub (hi _) (hi _)]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun θ => (hx θ).le)).trans ?_
    rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    exact mul_le_mul_of_nonneg_left hxm.le hη.le
  have he : η * K = ε / 2 := by dsimp [η]; field_simp
  rw [he] at hdiff
  have ht := dist_triangle (jumpExponent x.1 x.2) (jumpExponent x.1 z) (jumpExponent B z)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
  rw [dist_eq_norm]
  linarith

theorem jumpExponent_tendstoUniformlyOn {B : JumpMeasure} {B' : ℕ → JumpMeasure}
    (hB : Tendsto B' atTop (𝓝 B)) {D : Set ℂ} (hD : IsCompact D) :
    TendstoUniformlyOn (fun j => jumpExponent (B' j)) (jumpExponent B) atTop D := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hB.eventually (p := fun C => ∀ z ∈ D, dist (jumpExponent B z) (jumpExponent C z) < ε) ?_
  apply hD.eventually_forall_of_forall_eventually
  intro z _
  have hc : Continuous (fun x : JumpMeasure × ℂ =>
      dist (jumpExponent B x.2) (jumpExponent x.1 x.2)) :=
    ((jumpExponentEntire B).continuous.comp continuous_snd).dist continuous_uncurry_jumpExponent
  exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))

private theorem jumpExponent_smallPrimeEnergy (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (z : ℂ) :
    jumpExponent (smallPrimeEnergy N g δ) z =
      ∑ p ∈ smallPrimes N δ, (bernoulliIncrement g p z - z * (primeAngle g p : ℂ) / p) := by
  rw [smallPrimeEnergy, jumpExponent_finsetSum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [jumpExponent_atom, Real.coe_toNNReal _ (by positivity)]
  let a := primeAngle g p
  change (a ^ 2 / (p : ℝ)) •
    (if a = 0 then z ^ 2 / 2 else
      (Complex.exp (z * (a : ℂ)) - 1 - z * (a : ℂ)) / (a : ℂ) ^ 2) =
    (Complex.exp (z * (a : ℂ)) - 1) / p - z * (a : ℂ) / p
  by_cases ha : a = 0
  · simp [ha]
  · have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (smallPrimes_prime hp).ne_zero
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    rw [ite_eq_right ha, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    field_simp

private theorem logDifference_le (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (z : ℂ) (C : ℝ)
    (hsmall : ∀ p ∈ smallPrimes N δ, ‖bernoulliIncrement g p z‖ ≤ 1 / 2)
    (hbound : ∀ p ∈ smallPrimes N δ,
      ‖bernoulliIncrement g p z‖ ≤ C * |primeAngle g p| / (p : ℝ)) :
    ‖independentLog N g δ z - jumpExponent (smallPrimeEnergy N g δ) z‖ ≤
      C ^ 2 * ∑ p ∈ smallPrimes N δ, primeAngle g p ^ 2 / (p : ℝ) ^ 2 := by
  rw [independentLog, jumpExponent_smallPrimeEnergy, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [sub_sub_sub_cancel_right]
  let w := bernoulliIncrement g p z
  have hw : ‖w‖ ≤ 1 / 2 := hsmall p hp
  have hh := Complex.norm_log_one_add_sub_self_le (show ‖w‖ < 1 from hw.trans_lt (by norm_num))
  have hh' : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  refine hh.trans ?_
  calc
    ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg ‖w‖)]
    _ ≤ _ := by
      simpa [div_pow, mul_pow, sq_abs, mul_div_assoc] using
        pow_le_pow_left₀ (norm_nonneg w) (hbound p hp) 2

theorem smallPrimeIndependentMomentLimit : SmallPrimeMomentsSpec.independentMomentLimit := by
  intro N g δ B hN hg henergy hanti hδ hδlim hB R hR
  dsimp only
  let C := Real.exp (R * Real.pi) * R
  let A (j : ℕ) := ∑ p ∈ smallPrimes (N j) (δ j), primeAngle (g j) p ^ 2 / (p : ℝ) ^ 2
  have hA : Tendsto (fun j => C ^ 2 * A j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (squaredAngleError_tendsto N g δ hg).const_mul (C ^ 2)
  have hfac : ∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ∀ p ∈ smallPrimes (N j) (δ j), ‖bernoulliIncrement (g j) p z‖ ≤ 1 / 2 := by
    filter_upwards [hA.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with j hj z hz p hp
    have hb := norm_bernoulliIncrement_le (g j) p hR (by simpa [dist_eq_norm] using hz)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [div_pow, mul_pow, sq_abs, mul_div_assoc] at hsq
    have hle : primeAngle (g j) p ^ 2 / (p : ℝ) ^ 2 ≤ A j :=
      Finset.single_le_sum (f := fun q => primeAngle (g j) q ^ 2 / (q : ℝ) ^ 2)
        (fun q _ => by positivity) hp
    have : ‖bernoulliIncrement (g j) p z‖ ^ 2 < 1 / 4 :=
      (hsq.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg C))).trans_lt hj
    nlinarith
  have herror : ∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖independentLog (N j) (g j) (δ j) z -
        jumpExponent (smallPrimeEnergy (N j) (g j) (δ j)) z‖ ≤ C ^ 2 * A j := by
    filter_upwards [hfac] with j hj z hz
    exact logDifference_le _ _ _ _ C (hj z hz) fun p _ =>
      norm_bernoulliIncrement_le (g j) p hR (by simpa [dist_eq_norm] using hz)
  have hD := isCompact_closedBall (0 : ℂ) R
  have hleading := jumpExponent_tendstoUniformlyOn hB hD
  have hL : TendstoUniformlyOn (fun j => independentLog (N j) (g j) (δ j))
      (jumpExponent B) atTop (Metric.closedBall 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hleading ⊢
    intro ε hε
    filter_upwards [hleading (ε / 2) (by positivity), herror,
      hA.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with j hj he ha z hz
    have ht := dist_triangle (jumpExponent B z)
      (jumpExponent (smallPrimeEnergy (N j) (g j) (δ j)) z)
      (independentLog (N j) (g j) (δ j) z)
    have hh := (he z hz).trans_lt ha
    have hh' : dist (jumpExponent (smallPrimeEnergy (N j) (g j) (δ j)) z)
        (independentLog (N j) (g j) (δ j) z) < ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      exact hh
    linarith [hj z hz]
  refine ⟨⟨C ^ 2, sq_nonneg C, ?_⟩, hL, ?_⟩
  · filter_upwards [hfac, herror] with j hj he z hz
    exact ⟨hj z hz, exp_independentLog _ _ _ _ (hj z hz), he z hz⟩
  · have hc : Continuous (fun x : ℂ => (jumpExponent B x).re) :=
      Complex.continuous_re.comp (jumpExponentEntire B).continuous
    refine (hL.comp_cexp (hD.image hc).bddAbove).congr ?_
    exact hfac.mono fun j hj z hz => exp_independentLog _ _ _ _ (hj z hz)

end

end ComplexShiftLimits
