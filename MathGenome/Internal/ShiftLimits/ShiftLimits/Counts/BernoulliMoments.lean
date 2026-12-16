import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.BernoulliMoments
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand

open Filter Finset PowerSeries
open scoped Topology

namespace ShiftLimits
namespace BernoulliMoments

noncomputable section

private abbrev Series := PowerSeries ℝ

private def exponential (a : ℝ) : Series := rescale a (PowerSeries.exp ℝ)

private lemma coeff_exponential (a : ℝ) (n : ℕ) :
    coeff n (exponential a) = a ^ n / (n.factorial : ℝ) := by
  simp [exponential, div_eq_mul_inv]

@[simp] private lemma constant_exponential (a : ℝ) : constantCoeff (exponential a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_exponential]
  simp

private lemma exponential_zero : exponential 0 = 1 := by simp [exponential]

private lemma exponential_add (a b : ℝ) :
    exponential a * exponential b = exponential (a + b) :=
  exp_mul_exp_eq_exp_add a b

private lemma prod_exponential (P : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ P, exponential (f p)) = exponential (∑ p ∈ P, f p) := by
  induction P using Finset.induction_on with
  | empty => simp [exponential_zero]
  | insert p P hp ih => rw [prod_insert hp, sum_insert hp, ih, exponential_add]

private def bernoulliSeries (q c : ℝ) : Series :=
  C q * exponential (c * (1 - q)) + C (1 - q) * exponential (c * (0 - q))

@[simp] private lemma bernoulli_constant (q c : ℝ) :
    constantCoeff (bernoulliSeries q c) = 1 := by simp [bernoulliSeries]

private def rowSeries (P : Finset ℕ) (c : ℕ → ℝ) : Series :=
  ∏ p ∈ P, bernoulliSeries (1 / (p : ℝ)) (c p)

@[simp] private lemma row_constant (P : Finset ℕ) (c : ℕ → ℝ) :
    constantCoeff (rowSeries P c) = 1 := by simp [rowSeries]

private lemma row_coeff (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    coeff k (rowSeries P c) = BernoulliMomentsSpec.moment P c k / (k.factorial : ℝ) := by
  simp only [rowSeries, bernoulliSeries, BernoulliMomentsSpec.moment]
  rw [Finset.prod_add, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A hA
  have hAP := Finset.mem_powerset.mp hA
  simp only [Finset.prod_mul_distrib, ← map_prod, prod_exponential]
  rw [mul_mul_mul_comm, exponential_add, ← map_mul, coeff_C_mul, coeff_exponential]
  rw [← Finset.sum_sdiff hAP (f := fun p =>
    c p * ((if p ∈ A then 1 else 0) - (1 : ℝ) / p)), add_comm]
  have h₁ : (∑ p ∈ A, c p * ((if p ∈ A then 1 else 0) - (1 : ℝ) / p)) =
      ∑ p ∈ A, c p * (1 - (1 : ℝ) / p) :=
    sum_congr rfl fun p hp => by rw [ite_eq_left hp]
  have h₀ : (∑ p ∈ P \ A, c p * ((if p ∈ A then 1 else 0) - (1 : ℝ) / p)) =
      ∑ p ∈ P \ A, c p * (0 - (1 : ℝ) / p) :=
    sum_congr rfl fun p hp => by rw [ite_eq_right (mem_sdiff.mp hp).2]
  rw [h₁, h₀]
  ring

private def logDerivative (f : Series) : Series := d⁄dX f * f⁻¹

private lemma derivative_eq_mul (f : Series) (hf : constantCoeff f = 1) :
    d⁄dX f = f * logDerivative f := by
  have h := f.mul_inv_cancel (hf.symm ▸ one_ne_zero)
  calc
    d⁄dX f = d⁄dX f * (f * f⁻¹) := by rw [h, mul_one]
    _ = _ := by unfold logDerivative; ring

private lemma logDerivative_mul (f g : Series) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) :
    logDerivative (f * g) = logDerivative f + logDerivative g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have h := (f * g).mul_inv_cancel (hfg.symm ▸ one_ne_zero)
  have heq : d⁄dX (f * g) = (f * g) * (logDerivative f + logDerivative g) := by
    rw [Derivation.leibniz, derivative_eq_mul f hf, derivative_eq_mul g hg, smul_eq_mul,
      smul_eq_mul]
    ring
  unfold logDerivative at ⊢
  rw [heq]
  change (f * g) * (logDerivative f + logDerivative g) * (f * g)⁻¹ = _
  rw [mul_comm (f * g), mul_assoc, h, mul_one]
  rfl

private lemma row_logDerivative (P : Finset ℕ) (c : ℕ → ℝ) :
    logDerivative (rowSeries P c) =
      ∑ p ∈ P, logDerivative (bernoulliSeries (1 / (p : ℝ)) (c p)) := by
  induction P using Finset.induction_on with
  | empty => simp [rowSeries, logDerivative]
  | insert p P hp ih =>
    have h : rowSeries (insert p P) c = bernoulliSeries (1 / (p : ℝ)) (c p) * rowSeries P c :=
      prod_insert hp
    rw [h, logDerivative_mul _ _ (bernoulli_constant ..) (row_constant ..), sum_insert hp, ih]

private lemma coeff_bernoulli (q c : ℝ) (n : ℕ) :
    coeff n (bernoulliSeries q c) =
      q * ((c * (1 - q)) ^ n / (n.factorial : ℝ)) +
      (1 - q) * ((c * (0 - q)) ^ n / (n.factorial : ℝ)) := by
  simp only [bernoulliSeries, map_add, coeff_C_mul, coeff_exponential]

private lemma bernoulli_first (q c : ℝ) : coeff 1 (bernoulliSeries q c) = 0 := by
  rw [coeff_bernoulli]
  simp
  ring

private lemma bernoulli_second (q c : ℝ) :
    coeff 2 (bernoulliSeries q c) * 2 = c ^ 2 * q * (1 - q) := by
  rw [coeff_bernoulli]
  norm_num [Nat.factorial]
  ring

private lemma coeff_derivative_eq_sum (f : Series) (hf : constantCoeff f = 1) (n : ℕ) :
    coeff n (d⁄dX f) =
      (∑ i ∈ range n, coeff i (logDerivative f) * coeff (n - i) f) +
        coeff n (logDerivative f) := by
  rw [derivative_eq_mul f hf, mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  simp [coeff_zero_eq_constantCoeff_apply, hf]

private lemma logDerivative_zero (q c : ℝ) :
    coeff 0 (logDerivative (bernoulliSeries q c)) = 0 := by
  have h := coeff_derivative_eq_sum (bernoulliSeries q c) (bernoulli_constant q c) 0
  simpa [coeff_derivative, bernoulli_first] using h.symm

private lemma logDerivative_one (q c : ℝ) :
    coeff 1 (logDerivative (bernoulliSeries q c)) = c ^ 2 * q * (1 - q) := by
  have h := coeff_derivative_eq_sum (bernoulliSeries q c) (bernoulli_constant q c) 1
  simp only [coeff_derivative, sum_range_one, logDerivative_zero, zero_mul, zero_add] at h
  norm_num at h
  rw [bernoulli_second] at h
  exact h.symm

private lemma factorial_one_le (n : ℕ) : (1 : ℝ) ≤ n.factorial := by
  exact_mod_cast Nat.factorial_pos n

private lemma unscaled_coeff_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    |coeff n (bernoulliSeries q 1)| ≤ 1 := by
  have hs : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have hs₁ : 1 - q ≤ 1 := by linarith
  rw [coeff_bernoulli, one_mul, one_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hs, abs_div, abs_div,
    abs_pow, abs_pow, abs_of_nonneg hs, zero_sub, abs_neg, abs_of_nonneg hq,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]
  have hpow : (1 - q)^n ≤ 1 := pow_le_one₀ hs hs₁
  have hpow' : q^n ≤ 1 := pow_le_one₀ hq hq₁
  calc
    _ ≤ q * 1 + (1 - q) * 1 := by
      gcongr
      · exact div_le_one_of_le₀ (hpow.trans (factorial_one_le n)) (by positivity)
      · exact div_le_one_of_le₀ (hpow'.trans (factorial_one_le n)) (by positivity)
    _ = 1 := by ring

private lemma unscaled_derivative_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    |coeff n (d⁄dX (bernoulliSeries q 1))| ≤ 2 * q := by
  have hs : 0 ≤ 1 - q := sub_nonneg.mpr hq₁
  have hs₁ : 1 - q ≤ 1 := by linarith
  rw [coeff_derivative, coeff_bernoulli, one_mul, one_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, add_mul]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [show ∀ x y : ℝ, x * (y / ((n + 1) * n.factorial)) * (n + 1) =
      x * (y / n.factorial) by intros; field_simp]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hs, abs_div, abs_div, abs_pow, abs_pow,
    abs_of_nonneg hs, zero_sub, abs_neg, abs_of_nonneg hq,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]
  have hpow : (1 - q) ^ (n + 1) ≤ 1 := pow_le_one₀ hs hs₁
  have hpow' : q ^ (n + 1) ≤ q := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hq (pow_le_one₀ hq hq₁)
  calc
    _ ≤ q * 1 + (1 - q) * q := by
      gcongr
      · exact div_le_one_of_le₀ (hpow.trans (factorial_one_le n)) (by positivity)
      · exact (div_le_self (by positivity) (factorial_one_le n)).trans hpow'
    _ ≤ 2 * q := by nlinarith [sq_nonneg q]

private lemma sum_two_powers (n : ℕ) : (∑ i ∈ range n, (2 : ℝ)^i) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

private lemma unscaled_logDerivative_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    |coeff n (logDerivative (bernoulliSeries q 1))| ≤ 2 * q * 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f := bernoulliSeries q 1
    have heq := coeff_derivative_eq_sum f (bernoulli_constant q 1) n
    have hsum :
        |∑ i ∈ range n, coeff i (logDerivative f) * coeff (n - i) f| ≤
          ∑ i ∈ range n, 2 * q * 2^i := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul]
      calc
        _ ≤ |coeff i (logDerivative f)| * 1 := by
          gcongr
          exact unscaled_coeff_bound hq hq₁ _
        _ ≤ _ := by simpa [f] using ih i (mem_range.mp hi)
    change |coeff n (logDerivative f)| ≤ _
    rw [show coeff n (logDerivative f) =
        coeff n (d⁄dX f) - ∑ i ∈ range n, coeff i (logDerivative f) * coeff (n-i) f by
      linarith only [heq]]
    calc
      _ ≤ |coeff n (d⁄dX f)| + |∑ i ∈ range n, coeff i (logDerivative f) * coeff (n-i) f| :=
        abs_sub _ _
      _ ≤ 2 * q + ∑ i ∈ range n, 2 * q * 2^i :=
        add_le_add (unscaled_derivative_bound hq hq₁ _) hsum
      _ = _ := by rw [← mul_sum, ← sum_two_powers n]; ring

private lemma bernoulli_rescale (q c : ℝ) :
    bernoulliSeries q c = rescale c (bernoulliSeries q 1) := by
  ext n
  simp only [coeff_rescale, coeff_bernoulli, mul_pow, one_mul]
  ring

private lemma derivative_rescale (f : Series) (c : ℝ) :
    d⁄dX (rescale c f) = C c * rescale c (d⁄dX f) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul, pow_succ]
  ring

private lemma logDerivative_rescale (f : Series) (c : ℝ) (hf : constantCoeff f = 1) :
    logDerivative (rescale c f) = C c * rescale c (logDerivative f) := by
  have hg : constantCoeff (rescale c f) = 1 := by
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
  have h := (rescale c f).mul_inv_cancel (hg.symm ▸ one_ne_zero)
  have heq : d⁄dX (rescale c f) = rescale c f * (C c * rescale c (logDerivative f)) := by
    rw [derivative_rescale, derivative_eq_mul f hf, map_mul]
    ring
  unfold logDerivative at ⊢
  rw [heq]
  change rescale c f * (C c * rescale c (logDerivative f)) * (rescale c f)⁻¹ = _
  rw [mul_comm (rescale c f), mul_assoc, h, mul_one]
  rfl

private lemma logDerivative_bound {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (c : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    |coeff n (logDerivative (bernoulliSeries q c))| ≤
      (4 * 2^n) * (c^2 * q * (1-q)) * |c|^(n-1) := by
  rw [bernoulli_rescale, logDerivative_rescale _ _ (bernoulli_constant ..),
    coeff_C_mul, coeff_rescale, abs_mul, abs_mul, abs_pow, ← mul_assoc, ← pow_succ']
  calc
    _ ≤ |c|^(n+1) * (2 * q * 2^n) := by
      gcongr
      exact unscaled_logDerivative_bound hq (by linarith) _
    _ = (2 * 2^n) * q * (c^2 * |c|^(n-1)) := by
      rw [show n+1 = 2 + (n-1) by omega, pow_add, sq_abs]
      ring
    _ ≤ _ := by
      calc
        _ = (2 * 2^n) * (c^2 * |c|^(n-1)) * q := by ring
        _ ≤ (2 * 2^n) * (c^2 * |c|^(n-1)) * (2 * q * (1-q)) := by
          gcongr
          exact (le_mul_of_one_le_right hq (show 1 ≤ 2 * (1 - q) by linarith)).trans_eq (by ring)
        _ = _ := by ring

private def variance (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, c p ^ 2 * ((1 : ℝ) / p) * (1 - (1 : ℝ) / p)

private def maxCoefficient (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ↑(P.sup fun p => ‖c p‖₊)

private lemma abs_le_maxCoefficient {P : Finset ℕ} (c : ℕ → ℝ) {p : ℕ} (hp : p ∈ P) :
    |c p| ≤ maxCoefficient P c := by
  rw [← Real.norm_eq_abs]
  exact_mod_cast (Finset.le_sup (f := fun p => ‖c p‖₊) hp)

private lemma reciprocal_bounds {p : ℕ} (hp : p.Prime) :
    0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 / 2 :=
  ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)⟩

private lemma row_logDerivative_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (c : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    |coeff n (logDerivative (rowSeries P c))| ≤
      (4 * 2^n) * variance P c * maxCoefficient P c ^ (n-1) := by
  rw [row_logDerivative, map_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  unfold variance
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hq, hq₂⟩ := reciprocal_bounds (hP p hp)
  refine (logDerivative_bound hq hq₂ _ _ hn).trans ?_
  have hnonneg : 0 ≤ (1 : ℝ) - 1 / p := by linarith
  gcongr
  exact abs_le_maxCoefficient c hp

private def gaussianSeries (v : ℝ) : Series :=
  expand 2 (by decide) (exponential (v / 2))

@[simp] private lemma gaussian_constant (v : ℝ) :
    constantCoeff (gaussianSeries v) = 1 := by simp [gaussianSeries]

private lemma gaussian_derivative (v : ℝ) :
    d⁄dX (gaussianSeries v) = gaussianSeries v * (C v * X) := by
  have he : d⁄dX (exponential (v / 2)) = C (v / 2) * exponential (v / 2) := by
    unfold exponential
    rw [derivative_rescale, derivative_exp]
  unfold gaussianSeries
  calc
    _ = expand 2 (by decide) (d⁄dX (exponential (v / 2))) * d⁄dX (X ^ 2 : Series) := by
      simp only [expand_apply]
      exact derivative_subst (HasSubst.X_pow (by decide : (2 : ℕ) ≠ 0))
    _ = _ := by
      rw [he, map_mul, expand_C, derivative_pow, derivative_X, mul_one]
      have hc : (C (v / 2) : Series) * 2 = C v := by
        rw [← map_ofNat C, ← map_mul]
        congr 1
        ring
      simp only [show 2 - 1 = (1 : ℕ) by decide, pow_one, Nat.cast_ofNat]
      rw [← hc]
      ring

private lemma gaussian_logDerivative (v : ℝ) :
    logDerivative (gaussianSeries v) = C v * X := by
  have h := (gaussianSeries v).mul_inv_cancel (gaussian_constant v ▸ one_ne_zero)
  rw [logDerivative, gaussian_derivative, mul_comm (gaussianSeries v), mul_assoc, h, mul_one]

private lemma row_logDerivative_tendsto (P : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ) (v : ℝ)
    (hP : ∀ j p, p ∈ P j → p.Prime)
    (hmax : Tendsto (fun j => maxCoefficient (P j) (c j)) atTop (𝓝 0))
    (hvariance : Tendsto (fun j => variance (P j) (c j)) atTop (𝓝 v)) (n : ℕ) :
    Tendsto (fun j => coeff n (logDerivative (rowSeries (P j) (c j)))) atTop
      (𝓝 (coeff n (logDerivative (gaussianSeries v)))) := by
  rw [gaussian_logDerivative, show (C v : Series) * X = C v * X ^ 1 by rw [pow_one],
    coeff_C_mul_X_pow]
  match n with
  | 0 =>
    simp [row_logDerivative, logDerivative_zero]
  | 1 =>
    simpa [variance, row_logDerivative, logDerivative_one] using hvariance
  | n + 2 =>
    have hn : n + 2 - 1 ≠ 0 := by omega
    have hz := ((tendsto_const_nhds (x := 4 * (2 : ℝ)^(n+2))).mul hvariance).mul
      (hmax.pow (n+2-1))
    rw [zero_pow hn, mul_zero] at hz
    simp only [Nat.reduceEqDiff, ite_false]
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun j => abs_nonneg _)
      (fun j => row_logDerivative_bound (hP j) (c j) (n+2) (by omega)) hz

private lemma coeff_tendsto_of_logDerivative (f : ℕ → Series) (g : Series)
    (hf : ∀ j, constantCoeff (f j) = 1) (hg : constantCoeff g = 1)
    (h : ∀ n, Tendsto (fun j => coeff n (logDerivative (f j))) atTop
      (𝓝 (coeff n (logDerivative g)))) (n : ℕ) :
    Tendsto (fun j => coeff n (f j)) atTop (𝓝 (coeff n g)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, hf, hg]
    | succ n =>
      have hs := tendsto_finsetSum (range n) fun i hi =>
        (h i).mul (ih (n-i) (by omega))
      have ht := (hs.add (h n)).div_const ((n : ℝ) + 1)
      have hrecur (a : Series) (ha : constantCoeff a = 1) :
          ((∑ i ∈ range n, coeff i (logDerivative a) * coeff (n-i) a) +
            coeff n (logDerivative a)) / ((n : ℝ) + 1) = coeff (n+1) a := by
        rw [← coeff_derivative_eq_sum a ha, coeff_derivative, mul_div_cancel_right₀]
        positivity
      simpa only [hrecur _ hg, fun j => hrecur (f j) (hf j)] using ht

theorem convergence : BernoulliMomentsSpec.convergence := by
  intro N P c v _ hP hmax hvariance
  have hp : ∀ j p, p ∈ P j → p.Prime := fun j p hp =>
    (mem_filter.mp (hP j hp)).2
  have hmaxReal : Tendsto (fun j => maxCoefficient (P j) (c j)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hmax
  have ht := fun n => coeff_tendsto_of_logDerivative (fun j => rowSeries (P j) (c j))
    (gaussianSeries v) (fun j => row_constant ..) (gaussian_constant v)
    (row_logDerivative_tendsto P c v hp hmaxReal hvariance) n
  have hm (n : ℕ) : Tendsto (fun j => BernoulliMomentsSpec.moment (P j) (c j) n) atTop
      (𝓝 (coeff n (gaussianSeries v) * (n.factorial : ℝ))) := by
    have hl := (ht n).mul_const (n.factorial : ℝ)
    simpa only [row_coeff, div_mul_cancel₀ _ (by positivity : (n.factorial : ℝ) ≠ 0)] using hl
  constructor
  · intro k
    simpa [gaussianSeries, coeff_expand_of_not_dvd _ _ _ (Nat.not_two_dvd_bit1 k)] using
      hm (2*k+1)
  · intro k
    convert hm (2*k) using 2
    rw [gaussianSeries, coeff_expand_mul, coeff_exponential]
    rw [div_pow]
    ring

end

end BernoulliMoments
end ShiftLimits

namespace ShiftLimits

/-- Every fixed moment of the retained, independent, centered Bernoulli sums
converges to its centered Gaussian value, including when the variance is zero. -/
theorem bernoulliMoments_tendsto : BernoulliMomentsSpec.convergence :=
  BernoulliMoments.convergence

end ShiftLimits
