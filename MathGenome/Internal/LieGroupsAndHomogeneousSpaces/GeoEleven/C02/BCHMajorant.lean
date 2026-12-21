import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHMajorant
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHMatrixCoefficients
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace GeoEleven.C02.BCHMajorant

open Finset
open PowerSeries (coeff)
open Specs.GeoEleven.C02.BCHMajorant (expSubOne)
open scoped Nat

universe u

abbrev majorant : ℕ → ℝ := Specs.GeoEleven.C02.BCHMajorant.majorant

private theorem coeff_expSubOne (n : ℕ) :
    coeff n expSubOne = if n = 0 then 0 else (n.factorial : ℝ)⁻¹ :=
  PowerSeries.coeff_mk _ _

private theorem coeff_expSubOne_pow_nonneg (k n : ℕ) :
    0 ≤ coeff n (expSubOne ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split <;> positivity
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine sum_nonneg fun ij _ => mul_nonneg (ih _) ?_
    rw [coeff_expSubOne]
    split <;> positivity

/-- A power of a series starting in degree one starts in at least that power's degree. -/
private theorem coeff_expSubOne_pow_eq_zero {k n : ℕ} (h : n < k) :
    coeff n (expSubOne ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    have hdegree := mem_antidiagonal.mp hij
    by_cases hj : ij.2 = 0
    · simp [coeff_expSubOne, hj]
    · rw [ih (by omega), zero_mul]

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n :=
  sum_nonneg fun k _ => div_nonneg (coeff_expSubOne_pow_nonneg k n) (Nat.cast_nonneg k)

private theorem weighted_coeff_mul (p q : PowerSeries ℝ) (r : ℝ) (n : ℕ) :
    coeff n (p * q) * r ^ n =
      ∑ ij ∈ antidiagonal n, (coeff ij.1 p * r ^ ij.1) * (coeff ij.2 q * r ^ ij.2) := by
  rw [PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [← mem_antidiagonal.mp hij, pow_add]
  ring

private theorem hasSum_weighted_expSubOne (r : ℝ) :
    HasSum (fun n => coeff n expSubOne * r ^ n) (Real.exp r - 1) := by
  have h := (NormedSpace.expSeries_div_summable r).hasSum
  have he := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) r
  rw [← he, ← Real.exp_eq_exp_ℝ] at h
  have hsingle : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq 0 1
  refine HasSum.congr_fun (h.sub hsingle) fun n => ?_
  rw [coeff_expSubOne]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [hn, div_eq_mul_inv, mul_comm]

private theorem hasSum_weighted_expSubOne_pow {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    HasSum (fun n => coeff n (expSubOne ^ k) * r ^ n) ((Real.exp r - 1) ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    refine HasSum.congr_fun (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) ?_
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    let f := fun n => coeff n (expSubOne ^ k) * r ^ n
    let g := fun n => coeff n expSubOne * r ^ n
    have hf : Summable f := ih.summable
    have hg : Summable g := (hasSum_weighted_expSubOne r).summable
    have hp := hf.mul_of_nonneg hg
      (fun n => mul_nonneg (coeff_expSubOne_pow_nonneg k n) (pow_nonneg hr n))
      (fun n => mul_nonneg (by simpa only [pow_one] using coeff_expSubOne_pow_nonneg 1 n)
        (pow_nonneg hr n))
    have hs := (summable_sum_mul_antidiagonal_of_summable_mul hp).hasSum
    rw [← hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hp, ih.tsum_eq,
      (hasSum_weighted_expSubOne r).tsum_eq, ← pow_succ] at hs
    simpa only [pow_succ (a := expSubOne) k, weighted_coeff_mul, f, g] using hs

theorem summable_majorant (r : ℝ) (hr : 0 < r) (hr' : r < Real.log 2) :
    Summable (fun n => majorant n * r ^ n) := by
  have hnonneg : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr.le)
  have hlt : Real.exp r - 1 < 1 := by
    have h := Real.exp_lt_exp.mpr hr'
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  let f (kn : ℕ × ℕ) := coeff kn.2 (expSubOne ^ kn.1) * r ^ kn.2 / (kn.1 : ℝ)
  have hf_nonneg : ∀ kn, 0 ≤ f kn := fun kn =>
    div_nonneg (mul_nonneg (coeff_expSubOne_pow_nonneg _ _) (pow_nonneg hr.le _)) (Nat.cast_nonneg _)
  have hs (k : ℕ) : HasSum (fun n => f (k, n)) ((Real.exp r - 1) ^ k / (k : ℝ)) := by
    simpa only [f, div_eq_mul_inv] using
      (hasSum_weighted_expSubOne_pow hr.le k).mul_right ((k : ℝ)⁻¹)
  have hf : Summable f := by
    refine (summable_prod_of_nonneg hf_nonneg).2 ⟨fun k => (hs k).summable, ?_⟩
    simp_rw [(hs _).tsum_eq]
    refine (summable_geometric_of_lt_one hnonneg hlt).of_nonneg_of_le
      (fun k => div_nonneg (pow_nonneg hnonneg _) (Nat.cast_nonneg _)) (fun k => ?_)
    by_cases hk : k = 0
    · simp [hk]
    · exact div_le_self (pow_nonneg hnonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  have hs' : Summable (fun nk : ℕ × ℕ => f (nk.2, nk.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf
  have hsum := ((summable_prod_of_nonneg
    (f := fun nk : ℕ × ℕ => f (nk.2, nk.1)) (fun _ => hf_nonneg _)).1 hs').2
  refine hsum.congr fun n => ?_
  rw [tsum_eq_sum (s := Icc 1 n)]
  · change ∑ k ∈ Icc 1 n, f (k, n) =
      (∑ k ∈ Icc 1 n, coeff n (expSubOne ^ k) / (k : ℝ)) * r ^ n
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by unfold f; ring
  · intro k hk
    by_cases hk0 : k = 0
    · simp [f, hk0]
    · have hnk : n < k := by
        simp only [mem_Icc] at hk
        omega
      simp [f, coeff_expSubOne_pow_eq_zero hnk]

private theorem sum_factorial_powers (x y : ℝ) (n : ℕ) :
    (∑ ij ∈ antidiagonal n,
      ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) * (x ^ ij.1 * y ^ ij.2)) =
      (n.factorial : ℝ)⁻¹ * (x + y) ^ n := by
  rw [(Commute.all x y).add_pow', mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  have hn : i + j = n := mem_antidiagonal.mp hij
  subst n
  have hc : ((i + j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) =
      ((i + j).factorial : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have he : (i.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹ =
      ((i + j).factorial : ℝ)⁻¹ * ((i + j).choose i : ℝ) := by
    field_simp [Nat.factorial_ne_zero]
    nlinarith only [hc]
  simp only [nsmul_eq_mul, he, mul_assoc]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (p : Seminorm ℝ (Matrix ι ι ℝ))
variable (h_one : p (1 : Matrix ι ι ℝ) = 1) (h_mul : ∀ A B : Matrix ι ι ℝ, p (A * B) ≤ p A * p B)

include h_one h_mul in
private theorem matrix_norm_pow_le (A : Matrix ι ι ℝ) (n : ℕ) : p (A ^ n) ≤ p A ^ n := by
  induction n with
  | zero => simp [h_one]
  | succ n ih =>
    rw [pow_succ, pow_succ (p A)]
    exact (h_mul _ _).trans (mul_le_mul_of_nonneg_right ih (apply_nonneg p _))

include h_one h_mul in
private theorem norm_coeff_U_le (A B : Matrix ι ι ℝ) (n : ℕ) :
    p (coeff n (BCHMatrixCoefficients.U A B)) ≤ coeff n expSubOne * (p A + p B) ^ n := by
  rw [BCHMatrixCoefficients.coeffU, coeff_expSubOne]
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn, ite_eq_right hn, ← sum_factorial_powers]
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
      (sum_le_sum fun ij _ => ?_)
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((h_mul _ _).trans (mul_le_mul (matrix_norm_pow_le p h_one h_mul A _)
        (matrix_norm_pow_le p h_one h_mul B _) (apply_nonneg p _) (pow_nonneg (apply_nonneg p _) _)))
      (by positivity)

include h_one h_mul in
private theorem norm_coeff_U_pow_le (A B : Matrix ι ι ℝ) (k n : ℕ) :
    p (coeff n (BCHMatrixCoefficients.U A B ^ k)) ≤
      coeff n (expSubOne ^ k) * (p A + p B) ^ n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> simp [hn, h_one]
  | succ k ih =>
    rw [pow_succ, pow_succ expSubOne, PowerSeries.coeff_mul, weighted_coeff_mul]
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
      (sum_le_sum fun ij _ => ?_)
    exact (h_mul _ _).trans (mul_le_mul (ih _) (norm_coeff_U_le p h_one h_mul A B _)
      (apply_nonneg p _) (mul_nonneg (coeff_expSubOne_pow_nonneg _ _)
        (pow_nonneg (add_nonneg (apply_nonneg p _) (apply_nonneg p _)) _)))

include h_one h_mul in
theorem norm_B_le (A B : Matrix ι ι ℝ) (n : ℕ) :
    p (BCHPolynomials.B n A B) ≤ majorant n * (p A + p B) ^ n := by
  rw [BCHMatrixCoefficients.coeffBCH]
  change p _ ≤ (∑ k ∈ Icc 1 n, coeff n (expSubOne ^ k) / (k : ℝ)) * _
  rw [sum_mul]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    (sum_le_sum fun k _ => ?_)
  rw [map_smul_eq_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_of_nonneg (Nat.cast_nonneg k), one_div, div_eq_mul_inv, mul_right_comm]
  simpa only [mul_comm ((k : ℝ)⁻¹), mul_assoc] using
    mul_le_mul_of_nonneg_left (norm_coeff_U_pow_le p h_one h_mul A B k n)
      (inv_nonneg.mpr (Nat.cast_nonneg k))

include h_one h_mul in
private theorem norm_B_le_radius (A B : Matrix ι ι ℝ) {r : ℝ} (h : p A + p B ≤ r) (n : ℕ) :
    p (BCHPolynomials.B n A B) ≤ majorant n * r ^ n :=
  (norm_B_le p h_one h_mul A B n).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (apply_nonneg p _) (apply_nonneg p _)) h _) (majorant_nonneg _)

include h_one h_mul in
theorem summable_norm_B (r : ℝ) (hr : 0 < r) (hr' : r < Real.log 2)
    (A B : Matrix ι ι ℝ) (h : p A + p B ≤ r) :
    Summable (fun n => p (BCHPolynomials.B n A B)) :=
  (summable_majorant r hr hr').of_nonneg_of_le (fun _ => apply_nonneg p _)
    (norm_B_le_radius p h_one h_mul A B h)

include h_one h_mul in
theorem uniform_norm_B (r : ℝ) (hr : 0 < r) (hr' : r < Real.log 2) :
    TendstoUniformlyOn
      (fun (N : ℕ) (x : Matrix ι ι ℝ × Matrix ι ι ℝ) => ∑ n ∈ range N, p (BCHPolynomials.B n x.1 x.2))
      (fun x => ∑' n, p (BCHPolynomials.B n x.1 x.2))
      Filter.atTop {x | p x.1 + p x.2 ≤ r} := by
  apply tendstoUniformlyOn_tsum_nat (summable_majorant r hr hr')
  intro n x hx
  rw [Real.norm_of_nonneg (apply_nonneg p _)]
  exact norm_B_le_radius p h_one h_mul x.1 x.2 hx n

theorem tail_norm_B_le (r : ℝ) (hr : 0 < r) (hr' : r < Real.log 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        (p : Seminorm ℝ (Matrix ι ι ℝ)),
        p (1 : Matrix ι ι ℝ) = 1 →
        (∀ A B : Matrix ι ι ℝ, p (A * B) ≤ p A * p B) →
        ∀ A B : Matrix ι ι ℝ, p A + p B ≤ r →
          (∑' n : ℕ, p (BCHPolynomials.B (n + 4) A B)) ≤ C * (p A + p B) ^ 4 := by
  let c := fun n => majorant (n + 4) * r ^ n
  have hc' := (summable_nat_add_iff 4).2 (summable_majorant r hr hr')
  have hc : Summable c := by
    refine (hc'.mul_right (r ^ 4)⁻¹).congr fun n => ?_
    dsimp [c]
    rw [pow_add, ← mul_assoc, mul_assoc (majorant (n + 4) * r ^ n),
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
  refine ⟨∑' n, c n, tsum_nonneg (fun n => mul_nonneg (majorant_nonneg _) (pow_nonneg hr.le _)), ?_⟩
  intro ι _ _ p hone hmul A B h
  rw [← hc.tsum_mul_right]
  apply ((summable_nat_add_iff 4).2 (summable_norm_B p hone hmul r hr hr' A B h)).tsum_le_tsum _
    (hc.mul_right _)
  intro n
  refine (norm_B_le p hone hmul A B _).trans ?_
  rw [pow_add, ← mul_assoc]
  have hnonneg : 0 ≤ p A + p B := add_nonneg (apply_nonneg p _) (apply_nonneg p _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg h _) (majorant_nonneg _))
    (pow_nonneg hnonneg _)

end GeoEleven.C02.BCHMajorant
