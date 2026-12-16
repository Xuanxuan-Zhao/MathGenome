import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallPrimeIndependence
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallPrimeModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.SmallPrimeIndependence

open SmallPrimeModel
open private sum_range_shift_indicator norm_residueMean_le_one mean_norm_difference_le
  norm_zeroExtend_le_one from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallPrimeModel

noncomputable section

private theorem product_difference {α : Type*} (s : Finset α) (f g : α → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_prod]
    have hprod := Finset.prod_le_one₀ (s := s)
      (fun j _ ↦ norm_nonneg (f j)) (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    calc
      _ ≤ ‖f i - g i‖ * 1 + 1 * ‖(∏ j ∈ s, f j) - ∏ j ∈ s, g j‖ := by
        gcongr
        exact hg i (Finset.mem_insert_self _ _)
      _ ≤ _ := by
        simp only [mul_one, one_mul]
        gcongr
        exact ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem product_linearization {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - (1 + ∑ i ∈ s, (f i - 1))‖ ≤
      (∑ i ∈ s, ‖f i - 1‖) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    rw [show f i * (∏ j ∈ s, f j) - (1 + (f i - 1 + ∑ j ∈ s, (f j - 1))) =
        ((∏ j ∈ s, f j) - (1 + ∑ j ∈ s, (f j - 1))) +
        (f i - 1) * ((∏ j ∈ s, f j) - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hp := product_difference s f (fun _ ↦ 1) (fun i _ ↦ hf i) (fun _ _ ↦ by simp)
    simp only [Finset.prod_const_one] at hp
    have hsum : 0 ≤ ∑ j ∈ s, ‖f j - 1‖ := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
    calc
      _ ≤ (∑ j ∈ s, ‖f j - 1‖) ^ 2 + ‖f i - 1‖ * ∑ j ∈ s, ‖f j - 1‖ := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ‖f i - 1‖, mul_nonneg (norm_nonneg (f i - 1)) hsum]

private theorem product_eq_linear_of_disjoint {α : Type*} (s : Finset α) (f : α → ℂ)
    (h : ∀ i j, i ≠ j → f i = 1 ∨ f j = 1) :
    (∏ i ∈ s, f i) = 1 + ∑ i ∈ s, (f i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    by_cases hfi : f i = 1
    · simp [hfi, ih]
    · have hfj j (hj : j ∈ s) : f j = 1 :=
        (h i j (fun e ↦ hi (e.symm ▸ hj))).resolve_left hfi
      rw [Finset.prod_congr rfl hfj, Finset.sum_congr rfl (fun j hj ↦ by rw [hfj j hj, sub_self])]
      simp

private theorem localMean_one {p l : ℕ} (hp : 0 < p) : localMean p l (fun _ ↦ 1) = 1 := by
  simp [localMean, hp.ne']

private theorem localMean_sub (p l : ℕ) (f g : ℤ → ℂ) :
    localMean p l (fun a ↦ f a - g a) = localMean p l f - localMean p l g := by
  simp [localMean, Finset.sum_sub_distrib, sub_div]

private theorem localMean_add_sum {α : Type*} {p l : ℕ} (hp : 0 < p)
    (s : Finset α) (f : α → ℤ → ℂ) :
    localMean p l (fun a ↦ 1 + ∑ i ∈ s, f i a) =
      1 + ∑ i ∈ s, localMean p l (f i) := by
  simp only [localMean, Finset.sum_add_distrib, add_div, ← Finset.sum_div]
  rw [Finset.sum_comm]
  change localMean p l (fun _ ↦ 1) + _ = _
  rw [localMean_one hp]

private theorem norm_localMean_le {p l : ℕ} (hp : 0 < p) (f : ℤ → ℂ)
    (h : ∀ a, ‖f a‖ ≤ 1) : ‖localMean p l f‖ ≤ 1 :=
  norm_residueMean_le_one _ (pow_pos hp _) (fun n ↦ f (n : ℤ)) (fun n ↦ h n)

private theorem norm_localMean_sub_one_le {p l : ℕ} (hp : 0 < p) (f : ℤ → ℂ) :
    ‖localMean p l f - 1‖ ≤
      (∑ a ∈ Finset.range (p ^ l), ‖f (a : ℤ) - 1‖) / (p ^ l : ℝ) := by
  nth_rw 1 [← localMean_one (l := l) hp]
  rw [← localMean_sub, localMean, norm_div,
    Complex.norm_natCast, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private theorem marginal_sub_one_le (p l : ℕ) (hp : 0 < p) (b : ℤ) (w : Phase) :
    ‖localMean p l (fun a ↦ (w p : ℂ) ^ cappedValuation p l (a + b)) - 1‖ ≤ 2 / p := by
  cases l with
  | zero => simpa [cappedValuation, localMean] using (show (0 : ℝ) ≤ 2 / p by positivity)
  | succ l =>
    refine (norm_localMean_sub_one_le hp _).trans ?_
    simpa [localFactor, Fin.prod_univ_one] using
      (mean_norm_difference_le p (l + 1) hp (Nat.succ_pos l)
        (fun _ : Fin 1 ↦ b) (fun _ ↦ w))

/-- At primes that separate the shifts, the linear terms cancel. -/
theorem localBound : Spec.localBound := by
  intro r p l b w hp hsep
  let W (i : Fin r) (a : ℤ) := (w i p : ℂ) ^ cappedValuation p l (a + b i)
  let M (i : Fin r) := localMean p l (W i)
  have hpoint (a : ℤ) :
      localFactor p l b w a = 1 + ∑ i, (W i a - 1) := by
    apply product_eq_linear_of_disjoint
    intro i j hij
    by_cases hi : (p : ℤ) ∣ a + b i
    · right
      have hj : ¬ (p : ℤ) ∣ a + b j := by
        intro hj
        apply hsep i j hij
        convert dvd_sub hi hj using 1; ring
      simp [cappedValuation_eq_zero_of_not_dvd hj]
    · left
      simp [cappedValuation_eq_zero_of_not_dvd hi]
  have hmean : localMean p l (localFactor p l b w) = 1 + ∑ i, (M i - 1) := by
    rw [show localFactor p l b w = _ from funext hpoint, localMean_add_sum hp.pos]
    simp only [localMean_sub, localMean_one hp.pos, M]
  have hnorm i : ‖M i‖ ≤ 1 :=
    norm_localMean_le hp.pos _ (fun a ↦ by simp [W, norm_pow])
  unfold localDifference
  rw [hmean, norm_sub_rev]
  refine (product_linearization Finset.univ M hnorm).trans ?_
  calc
    _ ≤ (∑ i : Fin r, (2 : ℝ) / p) ^ 2 := by
      gcongr
      exact marginal_sub_one_le p l hp.pos (b _) (w _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        div_pow, mul_comm (r : ℝ)]

private theorem norm_pow_sub_one_le (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ (k : ℝ) * ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show z ^ k * z - 1 = (z ^ k - 1) * z + (z - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, mul_one, Nat.cast_succ, add_mul, one_mul]
    gcongr

/-- The mean of the capped valuation is bounded uniformly in the cap. -/
private theorem mean_cappedValuation_le (p l : ℕ) (hp : 2 ≤ p) (b : ℤ) :
    (∑ a ∈ Finset.range (p ^ l), (cappedValuation p l ((a : ℤ) + b) : ℝ)) /
      (p ^ l : ℝ) ≤ 1 := by
  classical
  have hp0 : 0 < p := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hv (a : ℕ) : (cappedValuation p l ((a : ℤ) + b) : ℝ) =
      ∑ k ∈ Finset.Icc 1 l, if (p : ℤ) ^ k ∣ (a : ℤ) + b then (1 : ℝ) else 0 := by
    simp [cappedValuation]
  simp_rw [hv]
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    _ = ∑ k ∈ Finset.Icc 1 l, (1 : ℝ) / p ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hdiv : p ^ k ∣ p ^ l := pow_dvd_pow p (Finset.mem_Icc.mp hk).2
      simp_rw [← Nat.cast_pow (α := ℤ)]
      rw [sum_range_shift_indicator _ _ (pow_pos hp0 _) hdiv,
        Nat.cast_div hdiv (by positivity), Nat.cast_pow, Nat.cast_pow]
      field_simp
    _ ≤ ∑ k ∈ Finset.Icc 1 l, (1 / (2 : ℝ)) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      rw [div_pow, one_pow]
      gcongr
    _ ≤ 1 := by
      rw [show Finset.Icc 1 l = Finset.Ico 1 (l + 1) by ext; simp,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp_rw [pow_add, pow_one]
      rw [← Finset.mul_sum]
      linarith [sum_geometric_two_le l]

private theorem localMean_pow_difference_le (p l : ℕ) (hp : 2 ≤ p) (b : ℤ) (z : Circle) :
    (∑ a ∈ Finset.range (p ^ l), ‖(z : ℂ) ^ cappedValuation p l ((a : ℤ) + b) - 1‖) /
      (p ^ l : ℝ) ≤ ‖(z : ℂ) - 1‖ := by
  calc
    _ ≤ (∑ a ∈ Finset.range (p ^ l), (cappedValuation p l ((a : ℤ) + b) : ℝ) *
        ‖(z : ℂ) - 1‖) / (p ^ l : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ ↦ norm_pow_sub_one_le z (by simp) _))
        (by positivity)
    _ = ((∑ a ∈ Finset.range (p ^ l), (cappedValuation p l ((a : ℤ) + b) : ℝ)) /
      (p ^ l : ℝ)) * ‖(z : ℂ) - 1‖ := by
      let c : ℝ := ‖(z : ℂ) - 1‖
      change (∑ a ∈ Finset.range (p ^ l), (cappedValuation p l ((a : ℤ) + b) : ℝ) * c) /
        (p ^ l : ℝ) = ((∑ a ∈ Finset.range (p ^ l), (cappedValuation p l ((a : ℤ) + b) : ℝ)) /
        (p ^ l : ℝ)) * c
      rw [← Finset.sum_mul, mul_div_right_comm]
    _ ≤ _ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mean_cappedValuation_le p l hp b) (norm_nonneg _)

private theorem localDifference_le_primeValues {r : ℕ} (p l : ℕ) (hp : p.Prime)
    (b : Fin r → ℤ) (w : Fin r → Phase) :
    ‖localDifference p l b w‖ ≤ 2 * ∑ i, ‖(w i p : ℂ) - 1‖ := by
  let W (i : Fin r) (a : ℤ) := (w i p : ℂ) ^ cappedValuation p l (a + b i)
  let M (i : Fin r) := localMean p l (W i)
  have hW i a : ‖W i a‖ ≤ 1 := by simp [W, norm_pow]
  have hM i : ‖M i‖ ≤ 1 := norm_localMean_le hp.pos _ (hW i)
  have hpoint a : ‖localFactor p l b w a - 1‖ ≤ ∑ i, ‖W i a - 1‖ := by
    change ‖(∏ i, W i a) - 1‖ ≤ _
    simpa only [Finset.prod_const_one] using
      product_difference Finset.univ (fun i ↦ W i a) (fun _ ↦ 1) (fun i _ ↦ hW i a)
        (fun _ _ ↦ by simp)
  have hJoint : ‖localMean p l (localFactor p l b w) - 1‖ ≤
      ∑ i, ‖(w i p : ℂ) - 1‖ := by
    refine (norm_localMean_sub_one_le hp.pos _).trans ?_
    calc
      _ ≤ (∑ a ∈ Finset.range (p ^ l), ∑ i, ‖W i (a : ℤ) - 1‖) / (p ^ l : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ ↦ hpoint _)) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_comm, Finset.sum_div]
        exact Finset.sum_le_sum (fun i _ ↦ localMean_pow_difference_le p l hp.two_le (b i) (w i p))
  have hProd : ‖(∏ i, M i) - 1‖ ≤ ∑ i, ‖(w i p : ℂ) - 1‖ := by
    have h := product_difference Finset.univ M (fun _ ↦ 1) (fun i _ ↦ hM i) (fun _ _ ↦ by simp)
    simp only [Finset.prod_const_one] at h
    exact h.trans (Finset.sum_le_sum fun i _ ↦
      (norm_localMean_sub_one_le hp.pos _).trans
        (localMean_pow_difference_le p l hp.two_le (b i) (w i p)))
  change ‖localMean p l (localFactor p l b w) - ∏ i, M i‖ ≤ _
  rw [show localMean p l (localFactor p l b w) - ∏ i, M i =
     (localMean p l (localFactor p l b w) - 1) - ((∏ i, M i) - 1) by ring, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hJoint hProd)

/-- The fixed-prime estimate allows arbitrarily varying valuation caps. -/
theorem fixedPrime : Spec.fixedPrime := by
  intro r p b w l hp hw
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h i : Tendsto (fun k ↦ ‖(w k i p : ℂ) - 1‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
    have hc : Tendsto (fun k ↦ (w k i p : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (hcont.tendsto (1 : Circle)).comp (hw i)
    simpa using (hc.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ h i)
  have hlim : Tendsto (fun k ↦ 2 * ∑ i, ‖(w k i p : ℂ) - 1‖) atTop (𝓝 0) := by
    simpa using hsum.const_mul 2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
    localDifference_le_primeValues p (l k) hp b (w k)) hlim

private theorem norm_localDifference_le_two {r : ℕ} (p l : ℕ) (hp : 0 < p)
    (b : Fin r → ℤ) (w : Fin r → Phase) : ‖localDifference p l b w‖ ≤ 2 := by
  unfold localDifference
  refine (norm_sub_le _ _).trans ?_
  have hj := norm_localMean_le (l := l) hp (localFactor p l b w) (fun a ↦ (localFactor_norm p l b w a).le)
  rw [norm_prod]
  have hm := Finset.prod_le_one₀ (s := Finset.univ) (fun i _ ↦ norm_nonneg
    (localMean p l (fun a ↦ (w i p : ℂ) ^ cappedValuation p l (a + b i))))
    (fun i _ ↦ norm_localMean_le hp _ (fun a ↦ by simp [norm_pow]))
  linarith

private theorem modelMean_one_site {r : ℕ} (R : ℝ) (b : Fin r → ℤ) (w : Fin r → Phase)
    (i : Fin r) :
    modelMean R (fun _ : Fin 1 ↦ b i) (fun _ ↦ w i) =
      ∏ p ∈ LocalUniformity.primesUpTo R,
        localMean p (exponent R p) (fun a ↦ (w i p : ℂ) ^ cappedValuation p (exponent R p) (a + b i)) := by
  simp only [modelMean, localMean, localFactor, Fin.prod_univ_one]

private theorem modelMean_difference {r : ℕ} (b : Fin r → ℤ) (hb : Function.Injective b)
    (R : ℕ → ℝ) (w : ℕ → Fin r → Phase) (hw : ∀ i, Phase.PrimeConvergence (fun j ↦ w j i)) :
    Tendsto (fun k ↦ modelMean (R k) b (w k) -
      ∏ i, modelMean (R k) (fun _ : Fin 1 ↦ b i) (fun _ ↦ w k i)) atTop (𝓝 0) := by
  classical
  let P (k : ℕ) := LocalUniformity.primesUpTo (R k)
  let D (k p : ℕ) := ‖localDifference p (exponent (R k) p) b (w k)‖
  let F (k p : ℕ) := if p ∈ P k then D k p else 0
  let B := (Finset.univ : Finset (Fin r × Fin r)).sup (fun ij ↦ (b ij.1 - b ij.2).natAbs)
  let C : ℝ := (2 * (r : ℝ)) ^ 2
  let majorant (p : ℕ) := (if p ≤ B then (2 : ℝ) else 0) + C * ((p : ℝ) ^ 2)⁻¹
  have hPrime {k p : ℕ} (hp : p ∈ P k) : p.Prime := (Finset.mem_filter.mp hp).2
  have hsep {p : ℕ} (hp : B < p) (i j : Fin r) (hij : i ≠ j) : ¬ (p : ℤ) ∣ b i - b j := by
    intro h
    have hn : (b i - b j).natAbs ≠ 0 := by
      simpa using (sub_ne_zero.mpr (hb.ne hij))
    have hd : p ∣ (b i - b j).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    have hB : (b i - b j).natAbs ≤ B :=
      Finset.le_sup (f := fun ij : Fin r × Fin r ↦ (b ij.1 - b ij.2).natAbs) (Finset.mem_univ (i, j))
    exact (not_le_of_gt hp) ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hB)
  have hs : Summable majorant := by
    apply Summable.add
    · apply summable_of_ne_finset_zero (s := Finset.range (B + 1))
      intro p hp
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hp
      simp [hp]
    · exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left C
  have hF k p : ‖F k p‖ ≤ majorant p := by
    by_cases hp : p ∈ P k
    · have hpr := hPrime hp
      rw [show F k p = D k p from ite_eq_left hp, Real.norm_of_nonneg (show 0 ≤ D k p from norm_nonneg _)]
      unfold majorant
      by_cases hB : p ≤ B
      · simp only [hB, ite_true]
        exact (norm_localDifference_le_two _ _ hpr.pos b (w k)).trans
          (le_add_of_nonneg_right (by dsimp [C]; positivity))
      · simp only [hB, ite_false, zero_add, ← div_eq_mul_inv]
        exact localBound r p _ b (w k) hpr (hsep (lt_of_not_ge hB))
    · simp only [F, hp, ite_false, norm_zero, majorant]
      exact add_nonneg (by split <;> positivity) (by positivity)
  have hlim p : Tendsto (F · p) atTop (𝓝 0) := by
    by_cases hp : p.Prime
    · have hD : Tendsto (D · p) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (fixedPrime r p b w (fun k ↦ exponent (R k) p) hp (fun i ↦ hw i p hp))
      refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hD
      · by_cases h : p ∈ P k <;> simp [F, h, D, norm_nonneg]
      · by_cases h : p ∈ P k <;> simp [F, h, D, norm_nonneg]
    · have hzero : (F · p) = fun _ ↦ 0 := funext fun k ↦
        ite_eq_right (fun h ↦ hp (hPrime h))
      rw [hzero]
      exact tendsto_const_nhds
  have hsum := tendsto_tsum_of_dominated_convergence hs hlim (Eventually.of_forall hF)
  simp only [tsum_zero] at hsum
  have hsum_eq k : (∑' p, F k p) = ∑ p ∈ P k, D k p := by
    rw [tsum_eq_sum (s := P k) (fun p hp ↦ ite_eq_right hp)]
    exact Finset.sum_congr rfl (fun p hp ↦ ite_eq_left hp)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [hsum_eq, show (∏ i, modelMean (R k) (fun _ : Fin 1 ↦ b i) (fun _ ↦ w k i)) =
      ∏ p ∈ P k, ∏ i, localMean p (exponent (R k) p)
        (fun a ↦ (w k i p : ℂ) ^ cappedValuation p (exponent (R k) p) (a + b i)) by
    simp_rw [modelMean_one_site]
    exact Finset.prod_comm]
  let f p := localMean p (exponent (R k) p) (localFactor p (exponent (R k) p) b (w k))
  let g p := ∏ i, localMean p (exponent (R k) p)
        (fun a ↦ (w k i p : ℂ) ^ cappedValuation p (exponent (R k) p) (a + b i))
  change ‖(∏ p ∈ P k, f p) - ∏ p ∈ P k, g p‖ ≤ ∑ p ∈ P k, ‖f p - g p‖
  apply product_difference
  · intro p hp
    exact norm_localMean_le (hPrime hp).pos _ (fun a ↦ (localFactor_norm _ _ _ _ a).le)
  · intro p hp
    dsimp only [g]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      (fun _ _ ↦ norm_localMean_le (hPrime hp).pos _ (fun a ↦ by simp [norm_pow]))

private theorem norm_dyadicMean_le (X : ℝ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖dyadicMean X f‖ ≤ 1 := by
  let s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  change ‖(∑ n ∈ s, f n) / (s.card : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_natCast]
  by_cases hs : s.card = 0
  · simp [hs]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hs)).mpr
    simpa using (norm_sum_le s f).trans (Finset.sum_le_sum (fun n _ ↦ hf n))

private theorem norm_modelMean_one_site_le {r : ℕ} (R : ℝ) (b : Fin r → ℤ)
    (w : Fin r → Phase) (i : Fin r) :
    ‖modelMean R (fun _ : Fin 1 ↦ b i) (fun _ ↦ w i)‖ ≤ 1 := by
  rw [modelMean_one_site, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ hp ↦
    norm_localMean_le (Finset.mem_filter.mp hp).2.pos _ (fun _ ↦ by simp [norm_pow]))

/-- Small-prime independence for completely multiplicative circle-valued rows. -/
theorem shiftedMeans {r : ℕ} (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → Phase)
    (hb : Function.Injective b) (hX : Tendsto X atTop atTop)
    (hs : ∀ k i (p : ℕ), p.Prime → cutoff (X k) < (p : ℝ) → w k i p = 1)
    (hw : ∀ i, Phase.PrimeConvergence (fun k ↦ w k i)) :
    Tendsto (fun k ↦
      dyadicMean (X k) (fun n ↦ ∏ i, (w k i).zeroExtend ((n : ℤ) + b i)) -
        ∏ i, dyadicMean (X k) (fun n ↦ (w k i).zeroExtend ((n : ℤ) + b i))) atTop (𝓝 0) := by
  let R k := cutoff (X k)
  let a (k : ℕ) (i : Fin r) := dyadicMean (X k) (fun n ↦ (w k i).zeroExtend ((n : ℤ) + b i))
  let m (k : ℕ) (i : Fin r) := modelMean (R k) (fun _ : Fin 1 ↦ b i) (fun _ ↦ w k i)
  have ha k i : ‖a k i‖ ≤ 1 := norm_dyadicMean_le _ _ (fun _ ↦ norm_zeroExtend_le_one _ _)
  have hm k i : ‖m k i‖ ≤ 1 := norm_modelMean_one_site_le _ b (w k) i
  have hmarg i : Tendsto (fun k ↦ a k i - m k i) atTop (𝓝 0) := by
    have h := comparison_uniform 1 (fun _ ↦ b i) (fun _ _ _ ↦ Subsingleton.elim _ _) X
      (fun k _ ↦ w k i) hX (fun k _ p hp hpR ↦ hs k i p hp hpR)
    simpa only [Fin.prod_univ_one, a, m, R, dyadicMean, uniformIntervalMean] using h
  have hproducts :
      Tendsto (fun k ↦ (∏ i, m k i) - ∏ i, a k i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm i : Tendsto (fun k ↦ ‖m k i - a k i‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev (m _ i) (a _ i)] using
        tendsto_zero_iff_norm_tendsto_zero.mp (hmarg i)
    have hsum : Tendsto (fun k ↦ ∑ i, ‖m k i - a k i‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hnorm i)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      product_difference Finset.univ (m k) (a k) (fun i _ ↦ hm k i) (fun i _ ↦ ha k i)) hsum
  have hjoint := comparison_uniform r b hb X w hX hs
  have hmodel := modelMean_difference b hb R w hw
  have h := (hjoint.add hmodel).add hproducts
  simp only [add_zero] at h
  refine h.congr (fun k ↦ ?_)
  let joint := dyadicMean (X k) (fun n ↦ ∏ i, (w k i).zeroExtend ((n : ℤ) + b i))
  change (joint - modelMean (R k) b (w k)) + (modelMean (R k) b (w k) - ∏ i, m k i) +
    ((∏ i, m k i) - ∏ i, a k i) = joint - ∏ i, a k i
  ring

/-- Equation (os:smallprimes), including arbitrary conjugated sites. -/
theorem independence : Spec.independence := by
  intro r b X w conjugate hb hX hs hw
  let v (k : ℕ) (i : Fin r) := if conjugate i then (w k i).conj else w k i
  have hv k i (n : ℤ) : (v k i).zeroExtend n =
      if conjugate i then star ((w k i).zeroExtend n) else (w k i).zeroExtend n := by
    by_cases hc : conjugate i
    · by_cases hn : 0 < n
      · simp [v, hc, Phase.zeroExtend_of_pos _ hn]
      · simp [v, hc, Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn)]
    · simp [v, hc]
  have hvs k i (p : ℕ) (hp : p.Prime) (hR : cutoff (X k) < (p : ℝ)) : v k i p = 1 := by
    by_cases hc : conjugate i <;> simp [v, hc, Phase.conj, hs k i p hp hR]
  have hvw i : Phase.PrimeConvergence (fun k ↦ v k i) := by
    intro p hp
    by_cases hc : conjugate i
    · simpa [v, hc, Phase.conj] using (hw i p hp).inv
    · simpa [v, hc] using hw i p hp
  simpa only [hv] using shiftedMeans b X v hb hX hvs hvw

end
end ShiftLimits.SmallPrimeIndependence
