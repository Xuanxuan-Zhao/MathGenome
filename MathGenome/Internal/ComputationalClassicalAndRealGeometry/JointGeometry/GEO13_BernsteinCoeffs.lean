import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BernsteinCoeffs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators Topology
open Filter MvPolynomial

noncomputable section

namespace JointGeometry.Bernstein

theorem fallingMoment : Specs.fallingMoment := by
  intro m s
  by_cases h : m < s
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun k hk => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) h)]
      simp
  · have hs : s ≤ m := by omega
    have split : m + 1 = s + (m - s + 1) := by omega
    conv_lhs => rw [split, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun k hk => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)]
      simp), zero_add]
    calc
      _ = ∑ k ∈ Finset.range (m - s + 1),
          ((m.descFactorial s : Polynomial ℝ) * Polynomial.X ^ s) *
            bernsteinPolynomial ℝ (m - s) k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hc : (s + k).descFactorial s * m.choose (s + k) =
            m.descFactorial s * (m - s).choose k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc,
            Nat.mul_comm ((s + k).choose s), Nat.choose_mul (by omega : s ≤ s + k),
            ← Nat.mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
            show s + k - s = k by omega]
        have hc' := congrArg (fun t : ℕ => (t : Polynomial ℝ)) hc
        push_cast at hc'
        simp only [bernsteinPolynomial, pow_add, show m - (s + k) = m - s - k by omega]
        calc
          _ = (((s + k).descFactorial s : Polynomial ℝ) * (m.choose (s + k) : Polynomial ℝ)) *
              (Polynomial.X ^ s * Polynomial.X ^ k * (1 - Polynomial.X) ^ (m - s - k)) := by ring
          _ = _ := by rw [hc']; ring
      _ = _ := by rw [← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]

private theorem powerMoment (m r : ℕ) :
    (∑ k : Fin (m + 1), Polynomial.C (((k : ℕ) : ℝ) / m) ^ r *
      bernsteinPolynomial ℝ m k) =
    ∑ s ∈ Finset.range (r + 1),
      Polynomial.C ((Nat.stirlingSecond r s : ℝ) * (m.descFactorial s : ℝ) / (m : ℝ) ^ r) *
        Polynomial.X ^ s := by
  rw [← Finset.sum_range (fun k : ℕ =>
    Polynomial.C ((k : ℝ) / m) ^ r * bernsteinPolynomial ℝ m k)]
  have hcast (k : ℕ) : (k : ℝ) ^ r =
      ∑ s ∈ Finset.range (r + 1), (Nat.stirlingSecond r s : ℝ) * k.descFactorial s := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k r
  have term (k : ℕ) : Polynomial.C ((k : ℝ) / m) ^ r * bernsteinPolynomial ℝ m k =
      ∑ s ∈ Finset.range (r + 1),
        Polynomial.C ((Nat.stirlingSecond r s : ℝ) * k.descFactorial s * ((m : ℝ) ^ r)⁻¹) *
          bernsteinPolynomial ℝ m k := by
    rw [← map_pow, div_pow, div_eq_mul_inv, hcast k, Finset.sum_mul, map_sum, Finset.sum_mul]
  simp_rw [term]
  rw [Finset.sum_comm]
  -- Separate the normalization and the Stirling coefficient from the moment sum.
  apply Finset.sum_congr rfl
  intro s hs
  calc
    _ = Polynomial.C ((Nat.stirlingSecond r s : ℝ) * ((m : ℝ) ^ r)⁻¹) *
        ∑ k ∈ Finset.range (m + 1), (k.descFactorial s : Polynomial ℝ) *
          bernsteinPolynomial ℝ m k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [map_mul, Polynomial.C_eq_natCast]
      ring
    _ = _ := by
      rw [fallingMoment m s]
      rw [div_eq_mul_inv]
      simp only [map_mul, Polynomial.C_eq_natCast]
      ring

theorem monomialFormula : Specs.monomialFormula := by
  classical
  intro ι _ d m hm
  rw [tensor]
  simp only [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, Finset.prod_mul_distrib.symm]
  rw [← Fintype.prod_sum (fun (i : ι) (k : Fin (m + 1)) =>
    C ((((k : ℕ) : ℝ) / m) ^ d i) *
      Polynomial.aeval (X i) (bernsteinPolynomial ℝ m k))]
  apply Finset.prod_congr rfl
  intro i hi
  have e := congrArg (Polynomial.aeval (X i : MvPolynomial ι ℝ)) (powerMoment m (d i))
  simpa only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_eq] using e


/-- The grid formula is linear in the sampled polynomial. -/
def tensorLinear {ι : Type*} [Fintype ι] (m : ℕ) :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun := tensor m
  map_add' p q := by
    classical
    simp only [tensor, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a p := by
    classical
    simp only [RingHom.id_apply, tensor, eval_C, map_mul, mul_assoc,
      ← Finset.mul_sum, smul_eq_C_mul]

private theorem tensor_support_sum {ι : Type*} [Fintype ι] (m : ℕ) (h : MvPolynomial ι ℝ) :
    tensor m h =
      ∑ d ∈ h.support, h.coeff d • tensor m (monomial d 1) := by
  classical
  change tensorLinear m h =
    ∑ d ∈ h.support, h.coeff d • tensorLinear m (monomial d 1)
  conv_lhs => rw [h.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

private theorem monomial_bound {ι : Type} [Fintype ι] (d : ι →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (i : ι) :
    (tensor m (monomial d 1)).degreeOf i ≤ d i := by
  classical
  rw [monomialFormula d hm]
  apply (degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ j : ι, if j = i then d i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply (degreeOf_sum_le _ _ _).trans
      apply Finset.sup_le
      intro s hs
      apply (degreeOf_C_mul_le _ _ _).trans
      by_cases hij : j = i
      · subst j
        simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      · simp only [hij, ite_false]
        apply (degreeOf_pow_le _ _ _).trans
        simp [degreeOf_X, Ne.symm hij]
    _ = _ := by simp

theorem coordinateBound : Specs.coordinateBound := by
  intro ι _ h m hm i
  rw [tensor_support_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [smul_eq_C_mul]
  exact (degreeOf_C_mul_le _ _ _).trans
    ((monomial_bound d hm i).trans (le_degreeOf_of_mem_support i hd))

private theorem normalizedMomentLimit (r s : ℕ) (hs : s ≤ r) :
    Tendsto (fun m : ℕ => (Nat.stirlingSecond r s : ℝ) * m.descFactorial s / (m : ℝ) ^ r)
      atTop (𝓝 (if s = r then 1 else 0)) := by
  have invLimit : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have productLimit : Tendsto
      (fun m : ℕ => ∏ i ∈ Finset.range s, (1 - (i : ℝ) * (m : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using (tendsto_finsetProd (Finset.range s)
      (fun i _ => (tendsto_const_nhds (x := (1 : ℝ))).sub (invLimit.const_mul (i : ℝ))))
  have mainLimit := (productLimit.mul (invLimit.pow (r - s))).const_mul (Nat.stirlingSecond r s : ℝ)
  have eqEventually :
      (fun m : ℕ => (Nat.stirlingSecond r s : ℝ) *
          ((∏ i ∈ Finset.range s, (1 - (i : ℝ) * (m : ℝ)⁻¹)) * ((m : ℝ)⁻¹) ^ (r - s))) =ᶠ[atTop]
      (fun m : ℕ => (Nat.stirlingSecond r s : ℝ) * m.descFactorial s / (m : ℝ) ^ r) := by
    filter_upwards [eventually_ge_atTop (max s 1)] with m hm
    have hm₁ : (m : ℝ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by omega)
    have hp : (∏ i ∈ Finset.range s, (1 - (i : ℝ) * (m : ℝ)⁻¹)) =
        (m.descFactorial s : ℝ) / (m : ℝ) ^ s := by
      have hpow : (m : ℝ) ^ s = ∏ _ ∈ Finset.range s, (m : ℝ) := by simp
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow,
        ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
      rw [Nat.cast_sub him, div_eq_mul_inv, sub_mul, mul_inv_cancel₀ hm₁]
    rw [hp, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, mul_assoc (m.descFactorial s : ℝ),
      ← pow_add, Nat.add_sub_of_le hs, inv_pow]
    ring
  have limitEq : (Nat.stirlingSecond r s : ℝ) * (1 * (0 : ℝ) ^ (r - s)) =
      if s = r then 1 else 0 := by
    split_ifs with he
    · subst s
      simp [Nat.stirlingSecond_self]
    · rw [zero_pow (by omega : r - s ≠ 0), mul_zero, mul_zero]
  rw [← limitEq]
  exact mainLimit.congr' eqEventually


private theorem monomial_linear_limit {ι : Type} [Fintype ι] (d : ι →₀ ℕ)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) :
    Tendsto (fun m => L (tensor m (monomial d 1))) atTop (𝓝 (L (monomial d 1))) := by
  classical
  let box := Fintype.piFinset (fun i : ι => Finset.range (d i + 1))
  let a (m : ℕ) (i : ι) (s : ℕ) : ℝ :=
    (Nat.stirlingSecond (d i) s : ℝ) * (m.descFactorial s : ℝ) / (m : ℝ) ^ d i
  let q (k : ι → ℕ) : MvPolynomial ι ℝ := ∏ i, X i ^ k i
  have expand {m : ℕ} (hm : 0 < m) :
      L (tensor m (monomial d 1)) =
        ∑ k ∈ box, (∏ i, a m i (k i)) * L (q k) := by
    rw [monomialFormula d hm, Finset.prod_univ_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have limit := tendsto_finsetSum box (fun k hk =>
    (tendsto_finsetProd Finset.univ (fun i _ =>
      normalizedMomentLimit (d i) (k i)
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i))))).mul_const
      (L (q k)))
  have collapse :
      (∑ k ∈ box, (∏ i, if k i = d i then (1 : ℝ) else 0) * L (q k)) =
        L (monomial d 1) := by
    have hd : (d : ι → ℕ) ∈ box := Fintype.mem_piFinset.mpr (by simp)
    rw [Finset.sum_eq_single_of_mem _ hd]
    · have hq : q d = monomial d 1 := by
        change (∏ i, X i ^ d i) = monomial d 1
        rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [hq]
    · intro k _ hkd
      have hex : ∃ i, k i ≠ d i := by
        by_contra! hn
        exact hkd (funext hn)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  rw [← collapse]
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  exact (expand hm).symm

theorem linearLimit : Specs.linearLimit := by
  intro ι _ h L
  classical
  have expand (m : ℕ) :
      L (tensor m h) = ∑ d ∈ h.support, h.coeff d * L (tensor m (monomial d 1)) := by
    simp only [tensor_support_sum m h, map_sum, map_smul, smul_eq_mul]
  have limit := tendsto_finsetSum h.support (fun d _ =>
    (monomial_linear_limit d L).const_mul (h.coeff d))
  have collapse : (∑ d ∈ h.support, h.coeff d * L (monomial d 1)) = L h := by
    conv_rhs => rw [h.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [← collapse]
  exact limit.congr (fun m => (expand m).symm)

theorem coefficientLimit : Specs.coefficientLimit := by
  intro ι _ h d
  exact linearLimit h (lcoeff ℝ d)

theorem affineLimit : Specs.affineLimit := by
  intro ι κ _ _ h b A L
  dsimp
  exact linearLimit h (L.comp (aeval (fun i => C (b i) + ∑ j, C (A i j) * X j)).toLinearMap)

end JointGeometry.Bernstein
