import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ShiftSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormFiber
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace LocalUniformity.ShiftSeries

open Polynomial
open scoped BigOperators

noncomputable section

abbrev eta : ShiftSeriesSpec.etaType := @ShiftSeriesSpec.eta
abbrev series : ShiftSeriesSpec.seriesType := @ShiftSeriesSpec.series
abbrev L : ShiftSeriesSpec.polynomialType := @ShiftSeriesSpec.L
abbrev logCoeff : ShiftSeriesSpec.coefficientType := @ShiftSeriesSpec.logCoeff
abbrev normSum : ShiftSeriesSpec.coefficientType := @ShiftSeriesSpec.normSum
abbrev irreducibleSum : ShiftSeriesSpec.coefficientType := @ShiftSeriesSpec.irreducibleSum

open ShiftSeriesSpec (monicPolynomials degreeSum shiftProduct)

variable {p v : ℕ} [Fact p.Prime]

private theorem mem_monicPolynomials {F : (ZMod p)[X]} {d : ℕ} :
    F ∈ monicPolynomials p d ↔ F.Monic ∧ F.natDegree = d := by
  classical
  simp [monicPolynomials]

private theorem degreeSum_zero (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) : degreeSum χ a s 0 = 1 := by
  classical
  have h : monicPolynomials p 0 = {1} := by
    ext F
    simp only [mem_monicPolynomials, Finset.mem_singleton]
    exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, by rintro rfl; simp⟩
  rw [degreeSum, h, Finset.sum_singleton]
  unfold ShiftSeriesSpec.eta
  simp

/-- Division by the nodal polynomial gives the monic quotient.
Interpolation recovers the remainder from its values at the nodes. -/
private def monicEvalEquiv (a : Fin v → ZMod p) (ha : Function.Injective a)
    {d : ℕ} (hd : v ≤ d) :
    ↥(monicPolynomials p (d-v) ×ˢ (Finset.univ : Finset (Fin v → ZMod p))) ≃
      ↥(monicPolynomials p d) := by
  classical
  let M := Lagrange.nodal Finset.univ a
  let R := Lagrange.interpolate Finset.univ a
  have hm : M.Monic := Lagrange.nodal_monic ..
  have hM : M.degree = v := by simp [M, Lagrange.degree_nodal]
  have hm' : M.natDegree = v := natDegree_eq_of_degree_eq_some hM
  have hR (y : Fin v → ZMod p) : (R y).degree < M.degree := by
    simpa only [hM, Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt y (s := Finset.univ) ha.injOn
  have hE (y : Fin v → ZMod p) (i : Fin v) :
      (R y).eval (a i) = y i :=
    Lagrange.eval_interpolate_at_node y ha.injOn (Finset.mem_univ i)
  have hZ (i : Fin v) : M.eval (a i) = 0 :=
    Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  have hEmul (Q : (ZMod p)[X]) (y : Fin v → ZMod p) (i : Fin v) :
      (R y + M * Q).eval (a i) = y i := by
    rw [eval_add, eval_mul, hZ, zero_mul, add_zero, hE]
  have hdeg (Q : (ZMod p)[X]) (hQ : Q.Monic) (hq : Q.natDegree = d-v) :
      (M * Q).degree = d := by
    rw [degree_eq_natDegree (hm.mul hQ).ne_zero, natDegree_mul hm.ne_zero hQ.ne_zero,
      hm', hq, Nat.add_sub_of_le hd]
  refine
    { toFun := fun ⟨⟨Q,y⟩, h⟩ => ⟨R y + M * Q, ?_⟩
      invFun := fun ⟨F, h⟩ => ⟨(F /ₘ M, fun i => F.eval (a i)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨hQ, hq⟩ := mem_monicPolynomials.mp (Finset.mem_product.mp h).1
    have hlt := (hR y).trans_le (show M.degree ≤ (M * Q).degree by
      rw [hM, hdeg Q hQ hq]
      exact_mod_cast hd)
    exact mem_monicPolynomials.mpr ⟨(hm.mul hQ).add_of_right hlt, by
      rw [natDegree_add_eq_right_of_degree_lt hlt]
      exact natDegree_eq_of_degree_eq_some (hdeg Q hQ hq)⟩
  · obtain ⟨hF, hf⟩ := mem_monicPolynomials.mp h
    refine Finset.mem_product.mpr ⟨mem_monicPolynomials.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
    · have hle : M.degree ≤ F.degree := by
        rw [hM, degree_eq_natDegree (Monic.ne_zero hF), hf]
        exact_mod_cast hd
      rw [Monic, leadingCoeff_divByMonic_of_monic hm hle, hF.leadingCoeff]
    · rw [natDegree_divByMonic _ hm, hf, hm']
  · rintro ⟨⟨Q,y⟩,h⟩
    apply Subtype.ext
    apply Prod.ext
    · exact (div_modByMonic_unique Q (R y) hm ⟨rfl, hR y⟩).1
    · funext i
      exact hEmul Q y i
  · rintro ⟨F,h⟩
    apply Subtype.ext
    change R (fun i => F.eval (a i)) + M * (F /ₘ M) = F
    have heq : F %ₘ M = R (fun i => F.eval (a i)) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ ha.injOn
      · simpa only [Finset.card_univ, Fintype.card_fin, hM] using degree_modByMonic_lt F hm
      · intro i _
        rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hZ, zero_mul, sub_zero]
    rw [← heq, modByMonic_add_div]

private theorem degreeSum_eq_zero (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (hv : 0 < v) (a : Fin v → ZMod p) (ha : Function.Injective a)
    (s : Fin v → Bool) {d : ℕ} (hd : v ≤ d) : degreeSum χ a s d = 0 := by
  classical
  let c (i : Fin v) : DirichletCharacter ℂ p := if s i then χ else χ⁻¹
  have hc (i : Fin v) : c i ≠ 1 := by
    dsimp [c]
    split <;> simp_all
  let e := monicEvalEquiv a ha hd
  let R := Lagrange.interpolate Finset.univ a
  have he (Q : (ZMod p)[X]) (y : Fin v → ZMod p) (h : (Q,y) ∈
      (monicPolynomials p (d-v) ×ˢ (Finset.univ : Finset (Fin v → ZMod p)))) :
      ShiftSeriesSpec.eta χ a s (e ⟨(Q,y),h⟩).val = ∏ i, c i (y i) := by
    change ShiftSeriesSpec.eta χ a s
      (R y + Lagrange.nodal Finset.univ a * Q) = _
    unfold ShiftSeriesSpec.eta
    simp only [eval_add, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ _),
      zero_mul, add_zero, R, Lagrange.eval_interpolate_at_node _ ha.injOn (Finset.mem_univ _), c]
  have hprod : (∑ y : Fin v → ZMod p, ∏ i, c i (y i)) = 0 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hv⟩ : Fin v))
      (MulChar.sum_eq_zero_of_ne_one (hc ⟨0,hv⟩))
  unfold degreeSum
  rw [← Finset.sum_coe_sort]
  have hsum := Fintype.sum_equiv e (fun x => ∏ i, c i (x.val.2 i))
    (fun x => ShiftSeriesSpec.eta χ a s x.val) (fun ⟨⟨Q,y⟩,h⟩ => (he Q y h).symm)
  rw [← hsum]
  change (∑ x : ↥(monicPolynomials p (d-v) ×ˢ (Finset.univ : Finset (Fin v → ZMod p))),
    (fun q : (ZMod p)[X] × (Fin v → ZMod p) => ∏ i, c i (q.2 i)) x.val) = 0
  rw [Finset.sum_coe_sort _ (fun q : (ZMod p)[X] × (Fin v → ZMod p) =>
    ∏ i, c i (q.2 i)), Finset.sum_product]
  simp [hprod]

theorem polynomial : ShiftSeriesSpec.polynomialStatement := by
  intro p v hp hv χ hχ a ha s
  classical
  have hcoeff (n : ℕ) : (ShiftSeriesSpec.L χ a s).coeff n =
      if n < v then degreeSum χ a s n else 0 := by
    simp [ShiftSeriesSpec.L, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Polynomial.coeff_coe, hcoeff, ShiftSeriesSpec.series, PowerSeries.coeff_mk]
    split
    · rfl
    · exact (degreeSum_eq_zero χ hχ hv a ha s (by omega)).symm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hcoeff, ite_eq_right (by omega)]
  · rw [← coeff_zero_eq_eval_zero, hcoeff, ite_eq_left hv, degreeSum_zero]

private theorem prime_ge_three_of_nonprincipal (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    3 ≤ p := by
  have hp := (inferInstance : Fact p.Prime).out.two_le
  by_contra hn
  have h2 : p = 2 := by omega
  subst p
  apply hχ
  apply MulChar.ext'
  intro x
  have hx : x = 0 ∨ x = 1 := by
    have h : x.val < 2 := ZMod.val_lt x
    have hh : x.val = 0 ∨ x.val = 1 := by omega
    rcases hh with h | h
    · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
    · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one'' (by decide)).symm))
  rcases hx with rfl | rfl
  · exact (MulChar.map_zero χ).trans (MulChar.map_zero (1 : DirichletCharacter ℂ 2)).symm
  · exact (map_one χ).trans (map_one (1 : DirichletCharacter ℂ 2)).symm

private theorem shiftFactor_ne_zero (b : ZMod p) : C b - X ≠ 0 := by
  rw [← neg_sub, neg_ne_zero]
  exact X_sub_C_ne_zero b

private theorem shiftProduct_natDegree (a : Fin v → ZMod p) (s : Fin v → Bool) :
    (shiftProduct a s).natDegree = (Finset.univ.filter (fun i => s i)).card := by
  unfold shiftProduct
  rw [natDegree_prod _ _ (fun i _ => shiftFactor_ne_zero (a i))]
  have hf (i : Fin v) : (C (a i) - X).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  simp_rw [hf]
  simp

private theorem shiftProduct_coprime (a : Fin v → ZMod p) (ha : Function.Injective a)
    (s : Fin v → Bool) : IsCoprime (shiftProduct a s) (shiftProduct a fun i => !s i) := by
  unfold shiftProduct
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  have hij : i ≠ j := by
    rintro rfl
    simp_all
  rw [show C (a i) - X = -(X - C (a i)) by rw [neg_sub],
    show C (a j) - X = -(X - C (a j)) by rw [neg_sub], IsCoprime.neg_left_iff,
    IsCoprime.neg_right_iff]
  exact pairwise_coprime_X_sub_C ha hij

private theorem shiftProduct_eval_ne_zero (a : Fin v → ZMod p) (ha : Function.Injective a)
    (s : Fin v → Bool) (i : Fin v) (hi : s i = false) :
    (shiftProduct a s).eval (a i) ≠ 0 := by
  unfold shiftProduct
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_sub, eval_C, eval_X]
  apply sub_ne_zero.mpr
  intro h
  have e := ha h
  subst j
  simp_all

private theorem shiftProduct_simple (a : Fin v → ZMod p) (ha : Function.Injective a)
    (s : Fin v → Bool) (i : Fin v) (hi : s i = true) :
    (shiftProduct a s).rootMultiplicity (a i) = 1 ∧
    (shiftProduct a (fun j => !s j)).eval (a i) ≠ 0 := by
  refine ⟨?_, shiftProduct_eval_ne_zero a ha _ i (by simp [hi])⟩
  unfold shiftProduct
  let T := Finset.univ.filter (fun j : Fin v => s j)
  let P := ∏ j ∈ T.erase i, (C (a j) - X)
  have hit : i ∈ T := by simp [T, hi]
  have he : P.eval (a i) ≠ 0 := by
    dsimp only [P]
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simp only [eval_sub, eval_C, eval_X]
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (ha h))
  have hp' : P ≠ 0 := fun h => he (by simp [h])
  change (∏ j ∈ T, (C (a j) - X)).rootMultiplicity (a i) = 1
  rw [← Finset.mul_prod_erase T _ hit, rootMultiplicity_mul
    (mul_ne_zero (shiftFactor_ne_zero (a i)) hp'),
    rootMultiplicity_eq_zero (p := P) he, add_zero]
  have hdegree : (C (a i) - (X : (ZMod p)[X])).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  apply le_antisymm
  · have hd := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (C (a i) - X) (a i))
      (shiftFactor_ne_zero (a i))
    simpa [natDegree_pow, natDegree_X_sub_C, hdegree] using hd
  · apply (le_rootMultiplicity_iff (shiftFactor_ne_zero (a i))).mpr
    simp only [pow_one]
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]

private theorem shiftProduct_degree_add (a : Fin v → ZMod p) (s : Fin v → Bool) :
    (shiftProduct a s).natDegree + (shiftProduct a fun i => !s i).natDegree = v := by
  simp_rw [shiftProduct_natDegree]
  convert Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
    (fun i => s i = true) using 1 <;> simp

private theorem normSum_bound (p v : ℕ) [Fact p.Prime] (hv : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
      ∀ (a : Fin v → ZMod p), Function.Injective a → ∀ (s : Fin v → Bool)
        (n : ℕ), 0 < n → ‖ShiftSeriesSpec.normSum χ a s n‖ ≤ C * Real.sqrt (p ^ n : ℕ) := by
  classical
  by_cases hp : 3 ≤ p
  · obtain ⟨C, hC, est⟩ := NormFiber.fiberEstimate p hp v
    refine ⟨p * C, by positivity, ?_⟩
    intro χ hχ a ha s n hn
    let A := shiftProduct a s
    let B := shiftProduct a (fun i => !s i)
    have hsimple : ∃ b : ZMod p, (A.rootMultiplicity b = 1 ∧ B.eval b ≠ 0) ∨
        (B.rootMultiplicity b = 1 ∧ A.eval b ≠ 0) := by
      let i : Fin v := ⟨0,hv⟩
      refine ⟨a i, ?_⟩
      cases hs : s i with
      | true => exact Or.inl (shiftProduct_simple a ha s i hs)
      | false =>
        apply Or.inr
        have h := shiftProduct_simple a ha (fun j => !s j) i (by simp [hs])
        simpa [A, B] using h
    let T := (Finset.univ : Finset (ZMod p)).erase 0
    let R := NormFiberSpec.regularPoints (n := n) A B
    let f (x : GaloisField p n) := Algebra.norm (ZMod p) (aeval x A / aeval x B)
    have hx (x : GaloisField p n) (hx : x ∈ R) : f x ∈ T := by
      have hreg : aeval x A * aeval x B ≠ 0 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_erase.mpr ⟨Algebra.norm_ne_zero_iff.mpr
        (div_ne_zero (left_ne_zero_of_mul hreg) (right_ne_zero_of_mul hreg)), Finset.mem_univ _⟩
    have hsum : ShiftSeriesSpec.normSum χ a s n =
        ∑ b ∈ T, ((NormFiberSpec.fiber (n := n) A B b).card : ℂ) * χ b := by
      change ∑ x ∈ R, χ (f x) = _
      rw [← Finset.sum_fiberwise_of_maps_to hx]
      apply Finset.sum_congr rfl
      intro b hb
      change (∑ x ∈ R.filter (fun x => f x = b), χ (f x)) = _
      calc
        _ = ∑ _x ∈ R.filter (fun x => f x = b), χ b := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by simp [NormFiberSpec.fiber, R, f, nsmul_eq_mul]
    have hzero : ∑ b ∈ T, χ b = 0 := by
      have hh := (Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) (fun b => χ b)
        (Finset.mem_univ 0)).trans (MulChar.sum_eq_zero_of_ne_one hχ)
      rw [MulChar.map_zero, add_zero] at hh
      exact hh
    let μ : ℝ := (p ^ n : ℕ) / ((p : ℝ) - 1)
    have he (b : ZMod p) (hb : b ∈ T) :
        |((NormFiberSpec.fiber (n := n) A B b).card : ℝ) - μ| ≤ C * Real.sqrt (p ^ n : ℕ) :=
      est n hn A B (shiftProduct_degree_add a s) (shiftProduct_coprime a ha s) hsimple b
        (Finset.mem_erase.mp hb).1
    have hc : (T.card : ℝ) ≤ p := by
      exact_mod_cast (Finset.card_le_univ T).trans_eq (ZMod.card p)
    rw [hsum, show (∑ b ∈ T, ((NormFiberSpec.fiber (n := n) A B b).card : ℂ) * χ b) =
        ∑ b ∈ T, (((NormFiberSpec.fiber (n := n) A B b).card : ℂ) - (μ : ℂ)) * χ b by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]]
    calc
      _ ≤ ∑ b ∈ T, ‖(((NormFiberSpec.fiber (n := n) A B b).card : ℂ) - (μ : ℂ)) * χ b‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _b ∈ T, C * Real.sqrt (p ^ n : ℕ) := by
        apply Finset.sum_le_sum
        intro b hb
        rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one b)).trans (he b hb)
      _ = (T.card : ℝ) * (C * Real.sqrt (p ^ n : ℕ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by rw [mul_assoc]; gcongr
  · refine ⟨0, le_rfl, ?_⟩
    intro χ hχ
    exact (hp (prime_ge_three_of_nonprincipal χ hχ)).elim

private def fieldNorm (p n : ℕ) [Fact p.Prime] : GaloisField p n →*₀ ZMod p :=
  { Algebra.norm (ZMod p) with map_zero' := Algebra.norm_zero }

private theorem norm_character_at_root {n : ℕ} (hn : 0 < n)
    (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p) (s : Fin v → Bool)
    {P : (ZMod p)[X]} (hP : P.Monic) (hiP : Irreducible P)
    {x : GaloisField p n} (hx : aeval x P = 0) :
    χ (Algebra.norm (ZMod p) (aeval x (shiftProduct a s) /
      aeval x (shiftProduct a (fun i => !s i)))) =
        ShiftSeriesSpec.eta χ a s P ^ (n / P.natDegree) := by
  classical
  let k := n / P.natDegree
  let N := fieldNorm p n
  change χ (N (_ / _)) = _
  rw [map_div₀ N]
  change χ.toMonoidWithZeroHom (_ / _) = _
  rw [map_div₀ χ.toMonoidWithZeroHom, div_eq_mul_inv]
  change χ (N (aeval x (shiftProduct a s))) * (χ (N (aeval x (shiftProduct a fun i => !s i))))⁻¹ = _
  have hpart (t : Fin v → Bool) :
      χ (N (aeval x (shiftProduct a t))) =
        ∏ i ∈ Finset.univ.filter (fun i => t i), χ (P.eval (a i)) ^ k := by
    unfold shiftProduct
    simp only [map_prod, map_sub, aeval_C, aeval_X]
    apply Finset.prod_congr rfl
    intro i hi
    change χ (Algebra.norm (ZMod p) (algebraMap (ZMod p) (GaloisField p n) (a i) - x)) = _
    rw [NormFiber.normSubRoot p n hn P hP hiP x hx, map_pow]
  rw [hpart, hpart, ← Finset.prod_inv_distrib]
  unfold ShiftSeriesSpec.eta
  rw [← Finset.prod_pow]
  let f (i : Fin v) := (if s i then χ else χ⁻¹) (P.eval (a i)) ^ k
  change _ = ∏ i, f i
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => s i = true) f]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [f, (Finset.mem_filter.mp hi).2]
  · have ht : Finset.univ.filter (fun i => !s i) =
        Finset.univ.filter (fun i => ¬ s i = true) := by ext i; simp
    rw [ht]
    apply Finset.prod_congr rfl
    intro i hi
    simp [f, (Finset.mem_filter.mp hi).2, MulChar.inv_apply_eq_inv', inv_pow]

/-- Group the extension-field points by their monic minimal polynomials.
Points excluded from the regular locus contribute zero to the sum over the whole field. -/
private theorem normSum_eq_irreducibleSum {n : ℕ} (hn : 0 < n)
    (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p) (s : Fin v → Bool) :
    ShiftSeriesSpec.normSum χ a s n = ShiftSeriesSpec.irreducibleSum χ a s n := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  let A := shiftProduct a s
  let B := shiftProduct a (fun i => !s i)
  let R := NormFiberSpec.regularPoints (n := n) A B
  let g (x : GaloisField p n) := χ (Algebra.norm (ZMod p) (aeval x A / aeval x B))
  let D := (Finset.Icc 1 n).filter (· ∣ n)
  let T (d : ℕ) := (monicPolynomials p d).filter Irreducible
  let m (x : GaloisField p n) := minpoly (ZMod p) x
  let f (x : GaloisField p n) : Σ _ : ℕ, (ZMod p)[X] := ⟨(m x).natDegree, m x⟩
  have hreg : ShiftSeriesSpec.normSum χ a s n = ∑ x, g x := by
    change ∑ x ∈ R, g x = _
    apply Finset.sum_subset (Finset.subset_univ R)
    intro x _ hx
    have h : aeval x A = 0 ∨ aeval x B = 0 := by
      have h : aeval x A * aeval x B = 0 := by
        by_contra h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact mul_eq_zero.mp h
    change χ (fieldNorm p n (aeval x A / aeval x B)) = 0
    rcases h with h | h <;> simp [h, MulChar.map_zero]
  have hmaps (x : GaloisField p n) (_ : x ∈ Finset.univ) : f x ∈ D.sigma T := by
    have hx : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
    have hpos : 0 < (m x).natDegree := minpoly.natDegree_pos hx
    have hdvd : (m x).natDegree ∣ n := (NormFiber.frobeniusPeriod p n hn x n).mp (by
      rw [← GaloisField.card p n hn.ne', Nat.card_eq_fintype_card]
      exact FiniteField.pow_card x)
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_dvd hn hdvd⟩, hdvd⟩,
       Finset.mem_filter.mpr ⟨mem_monicPolynomials.mpr ⟨minpoly.monic hx, rfl⟩,
         minpoly.irreducible hx⟩⟩
  rw [hreg, ← Finset.sum_fiberwise_of_maps_to hmaps]
  change _ = ∑ d ∈ D, ∑ P ∈ T d, (d : ℂ) * ShiftSeriesSpec.eta χ a s P ^ (n / d)
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨hM, hDeg⟩ := mem_monicPolynomials.mp (Finset.mem_filter.mp hP).1
  have hI := (Finset.mem_filter.mp hP).2
  have hroot (x : GaloisField p n) : f x = ⟨d,P⟩ ↔ aeval x P = 0 := by
    constructor
    · intro h
      have he : m x = P := by
        cases h
        rfl
      rw [← he]
      exact minpoly.aeval _ _
    · intro hx
      have he : m x = P := (minpoly.eq_of_irreducible_of_monic hI hx hM).symm
      change f x = (⟨d,P⟩ : Σ _ : ℕ, (ZMod p)[X])
      dsimp only [f]
      rw [he, hDeg]
  have hs : (Finset.univ.filter (fun x => f x = ⟨d,P⟩)) =
      (P.rootSet (GaloisField p n)).toFinset := by
    ext x
    simp [hroot x, mem_rootSet_of_ne hI.ne_zero]
  have hcard : ((P.rootSet (GaloisField p n)).toFinset).card = d := by
    rw [← Set.ncard_eq_toFinset_card', NormFiber.irreducibleRootCount p n hn P hI, hDeg,
      ite_eq_left (Finset.mem_filter.mp hd).2]
  change ∑ x ∈ Finset.univ.filter (fun x => f x = ⟨d,P⟩), g x = _
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x => f x = ⟨d,P⟩),
        ShiftSeriesSpec.eta χ a s P ^ (n / d) := by
      apply Finset.sum_congr rfl
      intro x hx
      have ht := norm_character_at_root hn χ a s hM hI
        ((hroot x).mp (Finset.mem_filter.mp hx).2)
      simpa [g, A, B, hDeg] using ht
    _ = _ := by rw [hs]; simp [hcard, nsmul_eq_mul]

private theorem polynomial_tsum (P : ℂ[X]) (z : ℂ) :
    (∑' j, P.coeff j * z ^ j) = P.eval z := by
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1)), eval_eq_sum_range]
  intro j hj
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), zero_mul]

private theorem summable_polynomial_norm (P : ℂ[X]) (z : ℂ) :
    Summable (fun j => ‖P.coeff j * z ^ j‖) :=
  summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun j hj => by
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), zero_mul, norm_zero]

private theorem polynomial_mul_series_tsum (P : ℂ[X]) (S : PowerSeries ℂ) (z : ℂ)
    (hs : Summable fun j => ‖PowerSeries.coeff j S * z ^ j‖) :
    (∑' j, PowerSeries.coeff j ((P : PowerSeries ℂ) * S) * z ^ j) =
      P.eval z * ∑' j, PowerSeries.coeff j S * z ^ j := by
  rw [← polynomial_tsum P z, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_polynomial_norm P z) hs]
  refine tsum_congr fun j => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add, coeff_coe]
  ring

/-- Cancel all but one copy of the root factor in the formal identity.
The Cauchy product then evaluates the resulting identity at the proposed root. -/
private theorem polynomial_eval_ne_zero_of_log_summable (P : ℂ[X]) (hP : P.eval 0 = 1)
    (S : PowerSeries ℂ)
    (hS : (P : PowerSeries ℂ) * S = ((X * P.derivative : ℂ[X]) : PowerSeries ℂ))
    (z : ℂ) (hsum : Summable fun j => ‖PowerSeries.coeff j S * z ^ j‖) : P.eval z ≠ 0 := by
  classical
  intro hroot
  have hz : z ≠ 0 := by
    intro h
    rw [h, hP] at hroot
    exact one_ne_zero hroot
  have hp : P ≠ 0 := by
    intro h
    rw [h, eval_zero] at hP
    exact zero_ne_one hP
  let U : ℂ[X] := X - C z
  have hu : U ≠ 0 := X_sub_C_ne_zero z
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    ((rootMultiplicity_pos hp).mpr hroot).ne'
  let Q := P /ₘ U ^ (m + 1)
  have hQ : Q.eval z ≠ 0 := by
    simpa only [Q, U, hm] using eval_divByMonic_pow_rootMultiplicity_ne_zero z hp
  have hfac : P = U ^ (m + 1) * Q := by
    simpa only [Q, U, hm] using (pow_mul_divByMonic_rootMultiplicity_eq P z).symm
  let W := X * (C (m + 1 : ℂ) * Q + U * Q.derivative)
  have hderiv : X * P.derivative = U ^ m * W := by
    rw [hfac, derivative_mul, derivative_pow_succ, show U.derivative = 1 by simp [U]]
    simp only [W, mul_one, pow_succ]
    ring
  have hcan : ((U * Q : ℂ[X]) : PowerSeries ℂ) * S = ↑W := by
    have hpow : (↑(U ^ m) : PowerSeries ℂ) ≠ 0 := by
      rw [← coe_zero, ne_eq, coe_inj]
      exact pow_ne_zero _ hu
    apply mul_left_cancel₀ hpow
    rw [← mul_assoc, ← coe_mul, ← mul_assoc, ← pow_succ, ← hfac, hS, ← coe_mul, hderiv]
  have heval := polynomial_mul_series_tsum (U * Q) S z hsum
  rw [hcan] at heval
  simp only [coeff_coe, polynomial_tsum, eval_mul, U, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, W, eval_add, add_zero] at heval
  exact (mul_ne_zero hz (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) hQ)) heval

private theorem logDerivativeSeries_bound_zeroFree (P : ℂ[X]) (hP : P.eval 0 = 1)
    {r : ℝ} (hr : 0 < r) (S : PowerSeries ℂ)
    (hS : (P : PowerSeries ℂ) * S = ((X * P.derivative : ℂ[X]) : PowerSeries ℂ))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖PowerSeries.coeff n S‖ ≤ C * r ^ n)
    (z : ℂ) (hz : ‖z‖ < r⁻¹) : P.eval z ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := hbound
  apply polynomial_eval_ne_zero_of_log_summable P hP S hS z
  rw [← summable_nat_add_iff 1]
  have hlt : r * ‖z‖ < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hr, one_div]
    exact hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    (((summable_geometric_of_lt_one (by positivity) hlt).mul_left C).comp_injective
      (fun _ _ h => Nat.add_right_cancel h : Function.Injective (fun i : ℕ => i + 1)))
  simp only [Function.comp_apply, norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _ (Nat.succ_pos _)) (by positivity)

private theorem eta_mul (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) (F G : (ZMod p)[X]) :
    ShiftSeriesSpec.eta χ a s (F * G) =
      ShiftSeriesSpec.eta χ a s F * ShiftSeriesSpec.eta χ a s G := by
  simp only [ShiftSeriesSpec.eta, eval_mul, map_mul, Finset.prod_mul_distrib]

private theorem eta_pow (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) (F : (ZMod p)[X]) (k : ℕ) :
    ShiftSeriesSpec.eta χ a s (F ^ k) = ShiftSeriesSpec.eta χ a s F ^ k := by
  simp only [ShiftSeriesSpec.eta, eval_pow, map_pow, Finset.prod_pow]

private def monicIrreducibles (p : ℕ) [Fact p.Prime] (d : ℕ) : Finset (ZMod p)[X] := by
  classical
  exact (monicPolynomials p d).filter Irreducible

private theorem mem_monicIrreducibles {P : (ZMod p)[X]} {d : ℕ} :
    P ∈ monicIrreducibles p d ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P := by
  classical
  simp only [monicIrreducibles, Finset.mem_filter, mem_monicPolynomials, and_assoc]

private def primeIndices (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Finset (Σ _ : ℕ, (ZMod p)[X]) :=
  (Finset.Icc 1 n).sigma (monicIrreducibles p)

private def powerIndices (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Finset ((Σ _ : ℕ, (ZMod p)[X]) × ℕ) :=
  (primeIndices p n ×ˢ Finset.Icc 1 n).filter fun q => q.1.1 * q.2 ≤ n

set_option maxHeartbeats 800000 in
open scoped Classical in
open UniqueFactorizationMonoid in
/-- A factor of multiplicity `m` contributes its degree for each of the powers 1 through `m`. -/
private theorem degree_eq_sum_power_divisors {F : (ZMod p)[X]} {n : ℕ}
    (hF : F.Monic) (hd : F.natDegree = n) :
    ∑ q ∈ powerIndices p n, (if q.1.2 ^ q.2 ∣ F then q.1.1 else 0) = n := by
  classical
  let M := normalizedFactors F
  have hmem (P : (ZMod p)[X]) : P ∈ M ↔ Irreducible P ∧ P.Monic ∧ P ∣ F :=
    Polynomial.mem_normalizedFactors_iff hF.ne_zero
  have hprod : M.prod = F := by
    simpa only [hF.leadingCoeff, map_one, one_mul] using leadingCoeff_mul_prod_normalizedFactors F
  have hdeg : (M.map natDegree).sum = n := by
    rw [← natDegree_multiset_prod_of_monic M (fun P hP => ((hmem P).mp hP).2.1), hprod, hd]
  have hcount {P : (ZMod p)[X]} (hm : P.Monic) (hi : Irreducible P) (k : ℕ) :
      P ^ k ∣ F ↔ k ≤ M.count P := by
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hF.ne_zero,
      (normalize_eq_self_iff_monic hm.ne_zero).mpr hm, Nat.cast_le]
  have hsum : (∑ P ∈ M.toFinset, P.natDegree * M.count P) = n := by
    simpa [nsmul_eq_mul, mul_comm] using (Finset.sum_multiset_map_count M natDegree).symm.trans hdeg
  unfold powerIndices
  rw [Finset.sum_filter, Finset.sum_product, primeIndices, Finset.sum_sigma]
  have hinner (d : ℕ) (hdn : d ∈ Finset.Icc 1 n) (P : (ZMod p)[X])
      (hP : P ∈ monicIrreducibles p d) :
      (∑ k ∈ Finset.Icc 1 n, if d * k ≤ n then if P ^ k ∣ F then d else 0 else 0) =
        d * M.count P := by
    obtain ⟨hm, hPd, hi⟩ := mem_monicIrreducibles.mp hP
    have hle (k : ℕ) (hk : P ^ k ∣ F) : d * k ≤ n := by
      have h := natDegree_le_of_dvd hk hF.ne_zero
      simpa [natDegree_pow, hPd, hd, mul_comm] using h
    have hb : M.count P ≤ n := by
      have hh := hle _ ((hcount hm hi _).mpr le_rfl)
      exact (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hdn).1).trans hh
    calc
      _ = ∑ k ∈ Finset.Icc 1 n, if k ≤ M.count P then d else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : P ^ k ∣ F
        · rw [ite_eq_left (hle k h), ite_eq_left h, ite_eq_left ((hcount hm hi k).mp h)]
        · simp [h, (hcount hm hi k).not.mp h]
      _ = _ := by
        rw [← Finset.sum_filter]
        have hh : (Finset.Icc 1 n).filter (· ≤ M.count P) = Finset.Icc 1 (M.count P) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [hh]
        simp [Nat.card_Icc, mul_comm]
  calc
    _ = ∑ d ∈ Finset.Icc 1 n, ∑ P ∈ monicIrreducibles p d, d * M.count P := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_congr rfl (hinner d hd)
    _ = ∑ q ∈ primeIndices p n, q.1 * M.count q.2 := by
      rw [primeIndices, Finset.sum_sigma]
    _ = ∑ P ∈ M.toFinset, P.natDegree * M.count P := by
      rw [← Finset.sum_filter_of_ne (s := primeIndices p n)
        (p := fun q => q.2 ∈ M.toFinset)
        (fun q hq hqn => Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
          (Nat.pos_of_ne_zero (fun h => hqn (by simp [h])))))]
      apply Finset.sum_bij (fun q _ => q.2)
      · intro q hq
        exact (Finset.mem_filter.mp hq).2
      · intro q hq r hr he
        obtain ⟨_, hqdeg, _⟩ := mem_monicIrreducibles.mp
          (Finset.mem_sigma.mp (Finset.mem_filter.mp hq).1).2
        obtain ⟨_, hrdeg, _⟩ := mem_monicIrreducibles.mp
          (Finset.mem_sigma.mp (Finset.mem_filter.mp hr).1).2
        cases q
        cases r
        simp_all
      · intro P hP
        obtain ⟨hi, hm, hf⟩ := (hmem P).mp (Multiset.mem_toFinset.mp hP)
        refine ⟨⟨P.natDegree, P⟩, Finset.mem_filter.mpr ⟨?_, hP⟩, rfl⟩
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi),
            hd ▸ natDegree_le_of_dvd hf hF.ne_zero⟩, mem_monicIrreducibles.mpr ⟨hm, rfl, hi⟩⟩
      · intro q hq
        obtain ⟨_, hqdeg, _⟩ := mem_monicIrreducibles.mp
          (Finset.mem_sigma.mp (Finset.mem_filter.mp hq).1).2
        rw [hqdeg]
    _ = n := hsum

open scoped Classical in
private theorem sum_monic_divisible (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) {n k d : ℕ} {P : (ZMod p)[X]} (hP : P.Monic)
    (hPd : P.natDegree = d) (hk : d * k ≤ n) :
    (∑ F ∈ monicPolynomials p n, if P ^ k ∣ F then
        (d : ℂ) * ShiftSeriesSpec.eta χ a s F else 0) =
      (d : ℂ) * ShiftSeriesSpec.eta χ a s P ^ k * degreeSum χ a s (n - d * k) := by
  classical
  let D := P ^ k
  have hm : D.Monic := hP.pow k
  have hd : D.natDegree = d * k := by simp [D, natDegree_pow, hPd, mul_comm]
  have hfac {F : (ZMod p)[X]} (h : D ∣ F) : D * (F /ₘ D) = F := by
    have hf := modByMonic_add_div F D
    rwa [(modByMonic_eq_zero_iff_dvd hm).mpr h, zero_add] at hf
  rw [← Finset.sum_filter, degreeSum, Finset.mul_sum]
  apply Finset.sum_bij (fun F _ => F /ₘ D)
  · intro F hF
    obtain ⟨hFm, hFd⟩ := mem_monicPolynomials.mp (Finset.mem_filter.mp hF).1
    refine mem_monicPolynomials.mpr ⟨?_, by rw [natDegree_divByMonic _ hm, hFd, hd]⟩
    rw [Monic, leadingCoeff_divByMonic_of_monic hm, hFm.leadingCoeff]
    rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hFm.ne_zero, hd, hFd]
    exact_mod_cast hk
  · intro F hF G hG heq
    rw [← hfac (Finset.mem_filter.mp hF).2, ← hfac (Finset.mem_filter.mp hG).2, heq]
  · intro Q hQ
    obtain ⟨hQm, hQd⟩ := mem_monicPolynomials.mp hQ
    refine ⟨D * Q, Finset.mem_filter.mpr ⟨mem_monicPolynomials.mpr ⟨hm.mul hQm, ?_⟩,
      dvd_mul_right _ _⟩, ?_⟩
    · rw [natDegree_mul hm.ne_zero hQm.ne_zero, hd, hQd, Nat.add_sub_of_le hk]
    · exact (div_modByMonic_unique Q 0 hm ⟨zero_add _, by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hm.ne_zero)⟩).1
  · intro F hF
    have hf := congrArg (ShiftSeriesSpec.eta χ a s) (hfac (Finset.mem_filter.mp hF).2)
    rw [eta_mul, show D = P ^ k from rfl, eta_pow] at hf
    rw [← hf, mul_assoc]

open scoped Classical in
private theorem degreeSum_convolution (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) (n : ℕ) :
    (n : ℂ) * degreeSum χ a s n =
      ∑ q ∈ powerIndices p n, (q.1.1 : ℂ) * ShiftSeriesSpec.eta χ a s q.1.2 ^ q.2 *
        degreeSum χ a s (n - q.1.1 * q.2) := by
  classical
  let w := ShiftSeriesSpec.eta χ a s
  rw [degreeSum, Finset.mul_sum]
  calc
    _ = ∑ F ∈ monicPolynomials p n, ∑ q ∈ powerIndices p n,
        if q.1.2 ^ q.2 ∣ F then (q.1.1 : ℂ) * w F else 0 := by
      apply Finset.sum_congr rfl
      intro F hF
      obtain ⟨hm, hd⟩ := mem_monicPolynomials.mp hF
      nth_rw 1 [← degree_eq_sum_power_divisors hm hd]
      rw [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases h : q.1.2 ^ q.2 ∣ F <;> simp [h, w]
    _ = ∑ q ∈ powerIndices p n, ∑ F ∈ monicPolynomials p n,
        if q.1.2 ^ q.2 ∣ F then (q.1.1 : ℂ) * w F else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hm, hd, _⟩ := mem_monicIrreducibles.mp
        (Finset.mem_sigma.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).2
      exact sum_monic_divisible χ a s hm hd (Finset.mem_filter.mp hq).2

private def convolutionIndices (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Finset (Σ _ : ℕ, Σ _ : ℕ, (ZMod p)[X]) :=
  (Finset.range (n + 1)).sigma (fun j =>
    ((Finset.Icc 1 j).filter (· ∣ j)).sigma (monicIrreducibles p))

private theorem convolution_reindex (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ShiftSeriesSpec.irreducibleSum χ a s j *
      degreeSum χ a s (n - j)) =
    ∑ q ∈ powerIndices p n, (q.1.1 : ℂ) * ShiftSeriesSpec.eta χ a s q.1.2 ^ q.2 *
        degreeSum χ a s (n - q.1.1 * q.2) := by
  classical
  calc
    _ = ∑ q ∈ convolutionIndices p n,
        (q.2.1 : ℂ) * ShiftSeriesSpec.eta χ a s q.2.2 ^ (q.1 / q.2.1) *
          degreeSum χ a s (n - q.1) := by
      simp only [convolutionIndices, Finset.sum_sigma, ShiftSeriesSpec.irreducibleSum,
        Finset.sum_mul, monicIrreducibles]
    _ = _ := by
      apply Finset.sum_bij (fun q _ => (q.2, q.1 / q.2.1))
      · rintro ⟨j,d,P⟩ h
        obtain ⟨hj, h'⟩ := Finset.mem_sigma.mp h
        obtain ⟨hd, hP⟩ := Finset.mem_sigma.mp h'
        obtain ⟨hd, hdvd⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdj⟩ := Finset.mem_Icc.mp hd
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdj.trans hjn⟩, hP⟩,
            Finset.mem_Icc.mpr ⟨Nat.div_pos hdj hd1, (Nat.div_le_self _ _).trans hjn⟩⟩,
          (Nat.mul_div_cancel' hdvd).trans_le hjn⟩
      · rintro ⟨j,d,P⟩ h ⟨j',d',P'⟩ h' he
        have hdvd := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2).1).2
        have hdvd' := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h').2).1).2
        have hdp : (Sigma.mk d P : Σ _ : ℕ, (ZMod p)[X]) = ⟨d',P'⟩ := congrArg Prod.fst he
        have hd : d = d' := congrArg Sigma.fst hdp
        have hk : j / d = j' / d' := congrArg Prod.snd he
        change d ∣ j at hdvd
        change d' ∣ j' at hdvd'
        have hj : j = j' := (Nat.mul_div_cancel' hdvd).symm.trans
          (by rw [hk, hd, Nat.mul_div_cancel' hdvd'])
        exact Sigma.ext hj (heq_of_eq hdp)
      · rintro ⟨⟨d,P⟩,k⟩ h
        obtain ⟨h', hdk⟩ := Finset.mem_filter.mp h
        obtain ⟨hdP, hk⟩ := Finset.mem_product.mp h'
        obtain ⟨hd,hP⟩ := Finset.mem_sigma.mp hdP
        have hd1 := (Finset.mem_Icc.mp hd).1
        have hk1 := (Finset.mem_Icc.mp hk).1
        change d * k ≤ n at hdk
        refine ⟨⟨d*k,d,P⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdk), ?_⟩, ?_⟩
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_mul_of_pos_right _ hk1⟩, dvd_mul_right _ _⟩, hP⟩
        · let key : Σ _ : ℕ, (ZMod p)[X] := ⟨d,P⟩
          change (key, d * k / d) = (key, k)
          rw [Nat.mul_div_cancel_left _ hd1]
      · rintro ⟨j,d,P⟩ h
        have hdvd := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp h).2).1).2
        change d ∣ j at hdvd
        dsimp only
        rw [Nat.mul_div_cancel' hdvd]

private theorem eulerSeries_mul (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (s : Fin v → Bool) :
    PowerSeries.mk (ShiftSeriesSpec.irreducibleSum χ a s) * ShiftSeriesSpec.series χ a s =
      PowerSeries.X * PowerSeries.derivative (ShiftSeriesSpec.series χ a s) := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk, ShiftSeriesSpec.series]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
    ShiftSeriesSpec.irreducibleSum χ a s j * degreeSum χ a s k),
    convolution_reindex, ← degreeSum_convolution]
  cases n with
  | zero => simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, Nat.cast_zero, zero_mul]
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_mk, mul_comm, Nat.cast_succ]

theorem eulerCoefficient : ShiftSeriesSpec.eulerCoefficientStatement := by
  intro p v hp hv χ hχ a ha s n hn
  let S := ShiftSeriesSpec.series χ a s
  have hS : PowerSeries.constantCoeff S ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (PowerSeries.mk (degreeSum χ a s)) ≠ 0
    rw [PowerSeries.coeff_mk, degreeSum_zero]
    exact one_ne_zero
  have h : PowerSeries.mk (ShiftSeriesSpec.irreducibleSum χ a s) =
      PowerSeries.X * PowerSeries.derivative S * S⁻¹ := by
    apply (PowerSeries.eq_mul_inv_iff_mul_eq hS).mpr
    exact eulerSeries_mul χ a s
  change PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative S * S⁻¹) =
    ShiftSeriesSpec.irreducibleSum χ a s n
  rw [← h, PowerSeries.coeff_mk]

theorem normCoefficient : ShiftSeriesSpec.normCoefficientStatement := by
  intro p v hp hv χ hχ a ha s n hn
  rw [eulerCoefficient p v hv χ hχ a ha s n hn, normSum_eq_irreducibleSum hn]

theorem coefficientBound : ShiftSeriesSpec.coefficientBoundStatement := by
  intro p v hp hv
  obtain ⟨C, hC, hb⟩ := normSum_bound p v hv
  refine ⟨C, hC, ?_⟩
  intro χ hχ a ha s n hn
  rw [normCoefficient p v hv χ hχ a ha s n hn]
  exact hb χ hχ a ha s n hn

theorem zeroFree : ShiftSeriesSpec.zeroFreeStatement := by
  intro p v hp hv χ hχ a ha s z hz
  obtain ⟨he, _, hzero⟩ := polynomial p v hv χ hχ a ha s
  let S := PowerSeries.mk (ShiftSeriesSpec.irreducibleSum χ a s)
  have hm := eulerSeries_mul χ a s
  rw [← he, PowerSeries.derivative_coe, ← coe_X, ← coe_mul, mul_comm S] at hm
  have hpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hp.out.pos)
  apply logDerivativeSeries_bound_zeroFree _ hzero hpos S hm _ z hz
  obtain ⟨C, hC, h⟩ := coefficientBound p v hv
  refine ⟨C, hC, fun n hn => ?_⟩
  have hsqrt (k : ℕ) : Real.sqrt (p : ℝ) ^ k = Real.sqrt (p ^ k : ℕ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  rw [show PowerSeries.coeff n S = ShiftSeriesSpec.logCoeff χ a s n by
    rw [eulerCoefficient p v hv χ hχ a ha s n hn]
    exact PowerSeries.coeff_mk n _, hsqrt]
  exact h χ hχ a ha s n hn

end

end LocalUniformity.ShiftSeries
