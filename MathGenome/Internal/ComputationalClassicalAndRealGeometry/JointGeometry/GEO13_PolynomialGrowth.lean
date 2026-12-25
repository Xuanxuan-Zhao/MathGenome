import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_GraphEquation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PolynomialGrowth
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace JointGeometry.GEO13_PolynomialGrowth

open Polynomial Filter Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- On a right tail, the absolute value of a polynomial is at least that of its leading coefficient. -/
private theorem eventually_le_abs_eval (p : F[X]) :
    ∀ᶠ t in atTop, |p.leadingCoeff| ≤ |p.eval t| := by
  by_cases hd : 0 < p.degree
  · have habs : Tendsto (fun t : F => |t|) atTop atTop :=
      tendsto_atTop_mono le_abs_self tendsto_id
    exact (p.tendsto_abv_atTop abs hd habs).eventually_ge_atTop _
  · have hn : p.natDegree = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hd (natDegree_pos_iff_degree_pos.mp h))
    rw [eq_C_of_natDegree_eq_zero hn]
    simp

/-- Absorb the finite sum of absolute coefficients into one extra power of the input. -/
private theorem eventually_abs_eval_le_pow (p : F[X]) :
    ∀ᶠ t in atTop, |p.eval t| ≤ t ^ (p.natDegree + 1) := by
  filter_upwards [eventually_ge_atTop (1 : F),
    eventually_ge_atTop (∑ i ∈ range (p.natDegree + 1), |p.coeff i|)] with t ht hsum
  calc
    |p.eval t| ≤ ∑ i ∈ range (p.natDegree + 1), |p.coeff i * t ^ i| := by
      rw [eval_eq_sum_range]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (p.natDegree + 1), |p.coeff i| * t ^ p.natDegree := by
      apply sum_le_sum
      intro i hi
      have hid : i ≤ p.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans ht)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hid) (abs_nonneg _)
    _ ≤ t ^ (p.natDegree + 1) := by
      rw [← sum_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right hsum (pow_nonneg (zero_le_one.trans ht) _)

/-- Cauchy's root bound over an ordered field, with coefficient bounds relative
to the leading coefficient. -/
private theorem abs_root_le_one_add {p : F[X]} (hp : p ≠ 0) {y B : F}
    (hy : p.eval y = 0) (hB : 0 ≤ B)
    (hcoeff : ∀ i < p.natDegree, |p.coeff i| ≤ |p.leadingCoeff| * B) :
    |y| ≤ 1 + B := by
  by_contra! h
  have hr : 0 < |y| - 1 := by linarith
  have hl : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree] at hy
  have he : p.leadingCoeff * y ^ p.natDegree =
      -(∑ i ∈ range p.natDegree, p.coeff i * y ^ i) := by
    linarith only [hy]
  have hm : |p.leadingCoeff| * |y| ^ p.natDegree ≤
      |p.leadingCoeff| * (B * ∑ i ∈ range p.natDegree, |y| ^ i) := calc
    _ = |∑ i ∈ range p.natDegree, p.coeff i * y ^ i| := by
      simpa only [abs_mul, abs_pow, abs_neg] using congrArg abs he
    _ ≤ ∑ i ∈ range p.natDegree, |p.coeff i * y ^ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range p.natDegree, (|p.leadingCoeff| * B) * |y| ^ i := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (hcoeff i (mem_range.mp hi)) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by rw [← mul_sum, mul_assoc]
  have hb := (mul_le_mul_iff_right₀ hl).mp hm
  have hpow : 0 < |y| ^ p.natDegree := pow_pos (by linarith) _
  have hgeom : |y| ^ p.natDegree * (|y| - 1) ≤ B * |y| ^ p.natDegree := calc
    _ ≤ (B * ∑ i ∈ range p.natDegree, |y| ^ i) * (|y| - 1) :=
      mul_le_mul_of_nonneg_right hb hr.le
    _ = B * (|y| ^ p.natDegree - 1) := by rw [mul_assoc, geom_sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hB
  have := (mul_le_mul_iff_left₀ hpow).mp (by simpa only [mul_comm] using hgeom)
  linarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The univariate presentation of a polynomial in one input coordinate preserves evaluation. -/
private theorem eval_unique_coordinate (p : MvPolynomial (Fin 1) F) (t : F) :
    (MvPolynomial.uniqueAlgEquiv F (Fin 1) p : F[X]).eval t =
      MvPolynomial.eval (fun _ => t) p := by
  simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
    (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := p) (φ := RingHom.id F) (a := t))

/-- The polynomial boundedness used in the semialgebraic power inequality. -/
theorem semialgebraic_polynomial_growth : Specs.GEO13_PolynomialGrowth.PolynomialGrowth := by
  intro F _ _ _ _ a f hf
  obtain ⟨P, hP, hvanish⟩ :=
    GEO13_GraphEquation.exists_polynomial_vanishing_on_graph f hf
  let swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let Q := MvPolynomial.finSuccEquiv F 1 (MvPolynomial.rename swap P)
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    apply (MvPolynomial.rename_injective swap swap.injective)
    apply (MvPolynomial.finSuccEquiv F 1).injective
    simpa only [map_zero] using h
  let coeffPoly (i : ℕ) := MvPolynomial.uniqueAlgEquiv F (Fin 1) (Q.coeff i)
  let headPoly := MvPolynomial.uniqueAlgEquiv F (Fin 1) Q.leadingCoeff
  have hhead : headPoly ≠ 0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hQ
    apply (MvPolynomial.uniqueAlgEquiv F (Fin 1)).injective
    simpa only [map_zero] using h
  let c := |headPoly.leadingCoeff|
  have hc : 0 < c := abs_pos.mpr (leadingCoeff_ne_zero.mpr hhead)
  let M := (range Q.natDegree).sup (fun i => (coeffPoly i).natDegree + 1)
  have htail : ∀ᶠ t : F in atTop, ∀ i ∈ range Q.natDegree,
      |(coeffPoly i).eval t| ≤ t ^ ((coeffPoly i).natDegree + 1) :=
    (eventually_all_finset _).mpr (fun i _ => eventually_abs_eval_le_pow (coeffPoly i))
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((htail.and (eventually_le_abs_eval headPoly)).and
      ((eventually_ge_atTop (2 : F)).and (eventually_ge_atTop c⁻¹)))
  refine ⟨M + 2, by omega, max a b, le_max_left _ _, ?_⟩
  intro x hx
  let t := x.val 0
  obtain ⟨⟨hcoeff, hlead⟩, ht2, htc⟩ := hb t (le_of_lt ((le_max_right a b).trans_lt hx))
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  let q := Q.map (MvPolynomial.eval (fun _ => t))
  have hleadEval : c ≤ |MvPolynomial.eval (fun _ => t) Q.leadingCoeff| := by
    simpa only [headPoly, eval_unique_coordinate] using hlead
  have hmap : MvPolynomial.eval (fun _ => t) Q.leadingCoeff ≠ 0 :=
    abs_pos.mp (hc.trans_le hleadEval)
  have hq_deg : q.natDegree = Q.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hmap
  have hq_lead : q.leadingCoeff = MvPolynomial.eval (fun _ => t) Q.leadingCoeff :=
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hmap
  have hq : q ≠ 0 := leadingCoeff_ne_zero.mp (hq_lead ▸ hmap)
  have hroot : q.eval (f x) = 0 := by
    change ((MvPolynomial.finSuccEquiv F 1 (MvPolynomial.rename swap P)).map
      (MvPolynomial.eval (fun _ => t))).eval (f x) = 0
    rw [← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]
    have hcoordinates : Fin.cons (f x) (fun _ : Fin 1 => t) ∘ swap =
        Fin.snoc x.val (f x) := by
      funext i
      fin_cases i
      · change (Fin.cons (f x) (fun _ : Fin 1 => t) : Fin 2 → F) (swap 0) =
          (Fin.snoc x.val (f x) : Fin 2 → F) 0
        rw [show swap 0 = 1 from Equiv.swap_apply_left _ _]
        rfl
      · change (Fin.cons (f x) (fun _ : Fin 1 => t) : Fin 2 → F) (swap 1) =
          (Fin.snoc x.val (f x) : Fin 2 → F) 1
        rw [show swap 1 = 0 from Equiv.swap_apply_right _ _]
        rfl
    rw [hcoordinates]
    exact hvanish x
  have hmul : 1 ≤ |q.leadingCoeff| * t := by
    have hm := mul_le_mul_of_nonneg_left htc hc.le
    rw [mul_inv_cancel₀ hc.ne'] at hm
    rw [hq_lead]
    exact hm.trans (mul_le_mul_of_nonneg_right hleadEval ht0)
  have hratio : ∀ i < q.natDegree, |q.coeff i| ≤ |q.leadingCoeff| * t ^ (M + 1) := by
    intro i hi
    rw [hq_deg] at hi
    have him := mem_range.mpr hi
    calc
      |q.coeff i| = |(coeffPoly i).eval t| := by
        change |q.coeff i| =
          |(MvPolynomial.uniqueAlgEquiv F (Fin 1) (Q.coeff i) : F[X]).eval t|
        rw [eval_unique_coordinate]
        exact congrArg abs (coeff_map (p := Q) _ i)
      _ ≤ t ^ ((coeffPoly i).natDegree + 1) := hcoeff i him
      _ ≤ t ^ M := pow_le_pow_right₀ ht1 (le_sup (f := fun j => (coeffPoly j).natDegree + 1) him)
      _ ≤ |q.leadingCoeff| * t ^ (M + 1) := by
        rw [pow_succ', ← mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (pow_nonneg ht0 M)
  calc
    |f x| ≤ 1 + t ^ (M + 1) := abs_root_le_one_add hq hroot (pow_nonneg ht0 _) hratio
    _ ≤ t ^ (M + 2) := by
      have hs : 1 ≤ t ^ (M + 1) := one_le_pow₀ ht1
      calc
        1 + t ^ (M + 1) ≤ t ^ (M + 1) + t ^ (M + 1) := add_le_add_left hs _
        _ = 2 * t ^ (M + 1) := (two_mul _).symm
        _ ≤ t * t ^ (M + 1) := mul_le_mul_of_nonneg_right ht2 (pow_nonneg ht0 _)
        _ = t ^ (M + 2) := (pow_succ' t (M + 1)).symm

end JointGeometry.GEO13_PolynomialGrowth
