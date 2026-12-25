import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignSamples
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexClosed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCFFactors
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial SignType UniqueFactorizationMonoid

namespace JointGeometry.GEO13

open Specs.JointGeometry.GEO13_SignSamples

universe u

variable {R : Type u} [Field R]

theorem samplePolynomial_spec : samplePolynomialStatement.{u} := by
  intro R _ n p
  classical
  have hprod : nonzeroProduct p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun _ hj => (Finset.mem_filter.mp hj).2
  refine ⟨hprod, monic_normalize radical_ne_zero, ?_, ?_, ?_⟩
  · exact Squarefree.squarefree_of_dvd (normalize_dvd_iff.mpr dvd_rfl) squarefree_radical
  · exact normalize_dvd_iff.mpr radical_dvd_self
  · obtain ⟨k, hk⟩ := exists_dvd_radical_self_pow hprod
    exact ⟨k, hk.trans (pow_dvd_pow_of_dvd (dvd_normalize_iff.mpr dvd_rfl) k)⟩

private theorem isRoot_samplePolynomial_of_isRoot {n : ℕ} (p : Fin n → R[X])
    (j : Fin n) (hj : p j ≠ 0) {x : R} (hx : (p j).IsRoot x) :
    (samplePolynomial p).IsRoot x := by
  classical
  have hdvd : p j ∣ nonzeroProduct p :=
    Finset.dvd_prod_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  obtain ⟨k, hk⟩ := (samplePolynomial_spec p).2.2.2.2
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd.trans hk) hx
  change ((samplePolynomial p) ^ k).eval x = 0 at he
  rw [eval_pow] at he
  exact eq_zero_of_pow_eq_zero he

private theorem endBound_nonneg [LinearOrder R] [IsStrictOrderedRing R] (p : R[X]) :
    0 ≤ endBound p := by
  unfold endBound
  positivity

/-- Beyond the bound, the lower terms cannot change the sign of the leading term. -/
private theorem sign_eval_of_endBound_lt_abs [LinearOrder R] [IsStrictOrderedRing R]
    (p : R[X]) (x : R) (hx : endBound p < |x|) :
    sign (p.eval x) = sign (x ^ p.natDegree * p.leadingCoeff) := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  by_cases hd : p.natDegree = 0
  · have heval : p.eval x = p.leadingCoeff := by
      rw [leadingCoeff, hd, congrArg (eval x) (eq_C_of_natDegree_eq_zero hd), eval_C]
    simp [hd, heval]
  let d := p.natDegree
  let a := p.leadingCoeff
  let tail := ∑ j ∈ Finset.range d, (p.coeff j / a) * x ^ j
  let S := ∑ j ∈ Finset.range d, |p.coeff j / a|
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change 1 + S < |x| at hx
  have hx1 : 1 ≤ |x| := by linarith
  have hx0 : 0 < |x| := zero_lt_one.trans_le hx1
  have hd' : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
  have htail : |tail| < |x ^ d| := calc
    |tail| ≤ ∑ j ∈ Finset.range d, |(p.coeff j / a) * x ^ j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range d, |p.coeff j / a| * |x| ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))) (abs_nonneg _)
    _ = S * |x| ^ (d - 1) := (Finset.sum_mul ..).symm
    _ < |x| * |x| ^ (d - 1) :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hx0 _)
    _ = |x ^ d| := by rw [abs_pow, ← pow_succ', hd']
  have heval : p.eval x = (x ^ d + tail) * a := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_mul, add_comm (x ^ d * a)]
    change (∑ j ∈ Finset.range d, p.coeff j * x ^ j) + a * x ^ d =
      tail * a + x ^ d * a
    rw [mul_comm a (x ^ d)]
    congr 1
    unfold tail
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_right_comm, div_mul_cancel₀ _ ha]
  have hsign : sign (x ^ d + tail) = sign (x ^ d) := by
    rcases le_or_gt 0 (x ^ d) with h | h
    · rw [abs_of_nonneg h] at htail
      have hb := neg_lt_of_abs_lt htail
      rw [sign_pos (by linarith : 0 < x ^ d + tail),
        sign_pos (lt_of_le_of_lt (abs_nonneg _) htail)]
    · rw [abs_of_neg h] at htail
      have hb := lt_of_abs_lt htail
      rw [sign_neg (by linarith : x ^ d + tail < 0), sign_neg h]
  rw [heval, sign_mul, sign_mul, hsign]

theorem polynomial_end_signs : endSignsStatement.{u} := by
  intro R _ _ _ p x
  constructor
  · intro hx
    have hx0 := (endBound_nonneg p).trans_lt hx
    rw [sign_eval_of_endBound_lt_abs p x (by rwa [abs_of_pos hx0]),
      sign_mul, sign_pos (pow_pos hx0 _), one_mul, positiveEndSign]
  · intro hx
    have hx0 : 0 < -x := (endBound_nonneg p).trans_lt (lt_neg.mpr hx)
    have hx' : endBound p < |x| := by
      rwa [abs_of_neg (neg_pos.mp hx0), lt_neg]
    rw [sign_eval_of_endBound_lt_abs p x hx', negativeEndSign]
    have heq : x ^ p.natDegree * p.leadingCoeff =
        ((-1 : R) ^ p.natDegree * p.leadingCoeff) * (-x) ^ p.natDegree := by
      calc
        _ = ((-1 : R) * (-x)) ^ p.natDegree * p.leadingCoeff := by simp
        _ = _ := by rw [mul_pow, mul_right_comm]
    rw [heq, sign_mul, sign_pos (pow_pos hx0 _), mul_one]

variable [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private theorem derivative_has_root_in_gap {P : R[X]} {a b : R} (hP : Squarefree P)
    (hab : a < b) (ha : P.IsRoot a) (hb : P.IsRoot b)
    (hgap : ∀ x ∈ Set.Ioo a b, ¬P.IsRoot x) :
    0 < P.derivative.natDegree ∧ ∃ x ∈ Set.Ioo a b, P.derivative.IsRoot x := by
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  obtain ⟨Q₀, hQ₀⟩ := dvd_iff_isRoot.mpr ha
  have hb₀ : Q₀.IsRoot b := by
    rw [IsRoot.def, hQ₀, eval_mul, eval_sub, eval_X, eval_C] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab.ne')
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hb₀
  have hfac : P = ((X - C a) * (X - C b)) * Q := by
    rw [hQ₀, hQ, mul_assoc]
  have hQa : ¬Q.IsRoot a := by
    intro h
    obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr h
    apply not_isUnit_X_sub_C a
    apply hP
    refine ⟨(X - C b) * T, ?_⟩
    rw [hfac, hT]
    ring
  have hQb : ¬Q.IsRoot b := by
    intro h
    obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr h
    apply not_isUnit_X_sub_C b
    apply hP
    refine ⟨(X - C a) * T, ?_⟩
    rw [hfac, hT]
    ring
  have hQfree : ∀ x ∈ Set.Icc a b, ¬Q.IsRoot x := by
    intro x hx h
    rcases hx.1.eq_or_lt with rfl | hax
    · exact hQa h
    rcases hx.2.eq_or_lt with rfl | hxb
    · exact hQb h
    apply hgap x ⟨hax, hxb⟩
    rw [IsRoot.def, hfac, eval_mul, IsRoot.def.mp h, mul_zero]
  have hsign := sign_eq_on_root_free_interval Q (Set.Icc a b) Set.ordConnected_Icc
    hQfree a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩
  have hprod : 0 < Q.eval a * Q.eval b := by
    have ha' : Q.eval a ≠ 0 := hQa
    have hb' : Q.eval b ≠ 0 := hQb
    rcases lt_or_gt_of_ne ha' with han | hap
    · have hbn : Q.eval b < 0 := sign_eq_neg_one_iff.mp (hsign.symm.trans (sign_neg han))
      exact mul_pos_of_neg_of_neg han hbn
    · have hbp : 0 < Q.eval b := sign_eq_one_iff.mp (hsign.symm.trans (sign_pos hap))
      exact mul_pos hap hbp
  have hda : P.derivative.eval a = (a - b) * Q.eval a := by
    simp [hfac, derivative_mul, derivative_sub]
  have hdb : P.derivative.eval b = (b - a) * Q.eval b := by
    simp [hfac, derivative_mul, derivative_sub]
  have hneg : P.derivative.eval a * P.derivative.eval b < 0 := by
    rw [hda, hdb, mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hab) (sub_pos.mpr hab)) hprod
  have hdeg : 0 < P.derivative.natDegree := by
    by_contra! h
    have hc := congrArg (eval a) (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h))
    have hc' := congrArg (eval b) (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h))
    rw [eval_C] at hc hc'
    rw [hc, hc'] at hneg
    exact (not_lt_of_ge (mul_self_nonneg _)) hneg
  exact ⟨hdeg, exists_isRoot_of_eval_mul_neg P.derivative a b hab hneg⟩

private theorem family_signs_on_root_free_interval {n : ℕ} (p : Fin n → R[X])
    (s : Set R) (hs : s.OrdConnected) (hfree : ∀ t ∈ s, ¬(samplePolynomial p).IsRoot t)
    {x y : R} (hx : x ∈ s) (hy : y ∈ s) (j : Fin n) :
    sign ((p j).eval x) = sign ((p j).eval y) := by
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  by_cases hj : p j = 0
  · simp [hj]
  exact sign_eq_on_root_free_interval (p j) s hs
    (fun t ht h => hfree t ht (isRoot_samplePolynomial_of_isRoot p j hj h)) x hx y hy

theorem sign_samples : signSamplesStatement.{u} := by
  intro R _ _ _ _ n p σ
  classical
  let P := samplePolynomial p
  have hP : P.Monic := (samplePolynomial_spec p).2.1
  have hPsf : Squarefree P := (samplePolynomial_spec p).2.2.1
  let B : R := ∑ j : Fin n, endBound (p j)
  have hB (j : Fin n) : endBound (p j) ≤ B :=
    Finset.single_le_sum (fun i _ => endBound_nonneg (p i)) (Finset.mem_univ j)
  constructor
  · rintro ⟨x, hx⟩
    by_cases hroot : P.IsRoot x
    · exact Or.inl ⟨x, hroot, hx⟩
    right
    by_cases above : ∃ t, P.IsRoot t ∧ x < t
    · by_cases below : ∃ t, P.IsRoot t ∧ t < x
      · let L := P.roots.toFinset.filter (· < x)
        let U := P.roots.toFinset.filter (x < ·)
        have memL (t : R) : t ∈ L ↔ P.IsRoot t ∧ t < x := by
          simp [L, mem_roots hP.ne_zero]
        have memU (t : R) : t ∈ U ↔ P.IsRoot t ∧ x < t := by
          simp [U, mem_roots hP.ne_zero]
        have hL : L.Nonempty := below.imp fun t ht => (memL t).mpr ht
        have hU : U.Nonempty := above.imp fun t ht => (memU t).mpr ht
        let a := L.max' hL
        let b := U.min' hU
        have ha := (memL a).mp (Finset.max'_mem L hL)
        have hb := (memU b).mp (Finset.min'_mem U hU)
        have hgap : ∀ t ∈ Set.Ioo a b, ¬P.IsRoot t := by
          intro t ht h
          rcases lt_trichotomy t x with htx | rfl | hxt
          · exact (not_lt_of_ge (Finset.le_max' L t ((memL t).mpr ⟨h, htx⟩))) ht.1
          · exact hroot h
          · exact (not_lt_of_ge (Finset.min'_le U t ((memU t).mpr ⟨h, hxt⟩))) ht.2
        obtain ⟨hd, y, hy, hyr⟩ :=
          derivative_has_root_in_gap hPsf (ha.2.trans hb.2) ha.1 hb.1 hgap
        exact Or.inl ⟨hd, y, hyr, fun j =>
          (family_signs_on_root_free_interval p (Set.Ioo a b) Set.ordConnected_Ioo
            hgap ⟨ha.2, hb.2⟩ hy j).symm.trans (hx j)⟩
      · let y := min x (-B) - 1
        have hyx : y ≤ x := by
          have := min_le_left x (-B)
          dsimp [y]
          linarith
        have hyB : y < -B := by
          have := min_le_right x (-B)
          dsimp [y]
          linarith
        have hfree : ∀ t ∈ Set.Icc y x, ¬P.IsRoot t := by
          intro t ht hr
          rcases ht.2.eq_or_lt with rfl | htx
          · exact hroot hr
          · exact below ⟨t, hr, htx⟩
        refine Or.inr (Or.inr fun j => ?_)
        have he := (polynomial_end_signs (p j) y).2 (hyB.trans_le (neg_le_neg (hB j)))
        exact he.symm.trans ((family_signs_on_root_free_interval p _ Set.ordConnected_Icc
          hfree ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ j).trans (hx j))
    · let y := max x B + 1
      have hxy : x ≤ y := by
        have := le_max_left x B
        dsimp [y]
        linarith
      have hyB : B < y := by
        have := le_max_right x B
        dsimp [y]
        linarith
      have hfree : ∀ t ∈ Set.Icc x y, ¬P.IsRoot t := by
        intro t ht hr
        rcases ht.1.eq_or_lt with rfl | hxt
        · exact hroot hr
        · exact above ⟨t, hr, hxt⟩
      refine Or.inr (Or.inl fun j => ?_)
      have he := (polynomial_end_signs (p j) y).1 ((hB j).trans_lt hyB)
      exact he.symm.trans ((family_signs_on_root_free_interval p _ Set.ordConnected_Icc
        hfree ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ j).symm.trans (hx j))
  · rintro (⟨x, _, hx⟩ | ⟨_, x, _, hx⟩ | hp | hn)
    · exact ⟨x, hx⟩
    · exact ⟨x, hx⟩
    · exact ⟨B + 1, fun j =>
        ((polynomial_end_signs (p j) (B + 1)).1 ((hB j).trans_lt (by linarith))).trans (hp j)⟩
    · exact ⟨-(B + 1), fun j =>
        ((polynomial_end_signs (p j) (-(B + 1))).2
          ((show -(B + 1) < -B by linarith).trans_le (neg_le_neg (hB j)))).trans (hn j)⟩

end JointGeometry.GEO13
