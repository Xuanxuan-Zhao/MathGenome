import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCF
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCFFactors
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

open Polynomial SignType UniqueFactorizationMonoid
open Specs.JointGeometry.GEO13_RCF (imaginaryPolynomial)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem imaginaryPolynomial_monic : (imaginaryPolynomial R).Monic :=
  monic_X_pow_add_C 1 (by decide)

private theorem imaginaryPolynomial_natDegree : (imaginaryPolynomial R).natDegree = 2 := by
  simp [imaginaryPolynomial]

private theorem affine_natDegree_lt (a b : R) :
    (C b * X + C a).natDegree < (imaginaryPolynomial R).natDegree := by
  rw [imaginaryPolynomial_natDegree, natDegree_add_C]
  exact (natDegree_C_mul_le b X).trans_lt (by simp)

private theorem adjoinI_exists_coordinates (z : AdjoinI R) :
    ∃ a b : R, z = algebraMap R (AdjoinI R) a + algebraMap R (AdjoinI R) b * i R := by
  let f := imaginaryPolynomial R
  have hm : f.Monic := imaginaryPolynomial_monic
  have hne : f ≠ 1 := by
    intro h
    have hd : f.natDegree = 2 := imaginaryPolynomial_natDegree
    simp [h] at hd
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (g := f) z
  let q := p %ₘ f
  have hq : q.natDegree ≤ 1 := by
    have hd := natDegree_modByMonic_lt p hm hne
    rw [show f.natDegree = 2 from imaginaryPolynomial_natDegree] at hd
    exact Nat.le_of_lt_succ hd
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one hq
  refine ⟨a, b, ?_⟩
  have hmk : AdjoinRoot.mk f q = z := by
    change AdjoinRoot.mk f (p %ₘ f) = z
    rw [← AdjoinRoot.modByMonicHom_mk hm, AdjoinRoot.mk_leftInverse hm, hp]
  rw [h, map_add, map_mul, AdjoinRoot.mk_X] at hmk
  exact hmk.symm.trans (add_comm _ _)

private theorem adjoinI_coordinates_zero {a b : R}
    (h : algebraMap R (AdjoinI R) a + algebraMap R (AdjoinI R) b * i R = 0) :
    a = 0 ∧ b = 0 := by
  let f := imaginaryPolynomial R
  have hm : f.Monic := imaginaryPolynomial_monic
  have hm0 : AdjoinRoot.mk f (C b * X + C a) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_X]
    exact (add_comm _ _).trans h
  have h0 : C b * X + C a = (0 : R[X]) := by
    by_contra hn
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hm hn (affine_natDegree_lt a b) hm0
  exact ⟨by simpa [coeff_C_mul_X] using congrArg (fun p : R[X] => p.coeff 0) h0,
    by simpa [coeff_C_mul_X] using congrArg (fun p : R[X] => p.coeff 1) h0⟩

private theorem shiftedSquare_natDegree (a b : R) :
    ((X - C a) ^ 2 + C (b ^ 2)).natDegree = 2 := by
  rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]

private theorem shiftedSquare_monic (a b : R) :
    ((X - C a) ^ 2 + C (b ^ 2)).Monic := by
  apply ((monic_X_sub_C a).pow 2).add_of_left
  exact degree_lt_degree (by simp [natDegree_pow])

private theorem shiftedSquare_eval_pos (a b x : R) (hb : b ≠ 0) :
    0 < ((X - C a) ^ 2 + C (b ^ 2)).eval x := by
  simpa using add_pos_of_nonneg_of_pos (sq_nonneg (x - a)) (sq_pos_of_ne_zero hb)

section AlgClosed

variable [IsAlgClosed (AdjoinI R)]

theorem exists_sq_of_pos (c : R) (hc : 0 < c) : ∃ x : R, x ^ 2 = c := by
  let j := algebraMap R (AdjoinI R)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (j c) (n := 2) zero_lt_two
  obtain ⟨a, b, rfl⟩ := adjoinI_exists_coordinates z
  change (j a + j b * i R) ^ 2 = j c at hz
  have h : j (a ^ 2 - b ^ 2 - c) + j (2 * a * b) * i R = 0 := by
    rw [map_sub, map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat]
    linear_combination hz - (j b)^2 * i_sq R
  obtain ⟨hre, him⟩ := adjoinI_coordinates_zero h
  have hb : b = 0 := by
    by_contra hb
    have ha : a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hb)).resolve_left (by norm_num)
    have hneg : 0 ≤ b ^ 2 := sq_nonneg b
    rw [ha, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at hre
    exact (not_lt_of_ge hneg) (neg_pos.mp ((sub_eq_zero.mp hre).symm ▸ hc))
  exact ⟨a, by simpa [hb, sub_eq_zero] using hre⟩

/-- A root in the adjunction has either a linear minimal polynomial or the
quadratic whose roots are its conjugate pair. -/
private theorem irreducible_linear_or_quadratic {p : R[X]} (hm : p.Monic) (hp : Irreducible p) :
    (∃ a : R, p = X - C a) ∨ ∃ a b : R, b ≠ 0 ∧ p = (X - C a) ^ 2 + C (b ^ 2) := by
  let j := algebraMap R (AdjoinI R)
  have hd : (p.map j).degree ≠ 0 := by
    rw [degree_map_eq_of_injective j.injective]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map j) hd
  have hzp : aeval z p = 0 := by
    change p.eval₂ j z = 0
    simpa only [IsRoot.def, eval_map] using hz
  obtain ⟨a, b, hab⟩ := adjoinI_exists_coordinates z
  have hmin := minpoly.eq_of_irreducible_of_monic hp hzp hm
  by_cases hb : b = 0
  · left
    refine ⟨a, hmin.trans (minpoly.eq_of_irreducible_of_monic
      (irreducible_X_sub_C a) ?_ (monic_X_sub_C a)).symm⟩
    simp [hab, hb]
  · right
    have hq : Irreducible ((X - C a) ^ 2 + C (b ^ 2)) := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [shiftedSquare_natDegree a b]
        decide
      · exact fun x => (shiftedSquare_eval_pos a b x hb).ne'
    refine ⟨a, b, hb, hmin.trans (minpoly.eq_of_irreducible_of_monic
      hq ?_ (shiftedSquare_monic a b)).symm⟩
    rw [map_add, map_pow, map_sub, aeval_X, aeval_C, aeval_C, hab]
    change (j a + j b * i R - j a) ^ 2 + j (b ^ 2) = 0
    rw [add_sub_cancel_left, mul_pow, i_sq R, map_pow, mul_neg_one, neg_add_cancel]

theorem monic_irreducible_quadratic_form (q : R[X]) (hm : q.Monic) (hq : Irreducible q)
    (hd : q.natDegree = 2) : ∃ u v : R, v ≠ 0 ∧ q = (X - C u) ^ 2 + C (v ^ 2) := by
  rcases irreducible_linear_or_quadratic hm hq with ⟨a, rfl⟩ | h
  · simp at hd
  · exact h

theorem monic_irreducible_quadratic_eval_pos (q : R[X]) (hm : q.Monic) (hq : Irreducible q)
    (hd : q.natDegree = 2) (x : R) : 0 < q.eval x := by
  obtain ⟨a, b, hb, rfl⟩ := monic_irreducible_quadratic_form q hm hq hd
  exact shiftedSquare_eval_pos a b x hb

theorem polynomial_factorization (p : R[X]) : ∃ s : Multiset R[X],
    p = C p.leadingCoeff * s.prod ∧
    (∀ q ∈ s, q.Monic ∧ Irreducible q ∧ (q.natDegree = 1 ∨ q.natDegree = 2)) ∧
    (p = 0 → s = 0) := by
  classical
  refine ⟨normalizedFactors p, (leadingCoeff_mul_prod_normalizedFactors p).symm, ?_, ?_⟩
  · intro q hq
    have hp : p ≠ 0 := by
      rintro rfl
      simp only [normalizedFactors_zero, Multiset.notMem_zero] at hq
    obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hp).mp hq
    refine ⟨hm, hi, ?_⟩
    rcases irreducible_linear_or_quadratic hm hi with ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩
    · exact Or.inl (natDegree_X_sub_C a)
    · exact Or.inr (shiftedSquare_natDegree a b)
  · rintro rfl
    exact normalizedFactors_zero

omit [LinearOrder R] [IsStrictOrderedRing R] [IsAlgClosed (AdjoinI R)] in
private theorem monic_linear_eq {p : R[X]} (hm : p.Monic) (hd : p.natDegree = 1) :
    ∃ a : R, p = X - C a :=
  ⟨-p.coeff 0, by simpa only [C_neg, sub_neg_eq_add] using hm.eq_X_add_C hd⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [IsAlgClosed (AdjoinI R)] in
private theorem eval_eq_zero_of_factor_eval_eq_zero {p q : R[X]} {s : Multiset R[X]}
    (hp : p = C p.leadingCoeff * s.prod) (hq : q ∈ s) {x : R} (hx : q.IsRoot x) :
    p.IsRoot x := by
  obtain ⟨g, hg⟩ := Multiset.dvd_prod hq
  rw [IsRoot.def, hp, hg, eval_mul, eval_mul, hx, zero_mul, mul_zero]

theorem exists_isRoot_of_odd_natDegree (p : R[X]) (hp : Odd p.natDegree) :
    ∃ x : R, p.IsRoot x := by
  classical
  by_contra hnone
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨s, hs, hsdeg, _⟩ := polynomial_factorization p
  have htwo (q : R[X]) (hq : q ∈ s) : q.natDegree = 2 := by
    obtain ⟨hm, _, h⟩ := hsdeg q hq
    refine h.resolve_left fun hlin => hnone ?_
    obtain ⟨x, hx⟩ := monic_linear_eq hm hlin
    exact ⟨x, eval_eq_zero_of_factor_eval_eq_zero hs hq (by simp [hx, IsRoot.def])⟩
  have hdeg := congrArg natDegree hs
  rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hp0),
    natDegree_multiset_prod_of_monic _ (fun q hq => (hsdeg q hq).1),
    Multiset.map_congr rfl htwo, Multiset.map_const', Multiset.sum_replicate,
    Nat.nsmul_eq_mul] at hdeg
  exact (Nat.not_odd_iff_even.mpr ⟨s.card, by omega⟩) hp

private theorem eval_mul_pos_of_root_free_Icc (p : R[X]) {a b : R}
    (ha : a ≤ b) (hroot : ∀ x ∈ Set.Icc a b, ¬p.IsRoot x) :
    0 < p.eval a * p.eval b := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hroot a ⟨le_rfl, ha⟩ (by simp [IsRoot.def])
  obtain ⟨s, hs, hsdeg, _⟩ := polynomial_factorization p
  have hev (x : R) : p.eval x = p.leadingCoeff * (s.map (eval x)).prod :=
    (congrArg (eval x) hs).trans (by rw [eval_mul, eval_C, eval_multiset_prod])
  have hprod : 0 < (s.map (fun q => q.eval a * q.eval b)).prod := by
    apply Multiset.prod_pos
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨hm, hi, hlin | hquad⟩ := hsdeg q hq
    · obtain ⟨c, hc⟩ := monic_linear_eq hm hlin
      have hn : c ∉ Set.Icc a b := fun h =>
        hroot c h (eval_eq_zero_of_factor_eval_eq_zero hs hq (by simp [hc, IsRoot.def]))
      simp only [hc, eval_sub, eval_X, eval_C]
      by_cases hca : c < a
      · exact mul_pos (sub_pos.mpr hca) (sub_pos.mpr (hca.trans_le ha))
      · have hbc : b < c := lt_of_not_ge fun h => hn ⟨le_of_not_gt hca, h⟩
        exact mul_pos_of_neg_of_neg (sub_neg.mpr (ha.trans_lt hbc)) (sub_neg.mpr hbc)
    · exact mul_pos (monic_irreducible_quadratic_eval_pos q hm hi hquad a)
        (monic_irreducible_quadratic_eval_pos q hm hi hquad b)
  rw [hev a, hev b, mul_mul_mul_comm, ← Multiset.prod_map_mul, ← pow_two]
  exact mul_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp0)) hprod

theorem exists_isRoot_of_eval_mul_neg (p : R[X]) (a b : R)
    (hab : a < b) (hneg : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.IsRoot x := by
  classical
  by_contra hnone
  have hn : ∀ x ∈ Set.Icc a b, ¬p.IsRoot x := by
    intro x hx hroot
    rcases hx.1.eq_or_lt with he | hax
    · subst x
      simp [IsRoot.def.mp hroot] at hneg
    rcases hx.2.eq_or_lt with he | hxb
    · subst x
      simp [IsRoot.def.mp hroot] at hneg
    exact hnone ⟨x, ⟨hax, hxb⟩, hroot⟩
  exact (not_lt_of_ge (eval_mul_pos_of_root_free_Icc p hab.le hn).le) hneg

theorem sign_eq_on_root_free_interval (p : R[X]) (s : Set R) (hs : s.OrdConnected)
    (hroot : ∀ x ∈ s, ¬p.IsRoot x) (a : R) (ha : a ∈ s) (b : R) (hb : b ∈ s) :
    sign (p.eval a) = sign (p.eval b) := by
  have hpos : 0 < p.eval a * p.eval b := by
    rcases le_total a b with hab | hba
    · exact eval_mul_pos_of_root_free_Icc p hab fun x hx => hroot x (hs.out ha hb hx)
    · rw [mul_comm]
      exact eval_mul_pos_of_root_free_Icc p hba fun x hx => hroot x (hs.out hb ha hx)
  rcases mul_pos_iff.mp hpos with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [sign_pos h₁, sign_pos h₂]
  · rw [sign_neg h₁, sign_neg h₂]

end AlgClosed

end JointGeometry.GEO13
