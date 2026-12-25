import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Mixed
import Mathlib.Algebra.Group.Submonoid.Membership

namespace JointGeometry.GEO13_C03_03

open JointGeometry.GEO13

universe u

theorem mixedInfeasibleIffCertificate : Specs.JointGeometry.GEO13.MixedInfeasibleIffCertificate.{u} :=
  mixed_infeasible_iff_certificate

private theorem split_adjoined_generator {A : Type*} [CommRing A] {k : ℕ}
    (g : Fin k → A) (a t : A)
    (ht : t ∈ generatedPreordering (Fin.append g (fun _ : Fin 1 => a))) :
    ∃ q ∈ generatedPreordering g, ∃ p ∈ generatedPreordering g, t = q + a * p := by
  have hT := generatedPreordering_isLeast g
  have hadjoin := adjoin_preordering_isLeast hT.1.1 a
  refine (generatedPreordering_isLeast _).2 ⟨hadjoin.1.1, ?_⟩ ht
  rw [Set.range_subset_iff, Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  exact ⟨fun j => hadjoin.1.2 (Set.mem_insert_of_mem a (hT.1.2 ⟨j, rfl⟩)),
    fun _ => hadjoin.1.2 (Set.mem_insert a _)⟩

section OrderedField

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
variable {n : ℕ}

private theorem infeasible_certificate_without_equations {k l m : ℕ}
    (g : Fin k → MvPolynomial (Fin n) R) (h : Fin l → MvPolynomial (Fin n) R)
    (u : Fin m → MvPolynomial (Fin n) R)
    (hno : ¬ ∃ x ∈ basicClosedSet g,
      (∀ j, 0 < MvPolynomial.eval x (h j)) ∧ (∀ j, MvPolynomial.eval x (u j) ≠ 0)) :
    ∃ s ∈ Submonoid.closure (Set.range (Fin.append h u)),
      ∃ t ∈ generatedPreordering (Fin.append g h), s ^ 2 + t = 0 := by
  have hno' : ¬ ∃ x : Fin n → R,
      (∀ j, 0 ≤ MvPolynomial.eval x (g j)) ∧
      (∀ j, 0 < MvPolynomial.eval x (h j)) ∧
      (∀ j, MvPolynomial.eval x (u j) ≠ 0) ∧
      (∀ j : Fin 0, MvPolynomial.eval x (Fin.elim0 j) = 0) := by
    rintro ⟨x, hx, hh, hu, _⟩
    exact hno ⟨x, hx, hh, hu⟩
  obtain ⟨s, hs, t, ht, i, hi, heq⟩ :=
    (mixedInfeasibleIffCertificate g h u Fin.elim0).mp hno'
  have hi0 : i = 0 := by
    simpa only [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] using hi
  exact ⟨s, hs, t, ht, by simpa only [hi0, add_zero] using heq⟩

theorem strictPositivityIffCertificate :
    Specs.JointGeometry.GEO13_C03_03.StrictPositivityIffCertificate.{u} := by
  intro R _ _ _ _ n k g f
  constructor
  · intro hpos
    let w := Fin.append g (fun _ : Fin 1 => -f)
    have hno : ¬ ∃ x ∈ basicClosedSet w,
        (∀ j : Fin 0, 0 < MvPolynomial.eval x (Fin.elim0 j)) ∧
        (∀ j : Fin 0, MvPolynomial.eval x (Fin.elim0 j) ≠ 0) := by
      rintro ⟨x, hx, _, _⟩
      have hxg : x ∈ basicClosedSet g := fun j => by
        simpa only [w, Fin.append_left] using hx (Fin.castAdd 1 j)
      have hxf : 0 ≤ -MvPolynomial.eval x f := by
        simpa only [w, Fin.append_right, map_neg] using hx (Fin.natAdd k (0 : Fin 1))
      exact (not_le_of_gt (hpos x hxg)) (neg_nonneg.mp hxf)
    obtain ⟨s, hs, t, ht, heq⟩ :=
      infeasible_certificate_without_equations w Fin.elim0 Fin.elim0 hno
    have hs1 : s = 1 := by
      have emptyRange (v : Fin 0 → MvPolynomial (Fin n) R) : Set.range v = ∅ :=
        Set.range_eq_empty v
      rw [emptyRange (Fin.append Fin.elim0 Fin.elim0), Submonoid.closure_empty] at hs
      exact Submonoid.mem_bot.mp hs
    have ht' : t ∈ generatedPreordering w := by simpa using ht
    obtain ⟨q, hq, p, hp, rfl⟩ := split_adjoined_generator g (-f) t ht'
    rw [hs1, one_pow] at heq
    refine ⟨p, hp, q, hq, ?_⟩
    calc
      p * f = p * f + (1 + (q + -f * p)) := by rw [heq, add_zero]
      _ = 1 + q := by ring
  · rintro ⟨p, hp, q, hq, heq⟩ x hx
    have hpv := eval_nonneg_of_mem_generatedPreordering g hx hp
    have hqv := eval_nonneg_of_mem_generatedPreordering g hx hq
    have hev := congrArg (fun a => MvPolynomial.eval x a) heq
    simp only [map_mul, map_add, map_one] at hev
    by_contra! hn
    have hleft := mul_nonpos_of_nonneg_of_nonpos hpv hn
    rw [hev] at hleft
    exact (not_le_of_gt (add_pos_of_pos_of_nonneg zero_lt_one hqv)) hleft

theorem nonnegativityIffCertificate :
    Specs.JointGeometry.GEO13_C03_03.NonnegativityIffCertificate.{u} := by
  intro R _ _ _ _ n k g f
  constructor
  · intro hnonneg
    let h : Fin 1 → MvPolynomial (Fin n) R := fun _ => -f
    have hno : ¬ ∃ x ∈ basicClosedSet g,
        (∀ j, 0 < MvPolynomial.eval x (h j)) ∧
        (∀ j : Fin 0, MvPolynomial.eval x (Fin.elim0 j) ≠ 0) := by
      rintro ⟨x, hx, hh, _⟩
      have hf : 0 < -MvPolynomial.eval x f := by simpa only [h, map_neg] using hh 0
      exact (not_lt_of_ge (hnonneg x hx)) (neg_pos.mp hf)
    obtain ⟨s, hs, t, ht, heq⟩ :=
      infeasible_certificate_without_equations g h Fin.elim0 hno
    have hs' : s ∈ Submonoid.closure ({-f} : Set (MvPolynomial (Fin n) R)) := by
      simpa [h, Function.comp_def, Set.range_const] using hs
    obtain ⟨m, rfl⟩ := Submonoid.mem_closure_singleton.mp hs'
    obtain ⟨q, hq, p, hp, rfl⟩ := split_adjoined_generator g (-f) t ht
    have hpow : ((-f) ^ m) ^ 2 = f ^ (2 * m) := by
      rw [← pow_mul, mul_comm m 2]
      simp only [pow_mul, neg_sq]
    rw [hpow] at heq
    have hidentity : p * f = f ^ (2 * m) + q := calc
      p * f = p * f + (f ^ (2 * m) + (q + -f * p)) := by rw [heq, add_zero]
      _ = f ^ (2 * m) + q := by ring
    cases m with
    | zero =>
      have hT := (generatedPreordering_isLeast g).1.1
      refine ⟨f ^ 2 * p, hT.2.2 (hT.1 f) hp, f ^ 2 * q, hT.2.2 (hT.1 f) hq, 1, le_rfl, ?_⟩
      simp only [Nat.mul_zero, pow_zero] at hidentity
      rw [mul_assoc, hidentity, mul_add, mul_one, Nat.mul_one]
    | succ m =>
      exact ⟨p, hp, q, hq, m + 1, Nat.succ_le_succ (Nat.zero_le m), hidentity⟩
  · rintro ⟨p, hp, q, hq, m, _, heq⟩ x hx
    have hpv := eval_nonneg_of_mem_generatedPreordering g hx hp
    have hqv := eval_nonneg_of_mem_generatedPreordering g hx hq
    have hev := congrArg (fun a => MvPolynomial.eval x a) heq
    simp only [map_mul, map_add, map_pow] at hev
    by_contra! hn
    have hleft := mul_nonpos_of_nonneg_of_nonpos hpv hn.le
    rw [hev] at hleft
    have hpower : 0 < MvPolynomial.eval x f ^ (2 * m) :=
      (even_two_mul m).pow_pos hn.ne
    exact (not_le_of_gt (add_pos_of_pos_of_nonneg hpower hqv)) hleft

theorem vanishingIffCertificate :
    Specs.JointGeometry.GEO13_C03_03.VanishingIffCertificate.{u} := by
  intro R _ _ _ _ n k g f
  constructor
  · intro hzero
    let u : Fin 1 → MvPolynomial (Fin n) R := fun _ => f
    have hno : ¬ ∃ x ∈ basicClosedSet g,
        (∀ j : Fin 0, 0 < MvPolynomial.eval x (Fin.elim0 j)) ∧
        (∀ j, MvPolynomial.eval x (u j) ≠ 0) := by
      rintro ⟨x, hx, _, hu⟩
      exact hu 0 (hzero x hx)
    obtain ⟨s, hs, q, hq, heq⟩ :=
      infeasible_certificate_without_equations g Fin.elim0 u hno
    have hs' : s ∈ Submonoid.closure ({f} : Set (MvPolynomial (Fin n) R)) := by
      simpa [u, Function.comp_def, Set.range_const] using hs
    obtain ⟨m, rfl⟩ := Submonoid.mem_closure_singleton.mp hs'
    have hq' : q ∈ generatedPreordering g := by simpa using hq
    rw [← pow_mul, mul_comm m 2] at heq
    cases m with
    | zero =>
      have hT := (generatedPreordering_isLeast g).1.1
      refine ⟨f ^ 2 * q, hT.2.2 (hT.1 f) hq', 1, le_rfl, ?_⟩
      simp only [Nat.mul_zero, pow_zero] at heq
      have hscaled : f ^ 2 * (1 + q) = f ^ 2 * 0 := congrArg (fun a => f ^ 2 * a) heq
      simpa only [mul_add, mul_one, mul_zero, Nat.mul_one] using hscaled
    | succ m =>
      exact ⟨q, hq', m + 1, Nat.succ_le_succ (Nat.zero_le m), heq⟩
  · rintro ⟨q, hq, m, _, heq⟩ x hx
    have hqv := eval_nonneg_of_mem_generatedPreordering g hx hq
    have hev := congrArg (fun a => MvPolynomial.eval x a) heq
    simp only [map_add, map_pow, map_zero] at hev
    by_contra hn
    have hpower : 0 < MvPolynomial.eval x f ^ (2 * m) :=
      (even_two_mul m).pow_pos hn
    exact (add_pos_of_pos_of_nonneg hpower hqv).ne' hev

end OrderedField

end JointGeometry.GEO13_C03_03
