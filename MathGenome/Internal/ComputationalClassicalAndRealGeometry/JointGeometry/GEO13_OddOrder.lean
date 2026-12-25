import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OddOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

open scoped BigOperators Polynomial
open Polynomial

abbrev weightedSquares := @Specs.JointGeometry.GEO13.weightedSquares

section Cone

variable {F E : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [CommRing E] [Algebra F E]

private theorem weightedTerm_mem {c : F} (hc : 0 ≤ c) (z : E) :
    algebraMap F E c * z ^ 2 ∈ weightedSquares F E :=
  ⟨1, fun _ => c, fun _ => z, fun _ => hc, by simp⟩

private theorem weightedSquares_add {x y : E} (hx : x ∈ weightedSquares F E)
    (hy : y ∈ weightedSquares F E) : x + y ∈ weightedSquares F E := by
  obtain ⟨m, c, z, hc, rfl⟩ := hx
  obtain ⟨n, d, w, hd, rfl⟩ := hy
  refine ⟨m + n, Fin.append c d, Fin.append z w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hc j
    · simpa using hd j
  · rw [Fin.sum_univ_add]
    simp

private theorem weightedSquares_mul {x y : E} (hx : x ∈ weightedSquares F E)
    (hy : y ∈ weightedSquares F E) : x * y ∈ weightedSquares F E := by
  classical
  obtain ⟨m, c, z, hc, rfl⟩ := hx
  obtain ⟨n, d, w, hd, rfl⟩ := hy
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_, (fun i => c i.1 * d i.2) ∘ e.symm,
    (fun i => z i.1 * w i.2) ∘ e.symm, fun i => mul_nonneg (hc _) (hd _), ?_⟩
  calc
    _ = ∑ i : Fin m × Fin n,
        (algebraMap F E (c i.1) * z i.1 ^ 2) * (algebraMap F E (d i.2) * w i.2 ^ 2) := by
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
    _ = _ := Fintype.sum_equiv e _ _ fun i => by
      simp only [Function.comp_apply, Equiv.symm_apply_apply, map_mul, mul_pow]
      ring

theorem weightedSquares_isLeast (F E : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [CommRing E] [Algebra F E] :
    IsLeast {P : Set E | IsPreordering P ∧ algebraMap F E '' Set.Ici 0 ⊆ P}
      (weightedSquares F E) := by
  refine ⟨⟨⟨fun z => ?_, (fun {_ _} => weightedSquares_add), (fun {_ _} => weightedSquares_mul)⟩, ?_⟩, ?_⟩
  · simpa using weightedTerm_mem (F := F) zero_le_one z
  · rintro _ ⟨a, ha, rfl⟩
    simpa using weightedTerm_mem (E := E) ha 1
  · rintro P ⟨hP, hbase⟩ _ ⟨n, c, z, hc, rfl⟩
    classical
    have hzero : (0 : E) ∈ P := by simpa using hP.1 0
    have hterm (j : Fin n) : algebraMap F E (c j) * z j ^ 2 ∈ P :=
      hP.2.2 (hbase ⟨c j, hc j, rfl⟩) (hP.1 (z j))
    have hsum (s : Finset (Fin n)) : (∑ j ∈ s, algebraMap F E (c j) * z j ^ 2) ∈ P := by
      induction s using Finset.induction_on with
      | empty => simpa using hzero
      | insert j s hj ih => rw [Finset.sum_insert hj]; exact hP.2.1 (hterm j) ih
    exact hsum Finset.univ

end Cone

theorem weightedSquares_proper_iff (F E : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Field E] [Algebra F E] :
    IsProperPreordering (weightedSquares F E) ↔
      ∃ order : LinearOrder E, letI : LinearOrder E := order
        IsStrictOrderedRing E ∧ ∀ a b : F, algebraMap F E a ≤ algebraMap F E b ↔ a ≤ b := by
  have hleast := weightedSquares_isLeast F E
  constructor
  · intro h
    obtain ⟨P, hsub, hmax⟩ := exists_maximal_properPreordering h
    obtain ⟨ord, hord, hcone⟩ := maximal_properPreordering_fieldOrder hmax
    let : LinearOrder E := ord
    let : IsStrictOrderedRing E := hord
    have hpositive (a : F) (ha : 0 ≤ a) : 0 ≤ algebraMap F E a :=
      (hcone _).2 (hsub (hleast.1.2 ⟨a, ha, rfl⟩))
    have hmono : Monotone (algebraMap F E) := fun a b hab => by
      rw [← sub_nonneg, ← map_sub]
      exact hpositive _ (sub_nonneg.mpr hab)
    have hstrict := hmono.strictMono_of_injective (algebraMap F E).injective
    exact ⟨ord, hord, fun _ _ => hstrict.le_iff_le⟩
  · rintro ⟨ord, hord, hres⟩
    let : LinearOrder E := ord
    let : IsStrictOrderedRing E := hord
    refine ⟨hleast.1.1, ?_⟩
    rintro ⟨n, c, z, hc, heq⟩
    have hsum : 0 ≤ ∑ j, algebraMap F E (c j) * z j ^ 2 := Finset.sum_nonneg fun j _ => by
      have hj := (hres 0 (c j)).2 (hc j)
      rw [map_zero] at hj
      exact mul_nonneg hj (sq_nonneg _)
    rw [← heq] at hsum
    exact (not_le_of_gt (neg_neg_of_pos zero_lt_one)) hsum

section Polynomial

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem add_evenDegree_posLeadingCoeff {p q : F[X]}
    (hp : p = 0 ∨ Even p.natDegree ∧ 0 < p.leadingCoeff)
    (hq : q = 0 ∨ Even q.natDegree ∧ 0 < q.leadingCoeff) :
    p + q = 0 ∨ Even (p + q).natDegree ∧ 0 < (p + q).leadingCoeff := by
  rcases hp with rfl | ⟨hp, hlp⟩
  · simpa using hq
  rcases hq with rfl | ⟨hq, hlq⟩
  · simpa using Or.inr ⟨hp, hlp⟩
  right
  rcases lt_trichotomy p.degree q.degree with hlt | heq | hgt
  · rw [natDegree_add_eq_right_of_degree_lt hlt, leadingCoeff_add_of_degree_lt hlt]
    exact ⟨hq, hlq⟩
  · have hpos := add_pos hlp hlq
    have hdeg : (p + q).degree = p.degree := by
      rw [degree_add_eq_of_leadingCoeff_add_ne_zero hpos.ne', heq, max_self]
    rw [natDegree_eq_of_degree_eq hdeg, leadingCoeff_add_of_degree_eq heq hpos.ne']
    exact ⟨hp, hpos⟩
  · rw [natDegree_add_eq_left_of_degree_lt hgt, leadingCoeff_add_of_degree_lt' hgt]
    exact ⟨hp, hlp⟩

private theorem weightedPolynomial_eval_pos {n : ℕ} (c : Fin n → F) (q : Fin n → F[X])
    (hc : ∀ j, 0 ≤ c j) (x : F) :
    0 < (1 + ∑ j, C (c j) * q j ^ 2).eval x := by
  simp only [eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (sq_nonneg _))

private theorem weightedPolynomial_even_pos {n : ℕ} (c : Fin n → F) (q : Fin n → F[X])
    (hc : ∀ j, 0 ≤ c j) :
    Even (1 + ∑ j, C (c j) * q j ^ 2).natDegree ∧
      0 < (1 + ∑ j, C (c j) * q j ^ 2).leadingCoeff := by
  classical
  have hterm (j : Fin n) :
      C (c j) * q j ^ 2 = 0 ∨
        Even (C (c j) * q j ^ 2).natDegree ∧ 0 < (C (c j) * q j ^ 2).leadingCoeff := by
    by_cases hz : c j = 0
    · simp [hz]
    by_cases hq : q j = 0
    · simp [hq]
    right
    rw [natDegree_C_mul hz, natDegree_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
    exact ⟨even_two.mul_right _, mul_pos (lt_of_le_of_ne (hc j) (Ne.symm hz))
      (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hq))⟩
  have hsum (s : Finset (Fin n)) :
      (∑ j ∈ s, C (c j) * q j ^ 2) = 0 ∨
        Even (∑ j ∈ s, C (c j) * q j ^ 2).natDegree ∧
          0 < (∑ j ∈ s, C (c j) * q j ^ 2).leadingCoeff := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact add_evenDegree_posLeadingCoeff (hterm j) ih
  have hone : Even (1 : F[X]).natDegree ∧ 0 < (1 : F[X]).leadingCoeff := by simp
  rcases add_evenDegree_posLeadingCoeff (Or.inr hone) (hsum Finset.univ) with hz | hp
  · simpa [hz] using weightedPolynomial_eval_pos c q hc 0
  · exact hp

private theorem weightedPolynomial_natDegree_le {n : ℕ}
    (c : Fin n → F) (q : Fin n → F[X]) {d : ℕ} (hq : ∀ i, (q i).natDegree < d) :
    (1 + ∑ j, C (c j) * q j ^ 2).natDegree ≤ 2 * (d - 1) := by
  rw [natDegree_one_add]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le ..).trans
  rw [natDegree_pow]
  have := hq i
  omega

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem weightedPolynomial_dvd_iff {n : ℕ} (c : Fin n → F) (q : Fin n → F[X])
    (h : F[X]) :
    h ∣ 1 + ∑ j, C (c j) * q j ^ 2 ↔
      (-1 : AdjoinRoot h) = ∑ j, algebraMap F (AdjoinRoot h) (c j) * AdjoinRoot.mk h (q j) ^ 2 := by
  rw [← AdjoinRoot.mk_eq_zero]
  simp only [map_add, map_one, map_sum, map_mul, map_pow]
  change 1 + (∑ j, algebraMap F (AdjoinRoot h) (c j) * AdjoinRoot.mk h (q j) ^ 2) = 0 ↔ _
  rw [add_comm, add_eq_zero_iff_eq_neg, eq_comm]

private theorem weightedPolynomial_obstruction {h : F[X]} (hm : h.Monic) (h1 : h ≠ 1)
    (hx : (-1 : AdjoinRoot h) ∈ weightedSquares F (AdjoinRoot h)) :
    ∃ n : ℕ, ∃ c : Fin n → F, ∃ q : Fin n → F[X],
      (∀ j, 0 ≤ c j) ∧ (∀ j, (q j).natDegree < h.natDegree) ∧
        h ∣ 1 + ∑ j, C (c j) * q j ^ 2 := by
  obtain ⟨n, c, z, hc, hz⟩ := hx
  let q (j : Fin n) := AdjoinRoot.modByMonicHom hm (z j)
  refine ⟨n, c, q, hc, ?_, (weightedPolynomial_dvd_iff c q h).2 ?_⟩
  · intro j
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (z j)
    rw [show q j = AdjoinRoot.modByMonicHom hm (z j) from rfl, ← hp, AdjoinRoot.modByMonicHom_mk]
    exact natDegree_modByMonic_lt p hm h1
  · have hqz (j) : AdjoinRoot.mk h (q j) = z j := AdjoinRoot.mk_leftInverse hm (z j)
    simpa only [hqz] using hz

theorem weightedSquares_proper_adjoinSqrt (a : F) (ha : 0 < a)
    (_hnonsquare : ∀ b : F, b ^ 2 ≠ a) :
    IsProperPreordering (weightedSquares F (AdjoinRoot (X ^ 2 - C a))) := by
  let h : F[X] := X ^ 2 - C a
  have hm : h.Monic := monic_X_pow_sub_C a (by decide)
  have hd : h.natDegree = 2 := natDegree_X_pow_sub_C
  have h1 : h ≠ 1 := fun heq => by simp [heq] at hd
  refine ⟨(weightedSquares_isLeast F (AdjoinRoot h)).1.1, ?_⟩
  intro hx
  obtain ⟨n, c, q, hc, hq, hdvd⟩ := weightedPolynomial_obstruction hm h1 hx
  let p : F[X] := 1 + ∑ j, C (c j) * q j ^ 2
  have hpos : 0 < p.eval 0 := weightedPolynomial_eval_pos c q hc 0
  have hlc : 0 < p.leadingCoeff := (weightedPolynomial_even_pos c q hc).2
  have hdeg : p.natDegree ≤ 2 := by
    simpa only [hd, Nat.reduceSub, Nat.reduceMul] using weightedPolynomial_natDegree_le c q hq
  obtain ⟨s, hs : p = h * s⟩ := hdvd
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [hs] at hpos
  have hsd : s.natDegree = 0 := by
    rw [hs, natDegree_mul hm.ne_zero hs0, hd] at hdeg
    omega
  have hslc : 0 < s.leadingCoeff := by
    rwa [hs, leadingCoeff_monic_mul hm] at hlc
  have hsc : s = C s.leadingCoeff := by
    rw [← coeff_natDegree, hsd]
    exact eq_C_of_natDegree_eq_zero hsd
  have heval : p.eval 0 = -a * s.leadingCoeff := by
    rw [hs, eval_mul, hsc, eval_C]
    simp [h]
  rw [heval] at hpos
  exact (not_lt_of_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hslc)) hpos

end Polynomial

/-- An odd-degree polynomial has a monic irreducible divisor of odd degree. -/
theorem exists_monic_irreducible_dvd_of_odd_natDegree {K : Type*} [Field K] (p : K[X])
    (hp : Odd p.natDegree) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ Odd g.natDegree ∧ g ∣ p := by
  classical
  revert hp
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul p g hp0 hg ih =>
    intro hp
    rw [natDegree_mul hg.ne_zero hp0] at hp
    by_cases hgodd : Odd g.natDegree
    · exact ⟨normalize g, monic_normalize hg.ne_zero,
        (normalize_associated g).irreducible_iff.mpr hg,
        by simpa only [natDegree_normalize] using hgodd, normalize_dvd_iff.mpr (dvd_mul_right g p)⟩
    · have hodd : Odd p.natDegree :=
        Nat.not_even_iff_odd.mp fun he => hgodd ((Nat.odd_add.mp hp).mpr he)
      obtain ⟨r, hrm, hri, hro, hrd⟩ := ih hodd
      exact ⟨r, hrm, hri, hro, hrd.trans (dvd_mul_left p g)⟩

theorem weightedSquares_proper_adjoinRoot_of_odd {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (h : F[X]) (hm : h.Monic) (hi : Irreducible h)
    (ho : Odd h.natDegree) : IsProperPreordering (weightedSquares F (AdjoinRoot h)) := by
  suffices aux : ∀ (d : ℕ) (f : F[X]), f.natDegree = d → f.Monic →
      Irreducible f → Odd d → IsProperPreordering (weightedSquares F (AdjoinRoot f)) from
    aux h.natDegree h rfl hm hi ho
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hdeg hm hi ho
    refine ⟨(weightedSquares_isLeast F (AdjoinRoot f)).1.1, ?_⟩
    intro hx
    have hf1 : f ≠ 1 := fun hf => hi.not_isUnit (hf ▸ isUnit_one)
    obtain ⟨n, c, q, hc, hq, hdvd⟩ := weightedPolynomial_obstruction hm hf1 hx
    let p : F[X] := 1 + ∑ j, C (c j) * q j ^ 2
    have hp0 : p ≠ 0 := by
      have hpos : 0 < p.eval 0 := weightedPolynomial_eval_pos c q hc 0
      intro hp
      simp [hp] at hpos
    have hpeven : Even p.natDegree := (weightedPolynomial_even_pos c q hc).1
    have hpdeg : p.natDegree ≤ 2 * (d - 1) := hdeg ▸ weightedPolynomial_natDegree_le c q hq
    obtain ⟨s, hs : p = f * s⟩ := hdvd
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp [hs] at hp0
    have hds : p.natDegree = d + s.natDegree := by
      rw [hs, natDegree_mul hi.ne_zero hs0, hdeg]
    have hsodd : Odd s.natDegree := (Nat.even_add'.mp (hds ▸ hpeven)).mp ho
    obtain ⟨g, hgm, hgi, hgo, hgs⟩ := exists_monic_irreducible_dvd_of_odd_natDegree s hsodd
    have hgle : g.natDegree ≤ s.natDegree := natDegree_le_of_dvd hgs hs0
    have hglt : g.natDegree < d := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hproper := ih g.natDegree hglt g rfl hgm hgi hgo
    apply hproper.2
    have hgp : g ∣ p := hgs.trans (by rw [hs]; exact dvd_mul_left s f)
    exact ⟨n, c, fun j => AdjoinRoot.mk g (q j), hc, (weightedPolynomial_dvd_iff c q g).mp hgp⟩

end JointGeometry.GEO13
