import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AlgebraicValues
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Lifts

namespace JointFoundations.FND03.Valued
open Polynomial
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L]

theorem monic_root_mem (A : ValuationSubring K) (p : A[X]) (x : K)
    (hp : p.Monic) (hx : p.eval₂ A.subtype x = 0) : x ∈ A := by
  have hi : IsIntegral A x := ⟨p, hp, hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact y.property

theorem finiteValue_pow (A : ValuationSubring K) (x : Kˣ) (n : ℕ) :
    finiteValue A (x ^ n) = n • finiteValue A x := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    change Units.map A.valuation.toMonoidHom 1 = 1
    exact map_one _
  | succ n ih => rw [pow_succ, finiteValue_mul, ih, succ_nsmul]

theorem value_divisible [IsAlgClosed K] (A : ValuationSubring K)
    (g : Gamma A) (n : ℕ) (hn : 0 < n) : ∃ a : Gamma A, n • a = g := by
  obtain ⟨x, rfl⟩ := finiteValue_surjective A g
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hn
  have h : y ≠ 0 := fun e => x.ne_zero (hy.symm.trans (by rw [e, zero_pow hn.ne']))
  refine ⟨finiteValue A (Units.mk0 y h), ?_⟩
  rw [← finiteValue_pow]
  exact congrArg (finiteValue A) (Units.ext (hy))

theorem residue_isAlgClosed [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (Residue A) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  have hl : p ∈ lifts (IsLocalRing.residue A) :=
    (lifts_iff_coeff_lifts p).mpr fun _ => IsLocalRing.residue_surjective _
  obtain ⟨q, hq, hd, hmon⟩ := lifts_and_degree_eq_and_monic hl hm
  have hdeg : (q.map A.subtype).degree ≠ 0 := by
    rw [degree_map_eq_of_injective A.subtype_injective, hd]
    exact (degree_pos_of_irreducible hi).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  rw [IsRoot.def, eval_map] at hx
  let a : A := ⟨x, monic_root_mem A q x hmon hx⟩
  have ha : q.eval a = 0 := by
    apply A.subtype_injective
    rw [map_zero, ← eval₂_at_apply]
    exact hx
  refine ⟨IsLocalRing.residue A a, ?_⟩
  rw [← hq, eval_map, eval₂_at_apply, ha, map_zero]

private theorem tied_terms (B : ValuationSubring L) (s : Finset ℕ) (hs : s.Nonempty)
    (t : ℕ → L) (ht : ∀ i ∈ s, t i ≠ 0) (hz : ∑ i ∈ s, t i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ B.valuation (t i) = B.valuation (t j) := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => B.valuation (t j)) hs
  by_contra h
  have he := B.valuation.map_sum_eq_of_lt (f := t) hi (by
    intro j hj
    obtain ⟨hj, hne⟩ := Finset.mem_sdiff.mp hj
    apply lt_of_le_of_ne (hmax j hj)
    intro e
    rcases lt_or_gt_of_ne (show j ≠ i from fun eq => hne (Finset.mem_singleton.mpr eq)) with l|l
    · exact h ⟨j,hj,i,hi,l,e⟩
    · exact h ⟨i,hi,j,hj,l,e.symm⟩)
  rw [hz, map_zero] at he
  exact ((_root_.map_ne_zero B.valuation).mpr (ht i hi)) he.symm

variable [Algebra K L] [Algebra.IsAlgebraic K L]
    {A : ValuationSubring K} {B : ValuationSubring L}

theorem value_torsion (h : IsValuedEmbedding A B (algebraMap K L)) (g : Gamma B) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Gamma A, n • g = valueMap h a := by
  obtain ⟨x, rfl⟩ := finiteValue_surjective B g
  obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (x : L)
  rw [aeval_def, eval₂_eq_sum, sum_def] at hx
  let f := algebraMap K L
  let t := fun i => f (p.coeff i) * (x : L) ^ i
  have ht : ∀ i ∈ p.support, t i ≠ 0 := fun i hi =>
    mul_ne_zero ((_root_.map_ne_zero f).mpr (mem_support_iff.mp hi)) (pow_ne_zero i x.ne_zero)
  obtain ⟨i, hi, j, hj, hij, he⟩ := tied_terms B p.support (support_nonempty.mpr hp) t ht hx
  let a := Units.mk0 (p.coeff i) (mem_support_iff.mp hi)
  let b := Units.mk0 (p.coeff j) (mem_support_iff.mp hj)
  have eq : finiteValue B (Units.map f.toMonoidHom a * x ^ i) =
      finiteValue B (Units.map f.toMonoidHom b * x ^ j) := by
    exact Units.ext he
  rw [finiteValue_mul, finiteValue_mul, finiteValue_pow, finiteValue_pow,
    ← valueMap_finiteValue h, ← valueMap_finiteValue h] at eq
  refine ⟨j-i, Nat.sub_pos_of_lt hij, finiteValue A a - finiteValue A b, ?_⟩
  rw [sub_nsmul _ hij.le, sub_eq_add_neg, valueMap_add, (side_embeddings h).2.2.2.1,
    ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm, ← eq, add_comm]

private theorem normalize_equation (A : ValuationSubring K) (p : K[X]) (hp : p ≠ 0) :
    ∃ q : A[X], q.map (IsLocalRing.residue A) ≠ 0 ∧
      ∃ c : K, q.map A.subtype = C c * p := by
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image (fun n => A.valuation (p.coeff n))
    (support_nonempty.mpr hp)
  have hn := mem_support_iff.mp hi
  let r := C (p.coeff i)⁻¹ * p
  have hl : r ∈ lifts A.subtype := by
    apply (lifts_iff_coeff_lifts r).mpr
    intro n
    have hm : r.coeff n ∈ A := by
      rw [show r = C (p.coeff i)⁻¹ * p from rfl, coeff_C_mul, mul_comm,
        ← div_eq_mul_inv, ← divides_iff_div_mem hn]
      by_cases hs : n ∈ p.support
      · exact hmax n hs
      · simp [Divides, notMem_support_iff.mp hs]
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hl
  refine ⟨q, ?_, _, hq⟩
  have hc : q.coeff i = 1 := by
    apply A.subtype_injective
    rw [← coeff_map, hq, map_one]
    simp [r, coeff_C_mul, hn]
  intro hz
  have e := congrArg (fun z => coeff z i) hz
  simp [coeff_map, hc] at e

theorem residue_algebraic (h : IsValuedEmbedding A B (algebraMap K L)) :
    letI := (residueMap h).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue B) := by
  let := (residueMap h).toAlgebra
  constructor
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := B) z
  obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (x : L)
  obtain ⟨q, hq, c, hc⟩ := normalize_equation A p hp
  have he : q.eval₂ (integralMap h) x = 0 := by
    apply B.subtype_injective
    rw [hom_eval₂, map_zero]
    change q.eval₂ ((algebraMap K L).comp A.subtype) (x : L) = 0
    rw [← eval₂_map, hc, ← aeval_def, map_mul, hx, mul_zero]
  refine ⟨_, hq, ?_⟩
  rw [aeval_def, eval₂_map]
  have comm : (residueMap h).comp (IsLocalRing.residue A) =
      (IsLocalRing.residue B).comp (integralMap h) :=
    RingHom.ext fun a => IsLocalRing.ResidueField.map_residue (integralMap h) a
  change q.eval₂ ((residueMap h).comp (IsLocalRing.residue A)) (IsLocalRing.residue B x) = 0
  rw [comm, ← hom_eval₂, he, map_zero]

end JointFoundations.FND03.Valued
