import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexClosed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCFFactors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ClosureExists
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance

namespace JointGeometry.GEO13

open Polynomial SignType

universe u

/-- The square and odd-degree root conditions characterize algebraic closedness of `R(i)`. -/
theorem squares_and_odd_roots_iff_isAlgClosed_adjoinI
    (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ((∀ x : R, 0 < x → IsSquare x) ∧
      (∀ p : R[X], Odd p.natDegree → ∃ x, p.IsRoot x)) ↔ IsAlgClosed (AdjoinI R) := by
  refine ⟨fun ⟨hsq, hodd⟩ => algClosedAdjoinI R hsq hodd, ?_⟩
  intro hclosed
  let : IsAlgClosed (AdjoinI R) := hclosed
  refine ⟨?_, exists_isRoot_of_odd_natDegree⟩
  intro x hx
  obtain ⟨y, hy⟩ := exists_sq_of_pos x hx
  exact ⟨y, by simpa only [pow_two] using hy.symm⟩

/-- The two conditions in GEO13-C01-02 describe Mathlib's real closed fields. -/
theorem isRealClosed_iff_isAlgClosed_adjoinI
    (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsRealClosed R ↔ IsAlgClosed (AdjoinI R) :=
  (isRealClosed_iff R).trans (squares_and_odd_roots_iff_isAlgClosed_adjoinI R)

section Polynomial

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Every polynomial over a real closed field factors into monic linear and
irreducible quadratic factors, times its leading coefficient. -/
theorem polynomial_factorization_of_isRealClosed (p : R[X]) :
    ∃ s : Multiset R[X],
      p = C p.leadingCoeff * s.prod ∧
      (∀ q ∈ s, q.Monic ∧ ((∃ a : R, q = X - C a) ∨ (Irreducible q ∧ q.natDegree = 2))) ∧
      (p = 0 → s = 0) := by
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  obtain ⟨s, hprod, hfactors, hzero⟩ := polynomial_factorization p
  refine ⟨s, hprod, ?_, hzero⟩
  intro q hq
  obtain ⟨hm, hi, hd | hd⟩ := hfactors q hq
  · refine ⟨hm, Or.inl ⟨-q.coeff 0, ?_⟩⟩
    simpa only [C_neg, sub_neg_eq_add] using hm.eq_X_add_C hd
  · exact ⟨hm, Or.inr ⟨hi, hd⟩⟩

theorem monic_irreducible_quadratic_eval_pos_of_isRealClosed
    (q : R[X]) (hm : q.Monic) (hq : Irreducible q) (hd : q.natDegree = 2) (x : R) :
    0 < q.eval x :=
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  monic_irreducible_quadratic_eval_pos q hm hq hd x

theorem exists_isRoot_of_eval_mul_neg_of_isRealClosed
    (p : R[X]) (a b : R) (hab : a < b) (hneg : p.eval a * p.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, p.IsRoot x :=
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  exists_isRoot_of_eval_mul_neg p a b hab hneg

theorem sign_eq_on_root_free_interval_of_isRealClosed
    (p : R[X]) (s : Set R) (hs : s.OrdConnected)
    (hroot : ∀ x ∈ s, ¬p.IsRoot x) (a : R) (ha : a ∈ s) (b : R) (hb : b ∈ s) :
    sign (p.eval a) = sign (p.eval b) :=
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  sign_eq_on_root_free_interval p s hs hroot a ha b hb

end Polynomial

/-- Every ordered field embeds as an ordered subfield of an algebraic real closed extension. -/
theorem exists_ordered_algebraic_realClosed_extension
    (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ (R : Type u) (field : Field R) (order : LinearOrder R),
      letI : Field R := field
      letI : LinearOrder R := order
      ∃ (_ : IsStrictOrderedRing R) (_ : Algebra F R), IsRealClosure F R :=
  exists_realClosure F

end JointGeometry.GEO13
