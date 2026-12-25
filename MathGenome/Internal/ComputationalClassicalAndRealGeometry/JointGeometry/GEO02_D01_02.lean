import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_01_Average
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_02_Powers
import Mathlib.RingTheory.Adjoin.Basic

namespace JointGeometry.GEO02.Invariants

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G] [Fintype G]

/-- Noether's degree bound for the semantic matrix action. -/
theorem adjoin_bounded_invariants (A : MatrixRepresentation k n G)
    {p : ℕ} [CharP k p] (hp : p = 0 ∨ Fintype.card G < p) :
    Algebra.adjoin k {f : MvPolynomial (Fin n) k |
      f ∈ fixedSubalgebra A ∧ ∃ d : ℕ, d ≤ Fintype.card G ∧ f.IsHomogeneous d} =
      fixedSubalgebra A := by
  classical
  let S := MvPolynomial (Fin n) k
  let B := Algebra.adjoin k {f : S |
    f ∈ fixedSubalgebra A ∧ ∃ d : ℕ, d ≤ Fintype.card G ∧ f.IsHomogeneous d}
  change B = fixedSubalgebra A
  have hcard : IsUnit (Fintype.card G : k) := by
    have hm : 0 < Fintype.card G := Fintype.card_pos
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hdvd := (CharP.cast_eq_zero_iff k p (Fintype.card G)).mp hz
    rcases hp with rfl | hlt
    · exact hm.ne' (zero_dvd_iff.mp hdvd)
    · exact (not_le_of_gt hlt) (Nat.le_of_dvd hm hdvd)
  have hform : ∀ (d : ℕ) (f : S), f.IsHomogeneous d → f ∈ fixedSubalgebra A → f ∈ B := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hf hfix
      by_cases hd : d ≤ Fintype.card G
      · exact Algebra.subset_adjoin ⟨hfix, d, hd, hf⟩
      have hj := isHomogeneous_mem_boundedInvariantIdeal A hp (le_of_lt (lt_of_not_ge hd)) f hf
      -- Keep the degree bounded by projecting each multiple of a generator.
      have projected_mem : ∀ x ∈ boundedInvariantIdeal A, ∀ r : S,
          reynolds A (homogeneousComponent d (r * x)) ∈ B := by
        intro x hx
        unfold boundedInvariantIdeal at hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨hxfix, e, he, hem, hxdeg⟩ := hx
          intro r
          have hxB : x ∈ B := Algebra.subset_adjoin ⟨hxfix, e, hem, hxdeg⟩
          have hsum :
              r * x = ∑ i ∈ Finset.range (r.totalDegree + 1),
                x * homogeneousComponent i r := by
            rw [← Finset.mul_sum, sum_homogeneousComponent, mul_comm]
          rw [hsum, map_sum, map_sum]
          apply B.sum_mem
          intro i _
          have hcomp := homogeneousComponent_isHomogeneous i r
          rw [homogeneousComponent_of_mem (hxdeg.mul hcomp)]
          split_ifs with hdi
          · rw [reynolds_mul_of_fixed A hxfix]
            exact B.mul_mem hxB (ih i (by omega) _ (reynolds_mem_degree A i hcomp)
              (reynolds_mem_fixed A _))
          · rw [map_zero]
            exact B.zero_mem
        | zero =>
          intro r
          simp
        | add x y _ _ hx hy =>
          intro r
          rw [mul_add, map_add, map_add]
          exact B.add_mem (hx r) (hy r)
        | smul a x _ hx =>
          intro r
          change reynolds A (homogeneousComponent d (r * (a * x))) ∈ B
          rw [← mul_assoc]
          exact hx (r * a)
      have h := projected_mem f hj 1
      rwa [one_mul, homogeneousComponent_eq_self hf, reynolds_of_fixed A hcard hfix] at h
  refine le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) ?_
  intro f hf
  have hsum := congrArg (reynolds A) (sum_homogeneousComponent f)
  rw [map_sum, reynolds_of_fixed A hcard hf] at hsum
  rw [← hsum]
  apply B.sum_mem
  intro d _
  exact hform d _ (reynolds_mem_degree A d (homogeneousComponent_mem d f))
    (reynolds_mem_fixed A _)

/-- The bound for the list of matrices over an effectively presented field. -/
theorem noether_degree_bound : Specs.GEO02.D01_02.noetherDegreeBound := by
  intro k _ n G _ effective input p _ hp
  exact @adjoin_bounded_invariants k _ n G _ input.fintype input.representation p _ hp

end JointGeometry.GEO02.Invariants
