import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ComplexCompactness
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountableFieldEmbedding
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace ArithmeticShiftLaws

open Cardinal

universe u v

/-- A finitely solvable countable system over a countable subfield of ℂ has a
simultaneous complex solution when the variables also form a countable type. -/
theorem complexCompactness (K : Subfield ℂ) [Countable K] (σ : Type u) [Countable σ]
    (ι : Type v) [Countable ι] (p : ι → MvPolynomial σ K)
    (h : ∀ s : Finset ι, ∃ x : σ → ℂ, ∀ i ∈ s, MvPolynomial.aeval x (p i) = 0) :
    ∃ x : σ → ℂ, ∀ i, MvPolynomial.aeval x (p i) = 0 := by
  let I := Ideal.span (Set.range p)
  have hI : I ≠ ⊤ := by
    intro htop
    have hone : (1 : MvPolynomial σ K) ∈ I := (Ideal.eq_top_iff_one I).mp htop
    obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hone
    obtain ⟨x, hx⟩ := h c.support
    have he := congrArg (fun q : MvPolynomial σ K ↦ MvPolynomial.aeval x q) hc
    change MvPolynomial.aeval x (∑ i ∈ c.support, c i * p i) =
      MvPolynomial.aeval x (1 : MvPolynomial σ K) at he
    rw [map_sum, map_one] at he
    have hzero : (∑ i ∈ c.support, MvPolynomial.aeval x (c i * p i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_mul, hx i hi, mul_zero]
    exact zero_ne_one (hzero.symm.trans he)
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
  let : M.IsMaximal := hM
  let : Field (MvPolynomial σ K ⧸ M) := Ideal.Quotient.field M
  let : Countable (MvPolynomial σ K) :=
    mk_le_aleph0_iff.mp (MvPolynomial.cardinalMk_le_max_lift.trans (by simp))
  let : Countable (MvPolynomial σ K ⧸ M) :=
    (Ideal.Quotient.mk_surjective (I := M)).countable
  obtain ⟨e⟩ := countableFieldEmbedding K (MvPolynomial σ K ⧸ M)
  let f : MvPolynomial σ K →ₐ[K] ℂ := e.comp (Ideal.Quotient.mkₐ K M)
  refine ⟨f ∘ MvPolynomial.X, fun i ↦ ?_⟩
  rw [← MvPolynomial.aeval_unique f]
  have hp : Ideal.Quotient.mk M (p i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (Set.mem_range_self i)))
  exact (congrArg e hp).trans (map_zero e)

end ArithmeticShiftLaws
