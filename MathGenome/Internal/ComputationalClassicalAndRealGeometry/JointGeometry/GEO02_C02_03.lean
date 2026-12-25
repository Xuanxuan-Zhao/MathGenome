import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_DivisionDescent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_03
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Leading ideals, standard representations, and normal forms -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

variable (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) (G : List (MvPolynomial (Fin n) K))

/-- Membership of a monic monomial in the leader ideal is divisibility by
one of the listed leaders. -/
theorem monomial_mem_leadingMonomialIdeal_iff (a : Fin n →₀ ℕ) :
    monomial a (1 : K) ∈ leadingMonomialIdeal m G ↔
      ∃ i : Fin G.length, m.degree (G.get i) ≤ a := by
  classical
  change monomial a (1 : K) ∈
    Ideal.span (Set.range fun i : Fin G.length => monomial (m.degree (G.get i)) (1 : K)) ↔ _
  rw [Set.range_comp' (fun d => monomial d (1 : K)) (fun i : Fin G.length => m.degree (G.get i)),
    mem_ideal_span_monomial_image]
  simp [support_monomial]

private theorem leadingMonomial_mem_initialIdeal {f : P} (hf : f ∈ I) (hne : f ≠ 0) :
    leadingMonomial m f ∈ initialIdeal m I :=
  Ideal.subset_span ⟨f, hf, hne, rfl⟩

private theorem sum_mul_get_mem (hG : ∀ g ∈ G, g ∈ I) (q : Fin G.length → P) :
    (∑ i, q i * G.get i) ∈ I :=
  I.sum_mem fun i _ => I.mul_mem_left (q i) (hG _ (G.get_mem i))

/-- An element of the ideal with indivisible support must vanish. -/
theorem eq_zero_of_mem_of_indivisibleSupport (hG : isGroebnerBasis m I G) {f : P}
    (hf : f ∈ I) (hs : hasIndivisibleSupport m G f) : f = 0 := by
  by_contra hne
  have hm : monomial (m.degree f) (1 : K) ∈ leadingMonomialIdeal m G := by
    have hEq : leadingMonomialIdeal m G = initialIdeal m I := hG.2
    rw [hEq]
    exact leadingMonomial_mem_initialIdeal m I hf hne
  obtain ⟨i, hi⟩ := (monomial_mem_leadingMonomialIdeal_iff m G _).mp hm
  exact hs _ (m.degree_mem_support hne) i hi

private theorem remainder_eq_zero (hG : isGroebnerBasis m I G)
    {f r : P} (hf : f ∈ I) {states : List (DivisionState P G.length)}
    {q : Fin G.length → P} (ht : isDivisionTrace m G f states q r) : r = 0 := by
  obtain ⟨he, hs, _⟩ := divisionTraceCorrect m G ht
  have hsum := sum_mul_get_mem I G (fun g hg => (hG.1 g hg).2) q
  have hr := I.sub_mem hf hsum
  rw [he, add_sub_cancel_left] at hr
  exact eq_zero_of_mem_of_indivisibleSupport m I G hG hr hs

private theorem standardRepresentation_of_zeroRemainder (hne : ∀ g ∈ G, g ≠ 0)
    (hz : ∀ f ∈ I, ∀ (states : List (DivisionState P G.length))
      (q : Fin G.length → P) (r : P), isDivisionTrace m G f states q r → r = 0)
    {f : P} (hf : f ∈ I) (hf0 : f ≠ 0) : ∃ q, isStandardRepresentation m G f q := by
  obtain ⟨states, q, r, ht⟩ := divisionTraceExists m G hne f
  obtain ⟨he, _, hb⟩ := divisionTraceCorrect m G ht
  rw [hz f hf states q r ht, add_zero] at he
  exact ⟨q, hf0, he, (hb hf0).1⟩

private theorem exists_leadingSummand {f : P} {q : Fin G.length → P}
    (hq : isStandardRepresentation m G f q) :
    ∃ i, q i * G.get i ≠ 0 ∧ m.degree (q i * G.get i) = m.degree f := by
  classical
  obtain ⟨hf, he, hb⟩ := hq
  have hc : f.coeff (m.degree f) ≠ 0 := mem_support_iff.mp (m.degree_mem_support hf)
  have hcSum : (∑ i, (q i * G.get i).coeff (m.degree f)) ≠ 0 := by
    rw [← coeff_sum, ← he]
    exact hc
  have hs : ∃ i : Fin G.length, (q i * G.get i).coeff (m.degree f) ≠ 0 := by
    by_contra! hall
    exact hcSum (Finset.sum_eq_zero fun i _ => hall i)
  obtain ⟨i, hi⟩ := hs
  have hp : q i * G.get i ≠ 0 := by
    intro hz
    rw [hz] at hi
    exact hi rfl
  have hle := m.le_degree (mem_support_iff.mpr hi)
  exact ⟨i, hp, m.toSyn.injective (le_antisymm (hb i hp) hle)⟩

private theorem isGroebnerBasis_of_standardRepresentation (hG : ∀ g ∈ G, g ≠ 0 ∧ g ∈ I)
    (hs : ∀ f ∈ I, f ≠ 0 → ∃ q, isStandardRepresentation m G f q) :
    isGroebnerBasis m I G := by
  refine ⟨hG, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact leadingMonomial_mem_initialIdeal m I (hG _ (G.get_mem i)).2 (hG _ (G.get_mem i)).1
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, hf0, rfl⟩
    obtain ⟨q, hq⟩ := hs f hf hf0
    obtain ⟨i, hp, he⟩ := exists_leadingSummand m G hq
    have hq0 : q i ≠ 0 := (mul_ne_zero_iff.mp hp).1
    have hg0 : G.get i ≠ 0 := (hG _ (G.get_mem i)).1
    apply (monomial_mem_leadingMonomialIdeal_iff m G _).mpr
    refine ⟨i, ?_⟩
    rw [← he, m.degree_mul hq0 hg0]
    exact le_add_of_nonneg_left zero_le

/-- The leading-ideal criterion is equivalent to vanishing of all division
remainders for elements of the ideal. -/
theorem isGroebnerBasis_iff_zeroRemainder (hG : ∀ g ∈ G, g ≠ 0 ∧ g ∈ I) :
    isGroebnerBasis m I G ↔
      ∀ f ∈ I, ∀ (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
        isDivisionTrace m G f states q r → r = 0 :=
  ⟨fun hb _ hf _ _ _ ht => remainder_eq_zero m I G hb hf ht,
    fun hz => isGroebnerBasis_of_standardRepresentation m I G hG
      (fun _ hf hf0 =>
        standardRepresentation_of_zeroRemainder m I G (fun g hg => (hG g hg).1) hz hf hf0)⟩

/-- The leading-ideal criterion is equivalent to standard representability
of every nonzero element of the ideal. -/
theorem isGroebnerBasis_iff_standardRepresentation (hG : ∀ g ∈ G, g ≠ 0 ∧ g ∈ I) :
    isGroebnerBasis m I G ↔ ∀ f ∈ I, f ≠ 0 → ∃ q, isStandardRepresentation m G f q :=
  ⟨fun hb _ hf hf0 =>
    standardRepresentation_of_zeroRemainder m I G (fun g hg => (hG g hg).1)
      ((isGroebnerBasis_iff_zeroRemainder m I G hG).mp hb) hf hf0,
    isGroebnerBasis_of_standardRepresentation m I G hG⟩

/-- Every coset has a unique representative supported on indivisible monomials. -/
theorem existsUniqueNormalForm (hG : isGroebnerBasis m I G) (c : P ⧸ I) :
    ∃! r : P, Ideal.Quotient.mk I r = c ∧ hasIndivisibleSupport m G r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨states, q, r, ht⟩ := divisionTraceExists m G (fun g hg => (hG.1 g hg).1) f
  obtain ⟨he, hs, _⟩ := divisionTraceCorrect m G ht
  have hr : Ideal.Quotient.mk I r = Ideal.Quotient.mk I f := by
    symm
    apply Ideal.Quotient.eq.mpr
    rw [he, add_sub_cancel_right]
    exact sum_mul_get_mem I G (fun g hg => (hG.1 g hg).2) q
  refine ⟨r, ⟨hr, hs⟩, ?_⟩
  rintro s ⟨hsc, hss⟩
  have hsub : s - r ∈ I := Ideal.Quotient.eq.mp (hsc.trans hr.symm)
  have hsupport : hasIndivisibleSupport m G (s - r) := by
    intro a ha i
    rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin n) s r ha) with ha | ha
    · exact hss a ha i
    · exact hs a ha i
  exact sub_eq_zero.mp (eq_zero_of_mem_of_indivisibleSupport m I G hG hsub hsupport)

/-- A Gröbner basis generates its ideal. -/
theorem span_eq_of_isGroebnerBasis (hG : isGroebnerBasis m I G) :
    Ideal.span {g | g ∈ G} = I := by
  refine le_antisymm (Ideal.span_le.mpr fun g hg => (hG.1 g hg).2) ?_
  intro f hf
  obtain ⟨states, q, r, ht⟩ := divisionTraceExists m G (fun g hg => (hG.1 g hg).1) f
  obtain ⟨he, _, _⟩ := divisionTraceCorrect m G ht
  rw [remainder_eq_zero m I G hG hf ht, add_zero] at he
  rw [he]
  exact sum_mul_get_mem _ G (fun _ hg => Ideal.subset_span hg) q

end JointGeometry.Groebner
