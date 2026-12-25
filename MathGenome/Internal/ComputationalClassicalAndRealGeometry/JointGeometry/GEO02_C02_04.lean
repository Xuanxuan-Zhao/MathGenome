import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_04_Descent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_04
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin

/-! # Buchberger's criterion -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

private theorem generators_nonzero_mem_span (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (hmonic : ∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) :
    ∀ g ∈ G, g ≠ 0 ∧ g ∈ Ideal.span {p : P | p ∈ G} := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.get_of_mem hg
  exact ⟨MonomialOrder.Monic.ne_zero (hmonic i), Ideal.subset_span hg⟩

private theorem criticalPolynomial_mem_span (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (hmonic : ∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) (i j : Fin G.length) :
    criticalPolynomial m (G.get i) (G.get j) ∈ Ideal.span {p : P | p ∈ G} := by
  rw [criticalPolynomial_of_monic m _ _ (hmonic i) (hmonic j)]
  apply Ideal.sub_mem
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (G.get_mem i))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (G.get_mem j))

private theorem boundedPair_of_zeroRemainder (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (i j : Fin G.length) (hG : ∀ g ∈ G, g ≠ 0)
    (hz : ∀ (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
      isDivisionTrace m G (criticalPolynomial m (G.get i) (G.get j)) states q r → r = 0) :
    ∃ q, isBoundedPairRepresentation m G (G.get i) (G.get j) q := by
  let s := criticalPolynomial m (G.get i) (G.get j)
  by_cases hs : s = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · change s = ∑ i : Fin G.length, (0 : P) * G.get i
      simpa using hs
    · simp
  · obtain ⟨states, q, r, ht⟩ := divisionTraceExists m G hG s
    obtain ⟨he, _, hb⟩ := divisionTraceCorrect m G ht
    rw [hz states q r ht, add_zero] at he
    refine ⟨q, he, fun k hk => ((hb hs).1 k hk).trans_lt ?_⟩
    exact criticalPolynomial_support_lt m _ _ _ (m.degree_mem_support hs)

/-- Expand the multiplier supports and enumerate the resulting finite family
of monomial multiples by `Fin`, as required by the descent theorem. -/
private theorem expand_representation (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (q : Fin G.length → P) (T : m.syn)
    (hG : ∀ i : Fin G.length, G.get i ≠ 0)
    (hbound : ∀ i, m.toSyn (m.degree (q i * G.get i)) ≤ T) :
    ∃ (k : ℕ) (g : Fin k → Fin G.length) (a : Fin k → Fin n →₀ ℕ) (c : Fin k → K),
      (∑ i, q i * G.get i) = ∑ i, monomial (a i) (c i) * G.get (g i) ∧
      ∀ i, m.toSyn (a i + m.degree (G.get (g i))) ≤ T := by
  classical
  let A := Σ i : Fin G.length, {b // b ∈ (q i).support}
  let e := Fintype.equivFin A
  let term (x : A) : P := monomial x.2.1 ((q x.1).coeff x.2.1) * G.get x.1
  refine ⟨Fintype.card A, fun i => (e.symm i).1, fun i => (e.symm i).2.1,
    fun i => (q (e.symm i).1).coeff (e.symm i).2.1, ?_, ?_⟩
  · change (∑ i, q i * G.get i) = ∑ i, term (e.symm i)
    calc
      (∑ i, q i * G.get i) =
          ∑ i : Fin G.length, ∑ b ∈ (q i).support,
            monomial b ((q i).coeff b) * G.get i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← (q i).as_sum]
      _ = ∑ x : A, term x := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (Finset.sum_attach (q i).support
          (fun b => monomial b ((q i).coeff b) * G.get i)).symm
      _ = ∑ i, term (e.symm i) := Fintype.sum_equiv e _ _ (by simp)
  · intro i
    let x := e.symm i
    have nonzero {p : P} {b} (hb : b ∈ p.support) : p ≠ 0 := by
      rintro rfl
      simp at hb
    have hx := nonzero x.2.property
    change m.toSyn (x.2.1 + m.degree (G.get x.1)) ≤ T
    refine le_trans ?_ (hbound x.1)
    rw [m.degree_mul hx (hG x.1), map_add, map_add]
    exact add_le_add (m.le_degree x.2.property) le_rfl

private theorem standardRepresentation_of_boundedPairs (m : MonomialOrder.{0, v} (Fin n))
    (G : List P) (hmonic : ∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1)
    (hpairs : ∀ i j : Fin G.length, ∃ q, isBoundedPairRepresentation m G (G.get i) (G.get j) q)
    {f : P} (hf : f ∈ Ideal.span {p : P | p ∈ G}) (hf₀ : f ≠ 0) :
    ∃ q, isStandardRepresentation m G f q := by
  classical
  have hg₀ (i : Fin G.length) : G.get i ≠ 0 := MonomialOrder.Monic.ne_zero (hmonic i)
  have hrange : {p : P | p ∈ G} = Set.range G.get := by
    ext p
    exact List.mem_iff_get
  rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hf
  obtain ⟨q₀, hq₀⟩ := hf
  let bounds : Set m.syn := {T | ∃ q : Fin G.length → P,
    f = ∑ i, q i * G.get i ∧ ∀ i, m.toSyn (m.degree (q i * G.get i)) ≤ T}
  have hne : bounds.Nonempty := by
    refine ⟨Finset.univ.sup (fun i => m.toSyn (m.degree (q₀ i * G.get i))), q₀, hq₀.symm, ?_⟩
    exact fun i => Finset.le_sup (f := fun j => m.toSyn (m.degree (q₀ j * G.get j)))
      (Finset.mem_univ i)
  obtain ⟨T, ⟨q, hq, hbound⟩, hmin⟩ := wellFounded_lt.has_min bounds hne
  by_cases hT : T ≤ m.toSyn (m.degree f)
  · exact ⟨q, hf₀, hq, fun i _ => (hbound i).trans hT⟩
  · have hlt := lt_of_not_ge hT
    have hpos : 0 < T := (m.zero_le _).trans_lt hlt
    obtain ⟨k, g, a, c, hexpand, hterms⟩ := expand_representation m G q T hg₀ hbound
    let t := m.toSyn.symm T
    have ht : m.toSyn t = T := m.toSyn.apply_symm_apply T
    obtain ⟨q', hq', _, hbelow⟩ := monomialRepresentationDescent m G hmonic
      (fun i j _ => hpairs i j) k g a c f t hf₀ (hq.trans hexpand)
      (by simpa only [ht] using hterms) (by simpa only [ht] using hlt)
    let T' := Finset.univ.sup (fun i => m.toSyn (m.degree (q' i * G.get i)))
    have hT' : T' ∈ bounds := ⟨q', hq', fun i =>
      Finset.le_sup (f := fun j => m.toSyn (m.degree (q' j * G.get j))) (Finset.mem_univ i)⟩
    have hlt' : T' < T := by
      apply (Finset.sup_lt_iff hpos).mpr
      intro i _
      by_cases hi : q' i = 0
      · simpa [hi] using hpos
      · rw [m.degree_mul hi (hg₀ i), ← ht]
        exact hbelow i _ (m.degree_mem_support hi)
    exact (hmin T' hT' hlt').elim

/-- Buchberger's criterion in terms of bounded critical-pair representations. -/
theorem buchberger_iff_boundedPairs (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (hmonic : ∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) :
    isGroebnerBasis m (Ideal.span {p : P | p ∈ G}) G ↔
      ∀ i j : Fin G.length, ∃ q, isBoundedPairRepresentation m G (G.get i) (G.get j) q := by
  have hG := generators_nonzero_mem_span m G hmonic
  constructor
  · intro hGB i j
    exact boundedPair_of_zeroRemainder m G i j (fun g hg => (hG g hg).1)
      ((isGroebnerBasis_iff_zeroRemainder m _ G hG).mp hGB _
        (criticalPolynomial_mem_span m G hmonic i j))
  · intro hpairs
    exact (isGroebnerBasis_iff_standardRepresentation m _ G hG).mpr
      (fun _ hf hf₀ => standardRepresentation_of_boundedPairs m G hmonic hpairs hf hf₀)

/-- Buchberger's criterion in terms of vanishing remainders of all critical polynomials. -/
theorem buchberger_iff_zeroRemainders (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (hmonic : ∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) :
    isGroebnerBasis m (Ideal.span {p : P | p ∈ G}) G ↔
      ∀ (i j : Fin G.length) (states : List (DivisionState P G.length)) (q : Fin G.length → P)
        (r : P), isDivisionTrace m G (criticalPolynomial m (G.get i) (G.get j)) states q r →
        r = 0 := by
  have hG := generators_nonzero_mem_span m G hmonic
  constructor
  · intro hGB i j
    exact (isGroebnerBasis_iff_zeroRemainder m _ G hG).mp hGB _
      (criticalPolynomial_mem_span m G hmonic i j)
  · intro hz
    exact (buchberger_iff_boundedPairs m G hmonic).mpr fun i j =>
      boundedPair_of_zeroRemainder m G i j (fun g hg => (hG g hg).1) (hz i j)

end JointGeometry.Groebner
