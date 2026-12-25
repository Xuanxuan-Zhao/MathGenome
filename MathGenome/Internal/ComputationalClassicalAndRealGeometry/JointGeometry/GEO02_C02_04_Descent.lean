import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GroebnerDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_04_Descent

namespace JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

universe u v

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K
local notation "E" => (Fin n →₀ ℕ)

private def HasRepresentationBelow (m : MonomialOrder.{0, v} (Fin n))
    (G : List P) (T : E) (f : P) : Prop :=
  ∃ q : Fin G.length → P, f = ∑ i, q i * G.get i ∧
    ∀ i, m.toSyn (m.degree (q i * G.get i)) < m.toSyn T

private theorem degree_monomial_mul_le (m : MonomialOrder.{0, v} (Fin n))
    (a : E) (c : K) (p : P) :
    m.toSyn (m.degree (monomial a c * p)) ≤ m.toSyn (a + m.degree p) := by
  refine m.degree_mul_le.trans ?_
  simpa only [map_add] using add_le_add (m.degree_monomial_le (d := a) c) le_rfl

private theorem monomial_hasRepresentationBelow (m : MonomialOrder.{0, v} (Fin n))
    (G : List P) (T : E) (hT : 0 < m.toSyn T)
    (i : Fin G.length) (a : E) (c : K)
    (ha : m.toSyn (a + m.degree (G.get i)) < m.toSyn T) :
    HasRepresentationBelow m G T (monomial a c * G.get i) := by
  classical
  refine ⟨fun j => if j = i then monomial a c else 0, ?_, ?_⟩
  · simp
  · intro j
    by_cases hij : j = i
    · subst j
      simpa using (degree_monomial_mul_le m a c (G.get i)).trans_lt ha
    · simpa [hij] using hT

private theorem difference_hasRepresentationBelow (m : MonomialOrder.{0, v} (Fin n))
    (G : List P) (T : E) (hT : 0 < m.toSyn T)
    (hmonic : ∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1)
    (hpairs : ∀ i j : Fin G.length, i ≠ j →
      ∃ q, isBoundedPairRepresentation m G (G.get i) (G.get j) q)
    (i j : Fin G.length) (a b : E) (c : K)
    (ha : a + m.degree (G.get i) = T) (hb : b + m.degree (G.get j) = T) :
    HasRepresentationBelow m G T (monomial a c * G.get i - monomial b c * G.get j) := by
  by_cases hij : i = j
  · subst j
    have hab : a = b := add_right_cancel (ha.trans hb.symm)
    refine ⟨fun _ => 0, by simp [hab], fun l => ?_⟩
    simpa using hT
  obtain ⟨q, hq, hbound⟩ := hpairs i j hij
  -- The least common multiple divides the common top monomial.
  let L := m.degree (G.get i) ⊔ m.degree (G.get j)
  have hL : L ≤ T := by
    apply sup_le
    · rw [← ha]
      exact le_add_self
    · rw [← hb]
      exact le_add_self
  have hLa : T - L + (L - m.degree (G.get i)) = a := by
    apply add_right_cancel (b := m.degree (G.get i))
    rw [add_assoc, tsub_add_cancel_of_le le_sup_left, tsub_add_cancel_of_le hL, ha]
  have hLb : T - L + (L - m.degree (G.get j)) = b := by
    apply add_right_cancel (b := m.degree (G.get j))
    rw [add_assoc, tsub_add_cancel_of_le le_sup_right, tsub_add_cancel_of_le hL, hb]
  have hscale :
      monomial a c * G.get i - monomial b c * G.get j =
        monomial (T - L) c * criticalPolynomial m (G.get i) (G.get j) := by
    rw [criticalPolynomial_of_monic m _ _ (hmonic i) (hmonic j)]
    change _ = monomial (T - L) c *
      (monomial (L - m.degree (G.get i)) 1 * G.get i -
       monomial (L - m.degree (G.get j)) 1 * G.get j)
    simp only [mul_sub, ← mul_assoc, monomial_mul_monomial, mul_one, hLa, hLb]
  refine ⟨fun l => monomial (T - L) c * q l, ?_, ?_⟩
  · change criticalPolynomial m (G.get i) (G.get j) = ∑ l, q l * G.get l at hq
    rw [hscale, hq, Finset.mul_sum]
    simp only [mul_assoc]
  · intro l
    rw [mul_assoc]
    by_cases hl : q l * G.get l = 0
    · rw [hl, mul_zero, m.degree_zero, map_zero]
      exact hT
    · refine (degree_monomial_mul_le m _ _ _).trans_lt ?_
      calc
        m.toSyn (T - L + m.degree (q l * G.get l)) < m.toSyn (T - L + L) := by
          simpa only [map_add] using add_lt_add_of_le_of_lt (le_refl (m.toSyn (T - L))) (hbound l hl)
        _ = m.toSyn T := by rw [tsub_add_cancel_of_le hL]

/-- Cancel the block of monomial multiples at the common top exponent using
bounded representations of critical pairs. -/
theorem monomialRepresentationDescent :
    Specs.JointGeometry.Groebner.monomialRepresentationDescentType.{u, v} := by
  classical
  intro n K _ m G hmonic hpairs k g a c f T _ hf hle hlt
  have hT : 0 < m.toSyn T := (m.zero_le _).trans_lt hlt
  let e (i : Fin k) := a i + m.degree (G.get (g i))
  -- Each top summand contributes its scalar to the coefficient at T.
  let d (i : Fin k) := if e i = T then c i else 0
  have hcoeff (i : Fin k) : (monomial (a i) (c i) * G.get (g i)).coeff T = d i := by
    by_cases hi : e i = T
    · have hm : m.toSyn (m.degree (monomial (a i) (c i))) ≤ m.toSyn (a i) :=
        m.degree_monomial_le _
      have hg : (G.get (g i)).coeff (m.degree (G.get (g i))) = 1 := hmonic (g i)
      rw [show d i = c i by simp [d, hi]]
      rw [show T = a i + m.degree (G.get (g i)) from hi.symm,
        m.coeff_mul_of_add_of_degree_le hm le_rfl, hg]
      simp [coeff_monomial]
    · have hi' : m.toSyn (e i) < m.toSyn T :=
        lt_of_le_of_ne (hle i) (fun h => hi (m.toSyn.injective h))
      rw [m.coeff_eq_zero_of_lt ((degree_monomial_mul_le m _ _ _).trans_lt hi')]
      simp [d, hi]
  have hd : ∑ i, d i = 0 := by
    have hz := m.coeff_eq_zero_of_lt hlt
    rw [hf, coeff_sum] at hz
    simpa only [hcoeff] using hz
  -- Subtract a common monic multiple from the top summands with their respective scalars.
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (Fin n) K, ∀ i, e i = T →
      HasRepresentationBelow m G T (monomial (a i) (c i) * G.get (g i) - C (d i) * r) := by
    by_cases hex : ∃ j, e j = T
    · obtain ⟨j, hj⟩ := hex
      refine ⟨monomial (a j) 1 * G.get (g j), fun i hi => ?_⟩
      simpa only [d, ite_eq_left hi, ← mul_assoc, C_mul_monomial, mul_one] using
        difference_hasRepresentationBelow m G T hT hmonic hpairs (g i) (g j) (a i) (a j)
          (c i) hi hj
    · exact ⟨0, fun i hi => (hex ⟨i, hi⟩).elim⟩
  let p (i : Fin k) := monomial (a i) (c i) * G.get (g i) - C (d i) * r
  have hp (i : Fin k) : HasRepresentationBelow m G T (p i) := by
    by_cases hi : e i = T
    · exact hr i hi
    · have hi' : m.toSyn (e i) < m.toSyn T :=
        lt_of_le_of_ne (hle i) (fun h => hi (m.toSyn.injective h))
      simpa [p, d, hi] using monomial_hasRepresentationBelow m G T hT (g i) (a i) (c i) hi'
  have hpSum : f = ∑ i, p i := by
    simp only [p, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hd, map_zero,
      zero_mul, sub_zero]
    exact hf
  choose Q hQ hQbound using hp
  let q (j : Fin G.length) := ∑ i, Q i j
  have hq : f = ∑ j, q j * G.get j := by
    rw [hpSum]
    simp only [q, Finset.sum_mul, hQ]
    exact Finset.sum_comm
  refine ⟨q, hq, ?_, ?_⟩
  · refine hq.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Finset.sum_mul, ← (q j).as_sum]
  · intro j b hb
    have hbound : m.toSyn (m.degree (q j * G.get j)) < m.toSyn T := by
      rw [show q j * G.get j = ∑ i, Q i j * G.get j by simp only [q, Finset.sum_mul]]
      exact m.degree_sum_le.trans_lt
        ((Finset.sup_lt_iff hT).mpr fun i _ => hQbound i j)
    have hqj : q j ≠ 0 := by
      intro hz
      simp [hz] at hb
    have hgj : G.get j ≠ 0 := MonomialOrder.Monic.ne_zero (hmonic j)
    rw [m.degree_mul hqj hgj] at hbound
    refine (show m.toSyn (b + m.degree (G.get j)) ≤
        m.toSyn (m.degree (q j) + m.degree (G.get j)) from ?_).trans_lt hbound
    simpa only [map_add] using add_le_add (m.le_degree hb) le_rfl

end JointGeometry.Groebner
