import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GroebnerDefs

/-! # Product and chain criteria for bounded critical-pair representations -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K
local notation "E" => Fin n →₀ ℕ

private theorem sup_eq_add_of_inf_eq_zero {a b : E} (h : a ⊓ b = 0) :
    a ⊔ b = a + b := by
  ext s
  have hs := DFunLike.congr_fun h s
  simp only [Finsupp.inf_apply, Finsupp.zero_apply] at hs
  simp only [Finsupp.sup_apply, Finsupp.add_apply]
  omega

private theorem tail_mul_lt (m : MonomialOrder.{0, v} (Fin n)) {g h : P}
    (hg : m.leadingCoeff g = 1)
    (hne : (g - leadingMonomial m g) * h ≠ 0) :
    m.toSyn (m.degree ((g - leadingMonomial m g) * h)) <
      m.toSyn (m.degree g + m.degree h) := by
  have hterm : m.leadingTerm g = leadingMonomial m g := by
    simp [MonomialOrder.leadingTerm, hg, Specs.JointGeometry.Groebner.leadingMonomialValue]
  rw [← hterm] at hne ⊢
  have htail : g - m.leadingTerm g ≠ 0 := (ne_zero_and_ne_zero_of_mul hne).1
  have hlt := m.degree_sub_leadingTerm_lt_degree
    (m.degree_ne_zero_of_sub_leadingTerm_ne_zero htail)
  rw [m.degree_mul' hne, map_add, map_add]
  exact add_lt_add_left hlt _

/-- When the leaders are coprime, the two tails give a bounded certificate. -/
theorem productCriterion (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (i j : Fin G.length)
    (hi : m.leadingCoeff (G.get i) = 1) (hj : m.leadingCoeff (G.get j) = 1)
    (hcoprime : m.degree (G.get i) ⊓ m.degree (G.get j) = 0) :
    isBoundedPairRepresentation m G (G.get i) (G.get j)
      (fun k =>
        (if k = j then G.get i - leadingMonomial m (G.get i) else 0) -
        (if k = i then G.get j - leadingMonomial m (G.get j) else 0)) := by
  classical
  have hlcm := sup_eq_add_of_inf_eq_zero hcoprime
  refine ⟨?_, ?_⟩
  · simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change criticalPolynomial m (G.get i) (G.get j) = _
    rw [criticalPolynomial_of_monic m _ _ hi hj, hlcm, add_tsub_cancel_left,
      add_tsub_cancel_right]
    change leadingMonomial m (G.get j) * G.get i -
        leadingMonomial m (G.get i) * G.get j = _
    ring
  · intro k hne
    dsimp only at hne ⊢
    by_cases hij : i = j
    · subst j
      simp at hne
    by_cases hkj : k = j
    · subst k
      have hji : j ≠ i := Ne.symm hij
      simp only [ite_eq_right hji, sub_zero] at hne ⊢
      rw [hlcm]
      exact tail_mul_lt m hi hne
    by_cases hki : k = i
    · subst k
      simp only [ite_eq_right hij, zero_sub, neg_mul] at hne ⊢
      rw [m.degree_neg, hlcm, add_comm]
      exact tail_mul_lt m hj (neg_ne_zero.mp hne)
    · simp [hki, hkj] at hne

private theorem scale_monomial_mul {a b c : E} (hab : a ≤ b) (hbc : b ≤ c)
    (f : P) :
    monomial (c - b) (1 : K) * (monomial (b - a) (1 : K) * f) =
      monomial (c - a) (1 : K) * f := by
  rw [← mul_assoc, monomial_mul_monomial, one_mul, tsub_add_tsub_cancel hbc hab]

private theorem scaled_degree_lt (m : MonomialOrder.{0, v} (Fin n)) {b c : E}
    (hbc : b ≤ c) {f : P}
    (hf : f ≠ 0 → m.toSyn (m.degree f) < m.toSyn b)
    (hne : monomial (c - b) (1 : K) * f ≠ 0) :
    m.toSyn (m.degree (monomial (c - b) (1 : K) * f)) < m.toSyn c := by
  classical
  have hlt := hf (ne_zero_and_ne_zero_of_mul hne).2
  rw [m.degree_mul' hne, m.degree_monomial, ite_eq_right one_ne_zero, map_add]
  calc
    m.toSyn (c - b) + m.toSyn (m.degree f) < m.toSyn (c - b) + m.toSyn b :=
      add_lt_add_right hlt _
    _ = m.toSyn c := by rw [← map_add, tsub_add_cancel_of_le hbc]

private theorem add_degree_lt (m : MonomialOrder.{0, v} (Fin n)) {f g : P} {c : E}
    (hf : f ≠ 0 → m.toSyn (m.degree f) < m.toSyn c)
    (hg : g ≠ 0 → m.toSyn (m.degree g) < m.toSyn c) (hne : f + g ≠ 0) :
    m.toSyn (m.degree (f + g)) < m.toSyn c := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_add] at hne ⊢
    exact hg hne
  by_cases hg0 : g = 0
  · rw [hg0, add_zero] at hne ⊢
    exact hf hne
  exact m.degree_add_le.trans_lt (sup_lt_iff.mpr ⟨hf hf0, hg hg0⟩)

/-- Combine the oriented certificates through the middle entry. The divisibility
hypothesis permits either subsidiary lcm to equal the target lcm. -/
theorem chainCriterion (m : MonomialOrder.{0, v} (Fin n)) (G : List P)
    (i j k : Fin G.length) (p q : Fin G.length → P)
    (hi : m.leadingCoeff (G.get i) = 1) (hj : m.leadingCoeff (G.get j) = 1)
    (hk : m.leadingCoeff (G.get k) = 1)
    (hdiv : m.degree (G.get j) ≤ m.degree (G.get i) ⊔ m.degree (G.get k))
    (hp : isBoundedPairRepresentation m G (G.get i) (G.get j) p)
    (hq : isBoundedPairRepresentation m G (G.get j) (G.get k) q) :
    let L := m.degree (G.get i) ⊔ m.degree (G.get k)
    let L₁ := m.degree (G.get i) ⊔ m.degree (G.get j)
    let L₂ := m.degree (G.get j) ⊔ m.degree (G.get k)
    isBoundedPairRepresentation m G (G.get i) (G.get k)
      (fun l => monomial (L - L₁) (1 : K) * p l + monomial (L - L₂) (1 : K) * q l) := by
  dsimp only
  let a := m.degree (G.get i)
  let b := m.degree (G.get j)
  let c := m.degree (G.get k)
  let L := a ⊔ c
  let L₁ := a ⊔ b
  let L₂ := b ⊔ c
  have h₁ : L₁ ≤ L := sup_le le_sup_left hdiv
  have h₂ : L₂ ≤ L := sup_le hdiv le_sup_right
  let M₁ : P := monomial (L - L₁) 1
  let M₂ : P := monomial (L - L₂) 1
  have hchain : criticalPolynomial m (G.get i) (G.get k) =
      M₁ * criticalPolynomial m (G.get i) (G.get j) +
        M₂ * criticalPolynomial m (G.get j) (G.get k) := by
    rw [criticalPolynomial_of_monic m _ _ hi hk, criticalPolynomial_of_monic m _ _ hi hj,
      criticalPolynomial_of_monic m _ _ hj hk]
    change monomial (L - a) (1 : K) * G.get i - monomial (L - c) (1 : K) * G.get k =
      monomial (L - L₁) (1 : K) *
          (monomial (L₁ - a) (1 : K) * G.get i - monomial (L₁ - b) (1 : K) * G.get j) +
        monomial (L - L₂) (1 : K) *
          (monomial (L₂ - b) (1 : K) * G.get j - monomial (L₂ - c) (1 : K) * G.get k)
    rw [mul_sub, mul_sub,
      scale_monomial_mul (le_sup_left : a ≤ L₁) h₁,
      scale_monomial_mul (le_sup_right : b ≤ L₁) h₁,
      scale_monomial_mul (le_sup_left : b ≤ L₂) h₂,
      scale_monomial_mul (le_sup_right : c ≤ L₂) h₂]
    ring
  refine ⟨?_, ?_⟩
  · change criticalPolynomial m (G.get i) (G.get k) =
      ∑ l, (M₁ * p l + M₂ * q l) * G.get l
    have hp' : criticalPolynomial m (G.get i) (G.get j) = ∑ l, p l * G.get l := hp.1
    have hq' : criticalPolynomial m (G.get j) (G.get k) = ∑ l, q l * G.get l := hq.1
    rw [hchain, hp', hq', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [add_mul, mul_assoc]
  · intro l
    change (M₁ * p l + M₂ * q l) * G.get l ≠ 0 →
      m.toSyn (m.degree ((M₁ * p l + M₂ * q l) * G.get l)) < m.toSyn L
    rw [add_mul, mul_assoc, mul_assoc]
    exact add_degree_lt m (scaled_degree_lt m h₁ (hp.2 l)) (scaled_degree_lt m h₂ (hq.2 l))

end JointGeometry.Groebner
