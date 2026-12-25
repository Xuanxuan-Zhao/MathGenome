import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01_Dickson
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_07_Reduced
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-! # Canonical reduced Gröbner bases -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]
local notation "P" => MvPolynomial (Fin n) K
local notation "E" => (Fin n →₀ ℕ)
variable (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K))

private def initialExponents (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) : Set E :=
  {a | monomial a (1 : K) ∈ initialIdeal m I}

private theorem leader_mem_initial (I : Ideal (MvPolynomial (Fin n) K)) {g : P} (hg : g ∈ I) (hn : g ≠ 0) :
    m.degree g ∈ initialExponents m I :=
  Ideal.subset_span ⟨g, hg, hn, rfl⟩

private theorem initialIdeal_span_leaders :
    initialIdeal m I = Ideal.span ((fun a => monomial a (1 : K)) ''
      {a | ∃ g ∈ I, g ≠ 0 ∧ m.degree g = a}) := by
  change Ideal.span {p | ∃ g ∈ I, g ≠ 0 ∧ p = leadingMonomial m g} = _
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨g, hg, hn, rfl⟩
    exact ⟨m.degree g, ⟨g, hg, hn, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, hn, rfl⟩, rfl⟩
    exact ⟨g, hg, hn, rfl⟩

private theorem exists_ideal_member_of_minimal {a : E}
    (ha : Minimal (· ∈ initialExponents m I) a) :
    ∃ g ∈ I, g ≠ 0 ∧ m.degree g = a := by
  classical
  have hmem : monomial a (1 : K) ∈ initialIdeal m I := ha.1
  rw [initialIdeal_span_leaders m I, mem_ideal_span_monomial_image] at hmem
  obtain ⟨b, ⟨g, hg, hn, rfl⟩, hle⟩ := hmem a (by simp [support_monomial])
  exact ⟨g, hg, hn, (ha.eq_of_ge (leader_mem_initial m I hg hn) hle).symm⟩

private theorem exists_basis_member_of_minimal {G : List P} (hG : isGroebnerBasis m I G)
    {a : E} (ha : Minimal (· ∈ initialExponents m I) a) :
    ∃ g ∈ G, m.degree g = a := by
  have he : leadingMonomialIdeal m G = initialIdeal m I := hG.2
  have hmem : monomial a (1 : K) ∈ leadingMonomialIdeal m G := by
    rw [he]
    exact ha.1
  obtain ⟨i, hi⟩ := (monomial_mem_leadingMonomialIdeal_iff m G a).mp hmem
  obtain ⟨hn, hg⟩ := hG.1 _ (G.get_mem i)
  exact ⟨G.get i, G.get_mem i, (ha.eq_of_ge (leader_mem_initial m I hg hn) hi).symm⟩

private theorem ofFn_minimal_leaders
    (p : {a : E // Minimal (· ∈ initialExponents m I) a} → P)
    (hp : ∀ a, p a ≠ 0 ∧ p a ∈ I ∧ m.degree (p a) = a.val) :
    ∃ G, isGroebnerBasis m I G ∧
      (∀ i j : Fin G.length, i ≠ j → ¬ m.degree (G.get j) ≤ m.degree (G.get i)) ∧
      ∀ g, g ∈ G ↔ ∃ a, p a = g := by
  classical
  let A := {a : E // Minimal (· ∈ initialExponents m I) a}
  let : Fintype A := (Dickson.finiteMinima n (initialExponents m I)).fintype
  let e := (Fintype.equivFin A).symm
  let G := List.ofFn (p ∘ e)
  have hmem (g : P) : g ∈ G ↔ ∃ a, p a = g := by
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨a, ha⟩ =>
      ⟨e.symm a, by simpa [Function.comp_def] using ha⟩⟩
  have hGI (g : P) (hg : g ∈ G) : g ≠ 0 ∧ g ∈ I := by
    obtain ⟨a, rfl⟩ := (hmem g).mp hg
    exact ⟨(hp a).1, (hp a).2.1⟩
  refine ⟨G, ⟨hGI, le_antisymm ?_ ?_⟩, ?_, hmem⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact leader_mem_initial m I (hGI _ (G.get_mem i)).2 (hGI _ (G.get_mem i)).1
  · apply Ideal.span_le.mpr
    rintro _ ⟨g, hg, hn, rfl⟩
    obtain ⟨a, hle, ha⟩ := Dickson.existsMinimalLE n (initialExponents m I)
      (m.degree g) (leader_mem_initial m I hg hn)
    have hpa : p ⟨a, ha⟩ ∈ G := (hmem _).mpr ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hpa
    apply (monomial_mem_leadingMonomialIdeal_iff m G _).mpr
    exact ⟨i, hi ▸ (hp ⟨a, ha⟩).2.2.symm ▸ hle⟩
  · intro i j hij hle
    simp only [G, List.get_ofFn, Function.comp_apply, (hp _).2.2] at hle
    have he := (e (Fin.cast (by simp [G]) i)).property.eq_of_ge
      (e (Fin.cast (by simp [G]) j)).property.1 hle
    exact hij (Fin.cast_injective _ (e.injective (Subtype.ext he)))

private theorem exists_groebnerBasis :
    ∃ G, isGroebnerBasis m I G := by
  classical
  have h (a : {a : E // Minimal (· ∈ initialExponents m I) a}) :
      ∃ g, g ≠ 0 ∧ g ∈ I ∧ m.degree g = a.val := by
    obtain ⟨g, hI, hn, he⟩ := exists_ideal_member_of_minimal m I a.property
    exact ⟨g, hn, hI, he⟩
  choose p hp using h
  obtain ⟨G, hG, _, _⟩ := ofFn_minimal_leaders m I p hp
  exact ⟨G, hG⟩

/-- The leading exponents of a reduced basis are exactly the minimal exponents
of monomials in the initial ideal. -/
theorem reducedGroebnerBasisMinimalLeaders (H : List P) (hH : isReducedGroebnerBasis m I H)
    (a : E) :
    (∃ h ∈ H, m.degree h = a) ↔
      Minimal (fun b : E => monomial b (1 : K) ∈ initialIdeal m I) a := by
  refine ⟨?_, exists_basis_member_of_minimal m I hH.1⟩
  rintro ⟨h, hh, rfl⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hh
  have hi := hH.1.1 _ (H.get_mem i)
  refine ⟨leader_mem_initial m I hi.2 hi.1, ?_⟩
  intro b hb hbi
  have he : leadingMonomialIdeal m H = initialIdeal m I := hH.1.2
  have hb' : monomial b (1 : K) ∈ leadingMonomialIdeal m H := by
    rw [he]
    exact hb
  obtain ⟨j, hj⟩ := (monomial_mem_leadingMonomialIdeal_iff m H b).mp hb'
  have hij : i = j := by
    by_contra hne
    exact hH.2.2.1 i j hne (hj.trans hbi)
  simpa [hij] using hj

private theorem normalize_properties {g : P} (hg : g ≠ 0) :
    m.degree (C (m.leadingCoeff g)⁻¹ * g) = m.degree g ∧
    m.leadingCoeff (C (m.leadingCoeff g)⁻¹ * g) = 1 := by
  have hc := m.leadingCoeff_ne_zero_iff.mpr hg
  rw [m.degree_mul (C_ne_zero.mpr (inv_ne_zero hc)) hg, m.degree_C, zero_add]
  rw [m.leadingCoeff_mul, m.leadingCoeff_C, inv_mul_cancel₀ hc]
  exact ⟨rfl, rfl⟩

private theorem standard_iff_indivisible {G : List P} (hG : isGroebnerBasis m I G) (f : P) :
    hasStandardSupport (initialIdeal m I) f ↔ hasIndivisibleSupport m G f := by
  have he : leadingMonomialIdeal m G = initialIdeal m I := hG.2
  constructor
  · intro h a ha i hi
    apply h a ha
    rw [← he]
    exact (monomial_mem_leadingMonomialIdeal_iff m G a).mpr ⟨i, hi⟩
  · intro h a ha hm
    rw [← he] at hm
    obtain ⟨i, hi⟩ := (monomial_mem_leadingMonomialIdeal_iff m G a).mp hm
    exact h a ha i hi

private theorem eq_of_monic_of_standard_tails {G : List P} (hG : isGroebnerBasis m I G)
    {g h : P} (hg : g ∈ I) (hh : h ∈ I) (hd : m.degree g = m.degree h)
    (hgm : m.leadingCoeff g = 1) (hhm : m.leadingCoeff h = 1)
    (hgs : hasStandardSupport (initialIdeal m I) (g - m.leadingTerm g))
    (hhs : hasStandardSupport (initialIdeal m I) (h - m.leadingTerm h)) : g = h := by
  have ht : m.leadingTerm g = m.leadingTerm h := by
    simp only [MonomialOrder.leadingTerm, hd, hgm, hhm]
  have hsub : g - h = (g - m.leadingTerm g) - (h - m.leadingTerm h) := by
    rw [ht, sub_sub_sub_cancel_right]
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_of_indivisibleSupport m I G hG (I.sub_mem hg hh)
  apply (standard_iff_indivisible m I hG _).mp
  rw [hsub]
  intro a ha
  rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin n) _ _ ha) with ha | ha
  · exact hgs a ha
  · exact hhs a ha

private theorem reduced_nodup {G : List P} (hG : isReducedGroebnerBasis m I G) : G.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  by_contra hne
  exact hG.2.2.1 i j hne (hij ▸ le_rfl)

/-- Reduced Gröbner bases of the same ideal and order differ only by list order. -/
theorem reducedGroebnerBasisPerm (G H : List P)
    (hG : isReducedGroebnerBasis m I G) (hH : isReducedGroebnerBasis m I H) :
    G.Perm H := by
  classical
  have hsubset (A B : List P) (hA : isReducedGroebnerBasis m I A)
      (hB : isReducedGroebnerBasis m I B) : A ⊆ B := by
    intro g hg
    have hmin := (reducedGroebnerBasisMinimalLeaders m I A hA (m.degree g)).mp ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hd⟩ := (reducedGroebnerBasisMinimalLeaders m I B hB _).mpr hmin
    have he := eq_of_monic_of_standard_tails m I hA.1 (hA.1.1 g hg).2 (hB.1.1 h hh).2
      hd.symm (hA.2.1 g hg) (hB.2.1 h hh) (hA.2.2.2 g hg) (hB.2.2.2 h hh)
    exact he.symm ▸ hh
  exact (List.perm_ext_iff_of_nodup (reduced_nodup m I hG) (reduced_nodup m I hH)).mpr
    (fun g => ⟨fun hg => hsubset G H hG hH hg, fun hg => hsubset H G hH hG hg⟩)

private theorem tail_reduction_properties {G : List P} (hG : isGroebnerBasis m I G)
    {g : P} (hg : g ∈ G) {states : List (DivisionState P G.length)}
    {q : Fin G.length → P} {r : P}
    (ht : isDivisionTrace m G
      (C (m.leadingCoeff g)⁻¹ * g - leadingMonomial m g) states q r) :
    let h := leadingMonomial m g + r
    h ∈ I ∧ m.degree h = m.degree g ∧ m.leadingCoeff h = 1 ∧
      hasStandardSupport (initialIdeal m I) (h - m.leadingTerm h) := by
  classical
  let u := C (m.leadingCoeff g)⁻¹ * g
  let l := leadingMonomial m g
  let h := l + r
  change h ∈ I ∧ m.degree h = m.degree g ∧ m.leadingCoeff h = 1 ∧
    hasStandardSupport (initialIdeal m I) (h - m.leadingTerm h)
  obtain ⟨hg0, hgI⟩ := hG.1 g hg
  obtain ⟨hud, hum⟩ := normalize_properties m hg0
  have hul : m.leadingTerm u = l := by
    change monomial (m.degree u) (m.leadingCoeff u) = monomial (m.degree g) 1
    rw [hud, hum]
  obtain ⟨he, hs, hb⟩ := divisionTraceCorrect m G ht
  change u - l = (∑ i, q i * G.get i) + r at he
  have hu : u ∈ I := I.mul_mem_left _ hgI
  have hdiff : u - h = ∑ i, q i * G.get i := by
    change u - (l + r) = _
    rw [← sub_sub, he, add_sub_cancel_right]
  have hI : h ∈ I := by
    have hsum : (∑ i, q i * G.get i) ∈ I :=
      I.sum_mem fun i _ => I.mul_mem_left _ (hG.1 _ (G.get_mem i)).2
    have hh := I.sub_mem hu hsum
    rw [← hdiff, sub_sub_cancel] at hh
    exact hh
  have hld : m.degree l = m.degree g := by
    rw [← hul, m.degree_leadingTerm, hud]
  have hlm : m.leadingCoeff l = 1 := by
    rw [← hul, m.leadingCoeff_leadingTerm, hum]
  have hdlc : m.degree h = m.degree g ∧ m.leadingCoeff h = 1 := by
    by_cases hr : r = 0
    · simpa only [h, hr, add_zero] using And.intro hld hlm
    have hf : u - l ≠ 0 := by
      intro hf
      exact hr ((isGroebnerBasis_iff_zeroRemainder m I G hG.1).mp hG _
        (hf.symm ▸ I.zero_mem) states q r ht)
    have hf' : u - m.leadingTerm u ≠ 0 := by simpa only [hul] using hf
    have hlt := m.degree_sub_leadingTerm_lt_degree
      (m.degree_ne_zero_of_sub_leadingTerm_ne_zero hf')
    rw [hul, hud] at hlt
    have hrlt : m.toSyn (m.degree r) < m.toSyn (m.degree l) := by
      rw [hld]
      exact ((hb hf).2 hr).trans_lt hlt
    exact ⟨(m.degree_add_of_lt hrlt).trans hld, (m.leadingCoeff_add_of_lt hrlt).trans hlm⟩
  have hterm : m.leadingTerm h = l := by
    change monomial (m.degree h) (m.leadingCoeff h) = monomial (m.degree g) 1
    rw [hdlc.1, hdlc.2]
  refine ⟨hI, hdlc.1, hdlc.2, ?_⟩
  rw [hterm, show h - l = r from add_sub_cancel_left l r]
  exact (standard_iff_indivisible m I hG r).mpr hs

/-- Normalize one basis element per minimal leader, and replace its tail by the
remainder of division by the original basis. Every such choice yields the
same reduced basis up to order. -/
theorem existsReducedGroebnerBasisFromBasis (G : List P) (hG : isGroebnerBasis m I G) :
    ∃ H : List P, isReducedGroebnerBasis m I H ∧
      ∀ h : P, h ∈ H ↔
        ∃ g ∈ G,
          Minimal (fun b : E => monomial b (1 : K) ∈ initialIdeal m I) (m.degree g) ∧
          ∃ (states : List (DivisionState P G.length)) (q : Fin G.length → P) (r : P),
            isDivisionTrace m G
              (C (m.leadingCoeff g)⁻¹ * g - leadingMonomial m g) states q r ∧
            h = leadingMonomial m g + r := by
  classical
  let A := {a : E // Minimal (· ∈ initialExponents m I) a}
  have hselect (a : A) : ∃ g : P, g ∈ G ∧ m.degree g = a.val := by
    obtain ⟨g, hg, hd⟩ := exists_basis_member_of_minimal m I hG a.property
    exact ⟨g, hg, hd⟩
  choose g hg using hselect
  have hdiv (a : A) := divisionTraceExists m G (fun p hp => (hG.1 p hp).1)
    (C (m.leadingCoeff (g a))⁻¹ * g a - leadingMonomial m (g a))
  choose states q r ht using hdiv
  let p (a : A) := leadingMonomial m (g a) + r a
  have hp (a : A) : p a ∈ I ∧ m.degree (p a) = a.val ∧ m.leadingCoeff (p a) = 1 ∧
      hasStandardSupport (initialIdeal m I) (p a - m.leadingTerm (p a)) := by
    obtain ⟨hi, hd, hc, hs⟩ := tail_reduction_properties m I hG (hg a).1 (ht a)
    exact ⟨hi, hd.trans (hg a).2, hc, hs⟩
  obtain ⟨H, hH, hmin, hmem⟩ := ofFn_minimal_leaders m I p (fun a =>
    ⟨MonomialOrder.Monic.ne_zero (m := m) (hp a).2.2.1, (hp a).1, (hp a).2.1⟩)
  refine ⟨H, ⟨hH, ?_, hmin, ?_⟩, ?_⟩
  · intro h hh
    obtain ⟨a, rfl⟩ := (hmem h).mp hh
    exact (hp a).2.2.1
  · intro h hh
    obtain ⟨a, rfl⟩ := (hmem h).mp hh
    exact (hp a).2.2.2
  · intro h
    constructor
    · intro hh
      obtain ⟨a, rfl⟩ := (hmem h).mp hh
      exact ⟨g a, (hg a).1, (hg a).2.symm ▸ a.property, states a, q a, r a, ht a, rfl⟩
    · rintro ⟨f, hf, hfm, s, qs, rem, htrace, rfl⟩
      let a : A := ⟨m.degree f, hfm⟩
      obtain ⟨hi, hd, hc, hs⟩ := tail_reduction_properties m I hG hf htrace
      have he := eq_of_monic_of_standard_tails m I hG hi (hp a).1
        (hd.trans (hp a).2.1.symm) hc (hp a).2.2.1 hs (hp a).2.2.2
      exact (hmem _).mpr ⟨a, he.symm⟩

/-- Every ideal has a reduced Gröbner basis for the given order. -/
theorem existsReducedGroebnerBasis (I : Ideal P) :
    ∃ H : List P, isReducedGroebnerBasis m I H := by
  obtain ⟨G, hG⟩ := exists_groebnerBasis m I
  obtain ⟨H, hH, _⟩ := existsReducedGroebnerBasisFromBasis m I G hG
  exact ⟨H, hH⟩

/-- The reduced Gröbner basis of the zero ideal is the empty list. -/
theorem reducedGroebnerBasisBot (H : List P) :
    isReducedGroebnerBasis m (⊥ : Ideal P) H ↔ H = [] := by
  constructor
  · intro hH
    cases H with
    | nil => rfl
    | cons g G =>
      obtain ⟨hn, hg⟩ := hH.1.1 g (List.mem_cons_self)
      exact (hn (Ideal.mem_bot.mp hg)).elim
  · rintro rfl
    refine ⟨⟨by simp, le_antisymm ?_ ?_⟩, by simp, ?_, by simp⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, _⟩
      exact Fin.elim0 i
    · apply Ideal.span_le.mpr
      rintro _ ⟨g, hg, hn, _⟩
      exact (hn (Ideal.mem_bot.mp hg)).elim
    · intro i
      exact Fin.elim0 i

end JointGeometry.Groebner
