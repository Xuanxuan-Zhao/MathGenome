import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GroebnerDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_DivisionDescent
import Mathlib.Tactic.Abel

/-! # Ordered multivariate division -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial
open Specs.JointGeometry.Groebner (divisionInvariant)
open scoped BigOperators

variable {n : ℕ} {K : Type u} [Field K]

variable (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K))

private noncomputable abbrev orderedDegree (p : MvPolynomial (Fin n) K) :=
  m.toWithBotSyn (m.withBotDegree p)

/-- A nonterminal state has a step using the first eligible divisor, if any. -/
theorem divisionStepExists (s : DivisionState (MvPolynomial (Fin n) K) G.length) (hp : s.pending ≠ 0) :
    ∃ t, divisionStep m G s t := by
  classical
  let eligible : Set (Fin G.length) := {i | m.degree (G.get i) ≤ m.degree s.pending}
  by_cases h : eligible.Nonempty
  · obtain ⟨i, hi, hfirst⟩ := wellFounded_lt.has_min eligible h
    exact ⟨_, hp, Or.inl ⟨i, hi, fun j hji hj => hfirst j hj hji, rfl⟩⟩
  · exact ⟨_, hp, Or.inr ⟨fun i hi => h ⟨i, hi⟩, rfl⟩⟩

private theorem multiplier_mul_leading (p g : MvPolynomial (Fin n) K) (hp : p ≠ 0) (hg : g ≠ 0)
    (hd : m.degree g ≤ m.degree p) :
    m.degree (divisionMultiplier m p g * g) = m.degree p ∧
      m.leadingCoeff (divisionMultiplier m p g * g) = m.leadingCoeff p := by
  classical
  have hcp := m.leadingCoeff_ne_zero_iff.mpr hp
  have hcg := m.leadingCoeff_ne_zero_iff.mpr hg
  have hc : m.leadingCoeff p / m.leadingCoeff g ≠ 0 := div_ne_zero hcp hcg
  change m.degree (monomial _ _ * g) = _ ∧ m.leadingCoeff (monomial _ _ * g) = _
  constructor
  · rw [m.degree_mul (by simp [hc]) hg, m.degree_monomial, ite_eq_right (fun h => (hc h).elim),
      tsub_add_cancel_of_le hd]
  · rw [m.leadingCoeff_mul, m.leadingCoeff_monomial, div_mul_cancel₀ _ hcg]

private theorem sub_orderedDegree_lt (p b : MvPolynomial (Fin n) K) (hp : p ≠ 0)
    (hd : m.degree b = m.degree p) (hc : m.leadingCoeff b = m.leadingCoeff p) :
    orderedDegree m (p - b) < orderedDegree m p := by
  rw [m.withBotDegree_lt_withBotDegree_iff]
  by_cases hz : p - b = 0
  · exact Or.inr ⟨hz, hp⟩
  · apply Or.inl
    apply lt_of_le_of_ne (m.degree_sub_le.trans_eq (by rw [hd, sup_idem]))
    intro he
    have he' := m.toSyn.injective he
    have hn := m.coeff_degree_ne_zero_iff.mpr hz
    rw [he', coeff_sub] at hn
    have hb : b.coeff (m.degree p) = m.leadingCoeff p := by
      rw [← hd]
      exact hc
    exact hn (sub_eq_zero.mpr hb.symm)

private theorem multiplier_mul_orderedDegree (p g : MvPolynomial (Fin n) K)
    (hp : p ≠ 0) (hg : g ≠ 0) (hd : m.degree g ≤ m.degree p) :
    orderedDegree m (divisionMultiplier m p g * g) = orderedDegree m p := by
  obtain ⟨hdeg, hcoeff⟩ := multiplier_mul_leading m p g hp hg hd
  have hne : divisionMultiplier m p g * g ≠ 0 :=
    m.leadingCoeff_ne_zero_iff.mp (hcoeff ▸ m.leadingCoeff_ne_zero_iff.mpr hp)
  unfold orderedDegree
  rw [(m.withBotDegree_eq_coe_degree_iff _).mpr hne,
    (m.withBotDegree_eq_coe_degree_iff _).mpr hp, hdeg]

/-- Every step lowers the pending leader, including a step from a constant to zero. -/
theorem divisionStepDescends (hG : ∀ g ∈ G, g ≠ 0)
    {s t : DivisionState (MvPolynomial (Fin n) K) G.length} (h : divisionStep m G s t) :
    m.toWithBotSyn (m.withBotDegree t.pending) < m.toWithBotSyn (m.withBotDegree s.pending) := by
  rcases h with ⟨hp, ⟨i, hi, _, rfl⟩ | ⟨_, rfl⟩⟩
  · obtain ⟨hd, hc⟩ :=
      multiplier_mul_leading m s.pending (G.get i) hp (hG _ (List.get_mem G i)) hi
    exact sub_orderedDegree_lt m _ _ hp hd hc
  · exact sub_orderedDegree_lt m _ _ hp (m.degree_leadingTerm _) (m.leadingCoeff_leadingTerm _)

private theorem orderedDegree_add_le {p b f : MvPolynomial (Fin n) K}
    (hp : orderedDegree m p ≤ orderedDegree m f) (hb : orderedDegree m b ≤ orderedDegree m f) :
    orderedDegree m (p + b) ≤ orderedDegree m f :=
  (m.withBotDegree_add_le p b).trans (sup_le hp hb)

private theorem sum_update_quotients (q : Fin G.length → MvPolynomial (Fin n) K)
    (i : Fin G.length) (b : MvPolynomial (Fin n) K) :
    (∑ j : Fin G.length, Function.update q i (q i + b) j * G.get j) =
      (∑ j : Fin G.length, q j * G.get j) + b * G.get i := by
  classical
  let U : Finset (Fin G.length) := Finset.univ
  have hi : i ∈ U := Finset.mem_univ _
  change (∑ j ∈ U, Function.update q i (q i + b) j * G.get j) =
    (∑ j ∈ U, q j * G.get j) + b * G.get i
  rw [← U.sum_erase_add (fun j => Function.update q i (q i + b) j * G.get j) hi,
    ← U.sum_erase_add (fun j => q j * G.get j) hi, Function.update_self, add_mul, add_assoc]
  have hsum : (∑ j ∈ U.erase i, Function.update q i (q i + b) j * G.get j) =
      ∑ j ∈ U.erase i, q j * G.get j :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum]

/-- A step preserves the identity, the remainder's support condition, and all bounds. -/
theorem divisionStepPreserves (hG : ∀ g ∈ G, g ≠ 0) {f : MvPolynomial (Fin n) K}
    {s t : DivisionState (MvPolynomial (Fin n) K) G.length}
    (h : divisionStep m G s t) (hs : divisionInvariant m G f s) :
    divisionInvariant m G f t := by
  have ht := (divisionStepDescends m G hG h).le.trans hs.2.2.1
  obtain ⟨hid, hirr, hpbound, hqbound, hrbound⟩ := hs
  rcases h with ⟨hp, ⟨i, hi, _, rfl⟩ | ⟨hnodiv, rfl⟩⟩
  · let v := divisionMultiplier m s.pending (G.get i)
    have hv : orderedDegree m (v * G.get i) ≤ orderedDegree m f :=
      (multiplier_mul_orderedDegree m _ _ hp (hG _ (List.get_mem G i)) hi).le.trans hpbound
    refine ⟨?_, hirr, ht, ?_, hrbound⟩
    · change f = s.pending - v * G.get i +
          (∑ j : Fin G.length, Function.update s.quotients i (s.quotients i + v) j * G.get j) + s.remainder
      rw [sum_update_quotients, hid]
      abel
    · intro j
      change orderedDegree m (Function.update s.quotients i (s.quotients i + v) j * G.get j) ≤ _
      by_cases hji : j = i
      · subst j
        rw [Function.update_self, add_mul]
        exact orderedDegree_add_le m (hqbound i) hv
      · rw [Function.update_of_ne hji]
        exact hqbound j
  · refine ⟨?_, ?_, ht, hqbound, ?_⟩
    · change f = s.pending - m.leadingTerm s.pending +
          (∑ j : Fin G.length, s.quotients j * G.get j) + (s.remainder + m.leadingTerm s.pending)
      rw [hid]
      abel
    · intro a ha j
      have hmem := support_add ha
      rw [Finset.mem_union, m.support_leadingTerm' hp, Finset.mem_singleton] at hmem
      rcases hmem with ha | rfl
      · exact hirr _ ha j
      · exact hnodiv j
    · apply orderedDegree_add_le m hrbound
      simpa only [orderedDegree, m.withBotDegree_leadingTerm] using hpbound

/-- The pending leader is a well-founded measure on states. -/
private theorem division_completes (hG : ∀ g ∈ G, g ≠ 0)
    (s : DivisionState (MvPolynomial (Fin n) K) G.length) :
    ∃ (states : List (DivisionState (MvPolynomial (Fin n) K) G.length))
      (q : Fin G.length → MvPolynomial (Fin n) K) (r : MvPolynomial (Fin n) K),
      states.head? = some s ∧ states.IsChain (divisionStep m G) ∧
      states.getLast? = some ⟨0, q, r⟩ := by
  let measure := fun s : DivisionState (MvPolynomial (Fin n) K) G.length => orderedDegree m s.pending
  have wf : WellFounded (InvImage (· < ·) measure) := InvImage.wf _ wellFounded_lt
  induction s using wf.induction with
  | h s ih =>
    by_cases hz : s.pending = 0
    · refine ⟨[s], s.quotients, s.remainder, rfl, List.IsChain.singleton _, ?_⟩
      cases s
      simp_all
    · obtain ⟨t, hst⟩ := divisionStepExists m G s hz
      obtain ⟨states, q, r, hh, hc, hl⟩ := ih t (divisionStepDescends m G hG hst)
      have hne : states ≠ [] := by
        intro he
        simp [he] at hh
      refine ⟨s :: states, q, r, rfl, hc.cons ?_, ?_⟩
      · intro y hy
        rw [hh] at hy
        have he : t = y := by simpa using hy
        subst y
        exact hst
      · simpa only [List.getLast?_cons_of_ne_nil hne] using hl

/-- Division produces a finite trace, also for a zero input or an empty divisor list. -/
theorem divisionTraceExists (hG : ∀ g ∈ G, g ≠ 0) (f : MvPolynomial (Fin n) K) :
    ∃ states q r, isDivisionTrace m G f states q r := by
  obtain ⟨states, q, r, hh, hc, hl⟩ := division_completes m G hG ⟨f, fun _ => 0, 0⟩
  exact ⟨states, q, r, hG, hh, hc, hl⟩

/-- Every state of a complete division trace satisfies the division invariant. -/
theorem divisionTraceInvariant {f : MvPolynomial (Fin n) K}
    {states : List (DivisionState (MvPolynomial (Fin n) K) G.length)}
    {q : Fin G.length → MvPolynomial (Fin n) K} {r : MvPolynomial (Fin n) K}
    (h : isDivisionTrace m G f states q r) :
    ∀ s ∈ states, divisionInvariant m G f s := by
  obtain ⟨hG, hh, hc, _⟩ := h
  apply hc.induction (divisionInvariant m G f) states
  · intro a b hstep hs
    exact divisionStepPreserves m G hG hstep hs
  · intro hne
    have he : states.head hne = ⟨f, fun _ => 0, 0⟩ := by
      simpa [List.head?_eq_some_head hne] using hh
    rw [he]
    simp [divisionInvariant, Specs.JointGeometry.Groebner.hasIndivisibleSupportValue]

/-- The final identity, indivisibility, and leader bounds hold for every checked trace. -/
theorem divisionTraceCorrect {f : MvPolynomial (Fin n) K}
    {states : List (DivisionState (MvPolynomial (Fin n) K) G.length)}
    {q : Fin G.length → MvPolynomial (Fin n) K} {r : MvPolynomial (Fin n) K}
    (h : isDivisionTrace m G f states q r) :
    f = (∑ i : Fin G.length, q i * G.get i) + r ∧ hasIndivisibleSupport m G r ∧
    (f ≠ 0 → (∀ i : Fin G.length, q i * G.get i ≠ 0 →
      m.toSyn (m.degree (q i * G.get i)) ≤ m.toSyn (m.degree f)) ∧
      (r ≠ 0 → m.toSyn (m.degree r) ≤ m.toSyn (m.degree f))) := by
  have hlast : (⟨0, q, r⟩ : DivisionState (MvPolynomial (Fin n) K) G.length) ∈ states :=
    List.mem_of_mem_getLast? (by rw [h.2.2.2]; simp)
  obtain ⟨hi, hr, _, hq, hb⟩ := divisionTraceInvariant m G h _ hlast
  refine ⟨by simpa using hi, hr, fun hf => ⟨?_, ?_⟩⟩
  · intro i _
    exact (m.withBotDegree_le_withBotDegree_iff_of_ne_zero _ hf).mp (hq i)
  · intro _
    exact (m.withBotDegree_le_withBotDegree_iff_of_ne_zero _ hf).mp hb

end JointGeometry.Groebner
