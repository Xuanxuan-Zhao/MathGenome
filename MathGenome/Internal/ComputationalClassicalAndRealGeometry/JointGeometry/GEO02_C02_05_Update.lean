import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_QueueDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_05_Update
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace JointGeometry.Groebner

open MvPolynomial Specs.JointGeometry.Groebner Specs.GEO02.Division
open scoped BigOperators
universe u v

variable {n : ℕ} {K : Type u} [Field K]
local notation "P" => MvPolynomial (Fin n) K
variable (m : MonomialOrder.{0,v} (Fin n))

private theorem normalize_cancel {r : P} (hr : r ≠ 0) :
    C (m.leadingCoeff r) * monicNormalizationValue m r = r := by
  rw [monicNormalizationValue, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (m.leadingCoeff_ne_zero_iff.mpr hr), map_one, one_mul]

private theorem normalize_monic {r : P} (hr : r ≠ 0) :
    m.leadingCoeff (monicNormalizationValue m r) = 1 := by
  rw [monicNormalizationValue, m.leadingCoeff_mul, m.leadingCoeff_C,
    inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.mpr hr)]

private theorem normalize_degree {r : P} (hr : r ≠ 0) :
    m.degree (monicNormalizationValue m r) = m.degree r := by
  rw [monicNormalizationValue, m.degree_mul (by
    simpa using inv_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hr)) hr, m.degree_C, zero_add]

private theorem mem_span_entries {G : List P} (i : Fin G.length) :
    G.get i ∈ Ideal.span {g | g ∈ G} :=
  Ideal.subset_span (List.get_mem _ _)

private theorem sum_in_ideal {J : Ideal P} {L : List P}
    (h : ∀ i, L.get i ∈ J) (q : Fin L.length → P) :
    (∑ i, q i * L.get i) ∈ J :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h i)

theorem initialQueueCorrect : Specs.JointGeometry.Groebner.initialQueueCorrect.{u,v} := by
  classical
  intro n K _ m F
  let I := (List.finRange F.length).filter (fun j => F.get j ≠ 0)
  let G := I.map fun j => monicNormalizationValue m (F.get j)
  have hI (j : Fin F.length) : j ∈ I ↔ F.get j ≠ 0 := by
    simp [I]
  change isValidPairQueueValue m (initialPairQueueValue m F) ∧
    Ideal.span {g | g ∈ G} = Ideal.span {g | g ∈ F}
  constructor
  · refine ⟨?_, by intro p; exact iff_of_true (Finset.mem_univ _) rfl, by intro p d h; cases h⟩
    intro i
    let j := I.get (i.cast (List.length_map _))
    have hj := (hI j).mp (List.get_mem _ _)
    have hget : G.get i = monicNormalizationValue m (F.get j) := by
      change (I.map _)[i.val] = _
      rw [List.getElem_map]
      rfl
    change m.leadingCoeff (G.get i) = 1 ∧
      G.get i = ∑ k, (if k = j then C (m.leadingCoeff (F.get j))⁻¹ else 0) * F.get k
    rw [hget]
    refine ⟨normalize_monic m hj, ?_⟩
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      monicNormalizationValue]
  · apply le_antisymm
    · rw [Ideal.span_le]
      intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      exact Ideal.mul_mem_left _ _ (mem_span_entries j)
    · rw [Ideal.span_le]
      intro f hf
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
      by_cases h : F.get j = 0
      · rw [h]; exact Ideal.zero_mem _
      · rw [← normalize_cancel m h]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_map.mpr ⟨j, (hI j).mpr h, rfl⟩))

private theorem resolve_valid {F : List P} {s : PairQueueState F}
    (hs : isValidPairQueueValue m s) (p : CriticalPair s.entries.length)
    (q : Fin s.entries.length → P)
    (hq : isBoundedPairRepresentationValue m s.entries (s.entries.get p.val.1)
      (s.entries.get p.val.2) q) :
    isValidPairQueueValue m (resolvePairValue s p q) := by
  unfold isValidPairQueueValue
  dsimp only [resolvePairValue]
  refine ⟨hs.1, ?_, ?_⟩
  · intro t
    change t ∈ s.pending.erase p ↔ Function.update s.resolved p (some q) t = none
    by_cases e : t = p
    · subst t
      simp only [Finset.mem_erase, Function.update_self, ne_eq, not_true_eq_false,
        false_and, reduceCtorEq]
    · rw [Finset.mem_erase, Function.update_of_ne e]
      exact (and_iff_right e).trans (hs.2.1 t)
  · intro t d hd
    change Function.update s.resolved p (some q) t = some d at hd
    by_cases e : t = p
    · subst t
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      exact hq
    · exact hs.2.2 t d (by rwa [Function.update_of_ne e] at hd)

private theorem division_below_lcm {G : List P} {g h : P}
    {states : List (DivisionState P G.length)} {q : Fin G.length → P} {r : P}
    (ht : isDivisionTraceValue m G (criticalPolynomialValue m g h) states q r) :
    (∀ i, q i * G.get i ≠ 0 →
      m.toSyn (m.degree (q i * G.get i)) < m.toSyn (m.degree g ⊔ m.degree h)) ∧
    (r ≠ 0 → m.toSyn (m.degree r) < m.toSyn (m.degree g ⊔ m.degree h)) := by
  have hlast : (⟨0, q, r⟩ : DivisionState P G.length) ∈ states :=
    List.mem_of_mem_getLast? (by rw [ht.2.2.2]; simp)
  obtain ⟨_, _, _, hq, hr⟩ := divisionTraceInvariant m G ht _ hlast
  let f := criticalPolynomialValue m g h
  have bound (a : P) (ha : a ≠ 0)
      (hle : m.toWithBotSyn (m.withBotDegree a) ≤ m.toWithBotSyn (m.withBotDegree f)) :
      m.toSyn (m.degree a) < m.toSyn (m.degree g ⊔ m.degree h) := by
    have hd := ((m.withBotDegree_le_withBotDegree_iff a f).mp hle)
    have hf : f ≠ 0 := fun hz => ha (hd.2 hz)
    exact hd.1.trans_lt
      (criticalPolynomial_support_lt m g h _ (m.degree_mem_support hf))
  exact ⟨fun i ha => bound _ ha (hq i), fun ha => bound _ ha hr⟩

private def oldIndex {A : Type*} {G : List A} {a : A} (i : Fin G.length) :
    Fin (G ++ [a]).length :=
  ⟨i, by simp⟩

private def newIndex {A : Type*} (G : List A) (a : A) : Fin (G ++ [a]).length :=
  ⟨G.length, by simp⟩

@[simp] private theorem get_oldIndex {A : Type*} {G : List A} {a : A} (i : Fin G.length) :
    (G ++ [a]).get (oldIndex i) = G.get i := by
  simp [oldIndex, List.get_eq_getElem, List.getElem_append_left]

@[simp] private theorem get_newIndex {A : Type*} (G : List A) (a : A) :
    (G ++ [a]).get (newIndex G a) = a := by
  simp [newIndex, List.get_eq_getElem, List.getElem_append_right]

@[simp] private theorem coeff_oldIndex {A B : Type*} {G : List A} {a : A}
    (q : Fin G.length → B) (b : B) (i : Fin G.length) :
    appendCoefficientValue (a := a) q b (oldIndex i) = q i := by
  unfold appendCoefficientValue
  exact Fin.lastCases_castSucc _

@[simp] private theorem coeff_newIndex {A B : Type*} {G : List A} {a : A}
    (q : Fin G.length → B) (b : B) :
    appendCoefficientValue (a := a) q b (newIndex G a) = b := by
  unfold appendCoefficientValue
  exact Fin.lastCases_last

private theorem index_cases {A : Type*} {G : List A} {a : A}
    (i : Fin (G ++ [a]).length) : (∃ j, oldIndex j = i) ∨ i = newIndex G a := by
  by_cases h : i.val < G.length
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · right
    apply Fin.ext
    change i.val = G.length
    have hi := i.isLt
    simp at hi
    exact Nat.le_antisymm (by omega) (by omega)

private theorem sum_append_coeff (G : List P) (a : P) (q : Fin G.length → P) (b : P) :
    (∑ i, appendCoefficientValue q b i * (G ++ [a]).get i) =
      (∑ i, q i * G.get i) + b * a := by
  let e : Fin (G.length + 1) ≃ Fin (G ++ [a]).length := finCongr (by simp)
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  simp only [show ∀ i, e (Fin.castSucc i) = oldIndex i from fun _ => Fin.ext rfl,
    show e (Fin.last _) = newIndex G a from Fin.ext rfl, coeff_oldIndex, coeff_newIndex,
    get_oldIndex, get_newIndex]

private theorem extend_bound {G : List P} {a g h : P} (q : Fin G.length → P) (b : P)
    (heq : criticalPolynomialValue m g h = (∑ i, q i * G.get i) + b * a)
    (hq : ∀ i, q i * G.get i ≠ 0 →
      m.toSyn (m.degree (q i * G.get i)) < m.toSyn (m.degree g ⊔ m.degree h))
    (hb : b * a ≠ 0 → m.toSyn (m.degree (b * a)) < m.toSyn (m.degree g ⊔ m.degree h)) :
    isBoundedPairRepresentationValue m (G ++ [a]) g h (appendCoefficientValue q b) := by
  refine ⟨by rw [sum_append_coeff]; exact heq, ?_⟩
  intro i
  rcases index_cases i with ⟨j, rfl⟩ | rfl
  · simpa only [coeff_oldIndex, get_oldIndex] using hq j
  · simpa only [coeff_newIndex, get_newIndex] using hb

private theorem restrict_get {G : List P} {a : P}
    {t : CriticalPair (G ++ [a]).length} {j : CriticalPair G.length}
    (h : restrictCriticalPairValue t = some j) :
    (G ++ [a]).get t.val.1 = G.get j.val.1 ∧ (G ++ [a]).get t.val.2 = G.get j.val.2 := by
  unfold restrictCriticalPairValue at h
  split at h
  · cases Option.some.inj h
    rename_i ht
    exact ⟨get_oldIndex (G := G) (a := a) ⟨t.val.1.val, lt_trans t.property ht⟩,
      get_oldIndex (G := G) (a := a) ⟨t.val.2.val, ht⟩⟩
  · contradiction

private theorem combination_sub (F : List P) (G : List P) (d : Fin G.length → Fin F.length → P)
    (hd : ∀ i, G.get i = ∑ j, d i j * F.get j)
    (q : Fin G.length → P) (i k : Fin G.length) (x y z : P) :
    (∑ j, (z * (x * d i j - y * d k j - ∑ t, q t * d t j)) * F.get j) =
      z * (x * G.get i - y * G.get k - ∑ t, q t * G.get t) := by
  simp only [hd, mul_assoc, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_sub]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

private theorem adjoin_valid {F : List P} {s : PairQueueState F}
    (hs : isValidPairQueueValue m s) (p : CriticalPair s.entries.length)
    {states : List (DivisionState P s.entries.length)} {q : Fin s.entries.length → P} {r : P}
    (ht : isDivisionTraceValue m s.entries
      (criticalPolynomialValue m (s.entries.get p.val.1) (s.entries.get p.val.2)) states q r)
    (hr : r ≠ 0) :
    isValidPairQueueValue m (adjoinRemainderValue m s p q r) := by
  classical
  let G := s.entries
  let a := monicNormalizationValue m r
  obtain ⟨hid, _, _⟩ := divisionTraceCorrect m G ht
  obtain ⟨hqb, hrb⟩ := division_below_lcm m ht
  have hnew := normalize_cancel m hr
  refine ⟨?_, ?_, ?_⟩
  · change ∀ i : Fin (G ++ [a]).length, _
    intro i
    rcases index_cases i with ⟨j, rfl⟩ | rfl
    · simpa only [adjoinRemainderValue, get_oldIndex, coeff_oldIndex] using hs.1 j
    · dsimp only [G, a] at *
      simp only [adjoinRemainderValue, get_newIndex, coeff_newIndex]
      refine ⟨normalize_monic m hr, ?_⟩
      rw [combination_sub F s.entries s.inputCoeffs (fun i => (hs.1 i).2) q p.val.1 p.val.2]
      have hm := criticalPolynomial_of_monic m _ _ (hs.1 p.val.1).1 (hs.1 p.val.2).1
      change criticalPolynomialValue m _ _ = _ at hm
      rw [← hm, hid, add_sub_cancel_left]
      rfl
  · let pendingOld := fun t : CriticalPair (s.entries ++ [monicNormalizationValue m r]).length =>
      (restrictCriticalPairValue (s := s.entries.length) t).elim true
        (fun t' => decide (t' ∈ s.pending.erase p))
    change ∀ t : CriticalPair (s.entries ++ [monicNormalizationValue m r]).length,
      t ∈ Finset.univ.filter (fun j => pendingOld j = true) ↔ _
    intro t
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ t)]
    dsimp only [pendingOld, adjoinRemainderValue]
    cases he : restrictCriticalPairValue (s := s.entries.length) t with
    | none => simp only [Option.elim_none]
    | some t' =>
      by_cases hp : t' = p
      · subst t'
        simp only [Option.elim_some, Finset.mem_erase, ne_eq, eq_self, not_true_eq_false,
          false_and, decide_false, Bool.false_eq_true, ite_true, reduceCtorEq]
      · simp only [Option.elim_some, Finset.mem_erase, hp, ite_false, decide_eq_true_eq,
          Option.map_eq_none_iff, and_iff_right hp, hs.2.1]
  · change ∀ (t : CriticalPair (G ++ [a]).length) (d : Fin (G ++ [a]).length → P), _
    intro t d hd
    dsimp only [adjoinRemainderValue] at hd
    cases he : restrictCriticalPairValue (s := G.length) t with
    | none => simp [he] at hd
    | some t' =>
      have hg := restrict_get he
      change isBoundedPairRepresentationValue m (G ++ [a])
        ((G ++ [a]).get t.val.1) ((G ++ [a]).get t.val.2) d
      rw [hg.1, hg.2]
      by_cases hp : t' = p
      · subst t'
        simp only [he, eq_self, ite_true, Option.some.injEq] at hd
        rw [← hd]
        apply extend_bound m q _ _ hqb
        · rwa [hnew]
        · rwa [hnew]
      · cases hc : s.resolved t' with
        | none => simp [he, hp, hc] at hd
        | some e =>
          simp only [he, ite_eq_right hp, hc, Option.map_some, Option.some.injEq] at hd
          obtain ⟨hleft, hright⟩ := hs.2.2 t' e hc
          rw [← hd]
          exact extend_bound m e 0 (by simpa) hright (by simp)

private theorem span_adjoin_eq {F : List P} {s : PairQueueState F}
    (p : CriticalPair s.entries.length)
    {states : List (DivisionState P s.entries.length)} {q : Fin s.entries.length → P} {r : P}
    (ht : isDivisionTraceValue m s.entries
      (criticalPolynomialValue m (s.entries.get p.val.1) (s.entries.get p.val.2)) states q r)
    (hs : isValidPairQueueValue m s) :
    Ideal.span {g | g ∈ (adjoinRemainderValue m s p q r).entries} =
      Ideal.span {g | g ∈ s.entries} := by
  let G := s.entries
  let a := monicNormalizationValue m r
  change Ideal.span {g | g ∈ G ++ [a]} = Ideal.span {g | g ∈ G}
  apply le_antisymm
  · rw [Ideal.span_le]
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact Ideal.subset_span hg
    · have hcrit : criticalPolynomialValue m (G.get p.val.1) (G.get p.val.2) ∈
          Ideal.span {g | g ∈ G} := by
        have hc := criticalPolynomial_of_monic m _ _ (hs.1 p.val.1).1 (hs.1 p.val.2).1
        change criticalPolynomialValue m _ _ = _ at hc
        rw [hc]
        exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (mem_span_entries _))
          (Ideal.mul_mem_left _ _ (mem_span_entries _))
      have hid := (divisionTraceCorrect m G ht).1
      rw [List.mem_singleton.mp hg]
      apply Ideal.mul_mem_left
      rw [hid] at hcrit
      exact (Ideal.add_mem_iff_right _ (sum_in_ideal (fun i => mem_span_entries i) q)).mp hcrit
  · exact Ideal.span_mono (fun _ hg => List.mem_append_left _ hg)

private theorem leader_adjoin_lt {F : List P} {s : PairQueueState F}
    (p : CriticalPair s.entries.length) (q : Fin s.entries.length → P) {r : P}
    (hr : r ≠ 0) (hi : hasIndivisibleSupportValue m s.entries r) :
    leadingMonomialIdealValue m s.entries <
      leadingMonomialIdealValue m (adjoinRemainderValue m s p q r).entries := by
  let G := s.entries
  let a := monicNormalizationValue m r
  change leadingMonomialIdealValue m G < leadingMonomialIdealValue m (G ++ [a])
  apply lt_iff_le_not_ge.mpr
  constructor
  · apply Ideal.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨oldIndex i, congrArg (leadingMonomialValue m) (get_oldIndex i)⟩
  · intro h
    have hm : leadingMonomialValue m a ∈ leadingMonomialIdealValue m (G ++ [a]) :=
      Ideal.subset_span ⟨newIndex G a, congrArg (leadingMonomialValue m) (get_newIndex G a)⟩
    have h' := h hm
    unfold leadingMonomialIdealValue at h'
    rw [show (Set.range fun i : Fin G.length => leadingMonomialValue m (G.get i)) =
      (fun e => monomial e (1 : K)) '' (Set.range fun i : Fin G.length => m.degree (G.get i)) by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩] at h'
    obtain ⟨_, ⟨i, rfl⟩, hle⟩ := mem_ideal_span_monomial_image.mp h'
      (m.degree a) (by simp [leadingMonomialValue])
    exact hi _ (m.degree_mem_support hr) i (by simpa [a, normalize_degree m hr] using hle)

theorem pairQueueStepCorrect : Specs.JointGeometry.Groebner.pairQueueStepCorrect.{u,v} := by
  intro n K _ m F before after hs ht
  obtain ⟨p, hp, h | ⟨states, q, r, ht, hzero | hne⟩⟩ := ht
  · obtain ⟨q, hq, rfl⟩ := h
    exact ⟨resolve_valid m hs p q hq, rfl, Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hp⟩⟩
  · obtain ⟨rfl, rfl⟩ := hzero
    have hq := (division_below_lcm m ht).1
    have hid := (divisionTraceCorrect m _ ht).1
    exact ⟨resolve_valid m hs p q ⟨by simpa using hid, hq⟩, rfl,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hp⟩⟩
  · obtain ⟨hr, rfl⟩ := hne
    exact ⟨adjoin_valid m hs p ht hr, span_adjoin_eq m p ht hs,
      Or.inl (leader_adjoin_lt m p q hr (divisionTraceCorrect m _ ht).2.1)⟩


namespace CodedQueue

variable {m} (E : EffectiveField K) (c : Comparison m)
local notation "S" => Stored E c.toStorageOrder
local notation "Code" => {a // E.toScalarCoding.Valid a}
local notation "D" => Specs.GEO02.Division.denote (E := E) (o := c.toStorageOrder)

private def oneCode : Code := ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

private def scalar (b : Code) : S := CodedDivision.single E c 0 b

private theorem denote_scalar (b : Code) : D (scalar E c b) = C (E.toScalarCoding.value b.val) := by
  rw [scalar, CodedDivision.denote_single, C_apply]
  rw [show Exponent.toFinsupp (0 : Exponent n) = 0 by
    ext i
    simp [Exponent.toFinsupp]]

private def invLeader (r : S) : S :=
  scalar E c (CodedDivision.inverse E (CodedDivision.leader E c r).2)

private def normalize (r : S) : S := CodedDivision.mul E c (invLeader E c r) r

private theorem denote_invLeader {r : S} (hr : D r ≠ 0) :
    D (invLeader E c r) = C (m.leadingCoeff (D r))⁻¹ := by
  rw [invLeader, denote_scalar, CodedDivision.inverse_value, CodedDivision.leader_coeff]
  rw [CodedDivision.leader_coeff]
  exact m.leadingCoeff_ne_zero_iff.mpr hr

private theorem denote_normalize {r : S} (hr : D r ≠ 0) :
    D (normalize E c r) = monicNormalizationValue m (D r) := by
  rw [normalize, CodedDivision.denote_mul, denote_invLeader E c hr, monicNormalizationValue]

private def shift (g h : S) : S :=
  let a := (CodedDivision.leader E c g).1
  let b := (CodedDivision.leader E c h).1
  CodedDivision.single E c (fun i => max (a i) (b i) - a i) (oneCode E)

private theorem denote_shift (g h : S) :
    D (shift E c g h) = monomial ((m.degree (D g) ⊔ m.degree (D h)) - m.degree (D g)) 1 := by
  rw [shift, CodedDivision.denote_single]
  have hOne : E.toScalarCoding.value (oneCode E).val = 1 :=
    congrArg (fun o : Option K => o.getD 0) E.one_correct
  rw [hOne]
  apply congrArg (fun e => monomial e (1 : K))
  rw [← CodedDivision.leader_degree E c g, ← CodedDivision.leader_degree E c h]
  ext i
  simp [Exponent.toFinsupp, Finsupp.tsub_apply, Finsupp.sup_apply]

private def critical (g h : S) : S :=
  CodedDivision.sub E c (CodedDivision.mul E c (shift E c g h) g)
    (CodedDivision.mul E c (shift E c h g) h)

private theorem denote_critical (g h : S)
    (hg : m.leadingCoeff (D g) = 1) (hh : m.leadingCoeff (D h) = 1) :
    D (critical E c g h) = criticalPolynomialValue m (D g) (D h) := by
  rw [critical, CodedDivision.denote_sub, CodedDivision.denote_mul, CodedDivision.denote_mul,
    denote_shift, denote_shift, sup_comm (m.degree (D h)) (m.degree (D g))]
  exact (criticalPolynomial_of_monic m _ _ hg hh).symm

private def survivors (F : List S) : List (Fin F.length) :=
  (List.finRange F.length).filter (fun i => !CodedDivision.eqb E c (F.get i) (CodedDivision.zero E c))

def init (F : List S) : StoredPairQueue m E c F.length :=
  let I := survivors E c F
  let G := I.map fun i => normalize E c (F.get i)
  { entries := G
    inputCoeffs := fun i j =>
      let k := I.get (i.cast (List.length_map _))
      if j = k then invLeader E c (F.get k) else CodedDivision.zero E c
    pending := Finset.univ
    resolved := fun _ => none }

def resolve {k : ℕ} (s : StoredPairQueue m E c k) (p : CriticalPair s.entries.length)
    (q : Fin s.entries.length → S) : StoredPairQueue m E c k :=
  { s with pending := s.pending.erase p, resolved := Function.update s.resolved p (some q) }

private def adjoinRow {k : ℕ} (s : StoredPairQueue m E c k) (p : CriticalPair s.entries.length)
    (q : Fin s.entries.length → S) (r : S) (j : Fin k) : S :=
  let g := s.entries.get p.val.1
  let h := s.entries.get p.val.2
  let combination := CodedDivision.sub E c
    (CodedDivision.mul E c (shift E c g h) (s.inputCoeffs p.val.1 j))
    (CodedDivision.mul E c (shift E c h g) (s.inputCoeffs p.val.2 j))
  let quotients := CodedDivision.sum E c ((List.finRange s.entries.length).map
    (fun i => CodedDivision.mul E c (q i) (s.inputCoeffs i j)))
  CodedDivision.mul E c (invLeader E c r) (CodedDivision.sub E c combination quotients)

def adjoin {k : ℕ} (s : StoredPairQueue m E c k) (p : CriticalPair s.entries.length)
    (q : Fin s.entries.length → S) (r : S) : StoredPairQueue m E c k :=
  let a := normalize E c r
  { entries := s.entries ++ [a]
    inputCoeffs := appendCoefficientValue s.inputCoeffs (adjoinRow E c s p q r)
    pending := Finset.univ.filter fun t =>
      (restrictCriticalPairValue (s := s.entries.length) t).elim true
        (fun t' => decide (t' ∈ s.pending.erase p))
    resolved := fun t =>
      match restrictCriticalPairValue (s := s.entries.length) t with
      | none => none
      | some t' =>
        if t' = p then some (appendCoefficientValue q (scalar E c (CodedDivision.leader E c r).2))
        else (s.resolved t').map (fun d => appendCoefficientValue d (CodedDivision.zero E c)) }

private theorem denote_get (G : List S) (i : Fin (G.map D).length) :
    (G.map D).get i = D (G.get (i.cast (List.length_map _))) := by
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]

private theorem cast_pair_val {a b : ℕ} (h : a = b)
    (p : CriticalPair a) :
    (castCriticalPair h p).val.1 = p.val.1.cast h ∧
      (castCriticalPair h p).val.2 = p.val.2.cast h := by
  subst h
  exact ⟨rfl, rfl⟩

private theorem cast_pair_inverse {a b : ℕ} (h : a = b)
    (p : CriticalPair a) : castCriticalPair h.symm (castCriticalPair h p) = p := by
  subst h
  rfl

private theorem cast_pair_inj {a b : ℕ} (h : a = b) :
    Function.Injective (castCriticalPair h) := by
  subst h
  exact fun _ _ he => he

private theorem pending_denote {F : List S} (s : StoredPairQueue m E c F.length)
    (p : CriticalPair (s.entries.map D).length) :
    p ∈ (s.denote (F := F)).pending ↔
      castCriticalPair (List.length_map _) p ∈ s.pending := by
  change _ ∈ s.pending.map _ ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hc := cast_pair_inverse (List.length_map D (as := s.entries)).symm t
    exact hc.symm ▸ ht
  · intro ht
    exact ⟨_, ht, cast_pair_inverse _ _⟩

private theorem entries_nonzero {F : List S} (s : StoredPairQueue m E c F.length)
    (hs : isValidPairQueueValue m (s.denote (F := F))) : ∀ g ∈ s.entries, D g ≠ 0 := by
  intro g hg
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hg
  let j := i.cast (List.length_map D).symm
  have h := (hs.1 j).1
  change m.leadingCoeff ((s.entries.map D).get j) = 1 at h
  rw [denote_get E c, show j.cast (List.length_map D) = i from Fin.ext rfl, hi] at h
  exact m.leadingCoeff_ne_zero_iff.mp (h.symm ▸ one_ne_zero)

def dividePair (F : List S) (s : StoredPairQueue m E c F.length)
    (p : CriticalPair s.entries.length) (_ : p ∈ s.pending)
    (hs : isValidPairQueueValue m (s.denote (F := F))) : StoredPairQueue m E c F.length :=
  let f := critical E c (s.entries.get p.val.1) (s.entries.get p.val.2)
  let (_, q, r) := CodedDivision.divide E c s.entries f (entries_nonzero E c s hs)
  if CodedDivision.eqb E c r (CodedDivision.zero E c) then resolve E c s p q
  else adjoin E c s p q r


private theorem queue_ext {F : List P} {s t : PairQueueState F}
    (he : s.entries = t.entries)
    (hi : ∀ i j, s.inputCoeffs i j = t.inputCoeffs (i.cast (congrArg List.length he)) j)
    (hp : ∀ p, p ∈ s.pending ↔ castCriticalPair (congrArg List.length he) p ∈ t.pending)
    (hr : ∀ p, s.resolved p =
      (t.resolved (castCriticalPair (congrArg List.length he) p)).map
        (fun q i => q (i.cast (congrArg List.length he)))) : s = t := by
  cases s
  cases t
  dsimp at he
  subst he
  dsimp [castCriticalPair] at *
  have h₁ := funext fun i => funext (hi i)
  have h₂ := Finset.ext hp
  have h₃ := funext fun p => (hr p).trans Option.map_id'
  cases h₁
  cases h₂
  cases h₃
  rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] resolve resolvePairValue StoredPairQueue.denote

private theorem resolve_correct {F : List S} (s : StoredPairQueue m E c F.length)
    (p : CriticalPair s.entries.length) (q : Fin s.entries.length → S) :
    (resolve E c s p q).denote (F := F) =
      resolvePairValue (s.denote (F := F)) (castCriticalPair (List.length_map D).symm p)
        (fun i => D (q (i.cast (List.length_map D)))) := by
  refine queue_ext ?_ ?_ ?_ ?_
  · rfl
  · intros
    rfl
  · intro t
    have h :=
      pending_denote E c (F := F) (resolve E c s p q) t
    have h' := pending_denote E c (F := F) s t
    have heq : castCriticalPair (List.length_map D) t = p ↔
        t = castCriticalPair (List.length_map D).symm p := by
      constructor
      · intro he
        rw [← he, cast_pair_inverse]
      · rintro rfl
        exact cast_pair_inverse _ _
    change _ ↔ t ∈ (s.denote (F := F)).pending.erase _
    exact h.trans (by
      change castCriticalPair (List.length_map D) t ∈ s.pending.erase p ↔ _
      rw [Finset.mem_erase, Finset.mem_erase, h']
      exact and_congr_left (fun _ => not_congr heq))
  · intro t
    let p' := castCriticalPair (List.length_map D).symm p
    change (Function.update s.resolved p (some q) (castCriticalPair (List.length_map D) t)).map _ =
      (Function.update (s.denote (F := F)).resolved p'
        (some (fun i => D (q (i.cast (List.length_map D))))) t).map _
    by_cases h : t = p'
    · subst t
      rw [show castCriticalPair (List.length_map D) p' = p from cast_pair_inverse _ _,
        Function.update_self, Function.update_self]
      rfl
    · have h' : castCriticalPair (List.length_map D) t ≠ p := fun he =>
        h ((cast_pair_inj (List.length_map D)) (he.trans (cast_pair_inverse _ _).symm))
      rw [Function.update_of_ne h, Function.update_of_ne h']
      change _ = ((s.resolved (castCriticalPair (List.length_map D) t)).map _).map _
      cases s.resolved (castCriticalPair (List.length_map D) t) <;> rfl

private theorem finRange_cast {a b : ℕ} (e : a = b) :
    (List.finRange a).map (Fin.cast e) = List.finRange b := by
  subst e
  exact List.map_id' _

open scoped Classical in
private theorem survivors_correct (F : List S) :
    (survivors E c F).map (Fin.cast (List.length_map D).symm) =
      (List.finRange (F.map D).length).filter (fun j => decide ((F.map D).get j ≠ 0)) := by
  rw [← finRange_cast (List.length_map D (as := F)).symm, List.filter_map]
  unfold survivors
  congr 1
  apply List.filter_congr
  intro j _
  have hd := denote_get E c F (j.cast (List.length_map D).symm)
  have hc : (j.cast (List.length_map D).symm).cast (List.length_map D) = j := Fin.ext rfl
  simp only [Function.comp_apply, hd, hc]
  cases he : CodedDivision.eqb E c (F.get j) (CodedDivision.zero E c) with
  | true =>
    have hz := (CodedDivision.eqb_true E c _ _).mp he
    simp only [hz, CodedDivision.denote_zero, ne_eq, eq_self, not_true_eq_false, decide_false, Bool.not_true]
  | false =>
    have hn : D (F.get j) ≠ 0 := fun hz => Bool.false_ne_true
      (he.symm.trans ((CodedDivision.eqb_true E c _ _).mpr (by simpa using hz)))
    exact (decide_eq_true hn).symm

private theorem init_correct (F : List S) :
    (init E c F).denote (F := F) = initialPairQueueValue m (F.map D) := by
  classical
  let I := survivors E c F
  let fr := Fin.cast (List.length_map D (as := F)).symm
  have hI : I.map fr =
      (List.finRange (F.map D).length).filter (fun j => decide ((F.map D).get j ≠ 0)) :=
    survivors_correct E c F
  have hn (j : Fin F.length) (hj : j ∈ I) : D (F.get j) ≠ 0 := by
    have hh := (List.mem_filter.mp hj).2
    intro hz
    have hz' := (CodedDivision.eqb_true E c (F.get j) (CodedDivision.zero E c)).mpr
      (by simpa using hz)
    simp only [hz', Bool.not_true, Bool.false_eq_true] at hh
  have he : (init E c F).denote.entries = (initialPairQueueValue m (F.map D)).entries := by
    change (I.map (fun j => normalize E c (F.get j))).map D =
      ((List.finRange (F.map D).length).filter _).map _
    rw [← hI, List.map_map, List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [Function.comp_apply, Function.comp_apply, denote_get E c, denote_normalize E c (hn j hj)]
    rfl
  refine queue_ext (F := F.map D) he ?_ ?_ ?_
  · intro i j
    have hi : i.val < I.length := by
      have hh := i.isLt
      change i.val < ((I.map (fun j => normalize E c (F.get j))).map D).length at hh
      simpa only [List.length_map] using hh
    let k := I.get ⟨i.val, hi⟩
    let I' := (List.finRange (F.map D).length).filter (fun j => decide ((F.map D).get j ≠ 0))
    have hi' : i.val < I'.length := by simpa only [I', ← hI, List.length_map] using hi
    have hk : I'.get ⟨i.val, hi'⟩ = fr k := by
      -- The same numerical position in the filtered lists refers to the same input.
      have hh := congrArg (fun l => l[i.val]?) hI
      simp only [List.getElem?_map] at hh
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hh
      exact (Option.some.inj hh).symm
    change D (if j.cast (List.length_map D) = k then invLeader E c (F.get k)
      else CodedDivision.zero E c) =
      if j = I'.get ⟨i.val, hi'⟩ then C (m.leadingCoeff ((F.map D).get (I'.get ⟨i.val, hi'⟩)))⁻¹ else 0
    rw [hk, denote_get E c]
    have hj : j.cast (List.length_map D) = k ↔ j = fr k := by
      constructor
      · intro h
        exact Fin.ext (congrArg (fun x : Fin F.length => x.val) h)
      · intro h
        exact Fin.ext (congrArg (fun x : Fin (F.map D).length => x.val) h)
    by_cases h : j = fr k
    · rw [ite_eq_left (hj.mpr h), ite_eq_left h]
      exact denote_invLeader E c (hn k (List.get_mem _ _))
    · rw [ite_eq_right (fun hh => h (hj.mp hh)), ite_eq_right h, CodedDivision.denote_zero]
  · intro p
    exact iff_of_true ((pending_denote E c (F := F) (init E c F) p).mpr (Finset.mem_univ _))
      (Finset.mem_univ _)
  · intro p
    rfl


private theorem restrict_cast {a b x y : ℕ} (h : a = b) (k : x = y)
    (p : CriticalPair a) :
    restrictCriticalPairValue (s := y) (castCriticalPair h p) =
      (restrictCriticalPairValue (s := x) p).map (castCriticalPair k) := by
  subst h
  subst k
  exact Option.map_id'.symm

private theorem cast_pair_eq {a b : ℕ} (h : a = b) (p q : CriticalPair a) :
    castCriticalPair h p = castCriticalPair h q ↔ p = q :=
  (cast_pair_inj h).eq_iff

private theorem denote_appendCoefficient {G : List S} {a : S}
    (q : Fin G.length → S) (b : S) (i : Fin (G ++ [a]).length)
    (he : (G ++ [a]).length = (G.map D ++ [D a]).length) :
    D (appendCoefficientValue q b i) =
      appendCoefficientValue (fun j => D (q (j.cast (List.length_map D)))) (D b) (i.cast he) := by
  rcases index_cases i with ⟨j, rfl⟩ | rfl
  · rw [coeff_oldIndex, show (oldIndex (a := a) j).cast he =
      oldIndex (a := D a) (j.cast (List.length_map D).symm) from Fin.ext rfl, coeff_oldIndex]
    rfl
  · rw [coeff_newIndex, show (newIndex G a).cast he =
      newIndex (G.map D) (D a) from Fin.ext (List.length_map D).symm, coeff_newIndex]

private theorem denote_sum_map {G : List S} (op : Fin G.length → S) :
    D (CodedDivision.sum E c ((List.finRange G.length).map op)) =
      ∑ i : Fin (G.map D).length, D (op (i.cast (List.length_map D))) := by
  rw [CodedDivision.denote_sum, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  exact Fintype.sum_equiv (finCongr (List.length_map D).symm) _ _ (fun i => rfl)

private theorem denote_adjoinRow {F : List S} (s : StoredPairQueue m E c F.length)
    (p : CriticalPair s.entries.length) (q : Fin s.entries.length → S) (r : S) (hr : D r ≠ 0)
    (j : Fin (F.map D).length) :
    let t := castCriticalPair (List.length_map D (as := s.entries)).symm p
    let g := (s.entries.map D).get t.val.1
    let h := (s.entries.map D).get t.val.2
    let L := m.degree g ⊔ m.degree h
    D (adjoinRow E c s p q r (j.cast (List.length_map D))) =
      C (m.leadingCoeff (D r))⁻¹ *
        (monomial (L - m.degree g) 1 * (s.denote (F := F)).inputCoeffs t.val.1 j -
          monomial (L - m.degree h) 1 * (s.denote (F := F)).inputCoeffs t.val.2 j -
          ∑ i, D (q (i.cast (List.length_map D))) * (s.denote (F := F)).inputCoeffs i j) := by
  have he := cast_pair_val (List.length_map D (as := s.entries)).symm p
  dsimp only
  simp only [adjoinRow, CodedDivision.denote_mul, CodedDivision.denote_sub,
    denote_invLeader E c hr, denote_shift, denote_sum_map, denote_get E c, he.1, he.2,
    Fin.cast_cast, Fin.cast_refl, id_eq]
  rw [sup_comm (m.degree (D (s.entries.get p.val.2))) (m.degree (D (s.entries.get p.val.1)))]


private theorem cast_pair_cast {a b d : ℕ} (h : a = b) (k : b = d) (p : CriticalPair a) :
    castCriticalPair k (castCriticalPair h p) = castCriticalPair (h.trans k) p := by
  cases h
  cases k
  rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] adjoin adjoinRemainderValue

private theorem adjoin_correct {F : List S} (s : StoredPairQueue m E c F.length)
    (p : CriticalPair s.entries.length) (q : Fin s.entries.length → S) (r : S) (hr : D r ≠ 0) :
    (adjoin E c s p q r).denote (F := F) =
      adjoinRemainderValue m (s.denote (F := F)) (castCriticalPair (List.length_map D).symm p)
        (fun i => D (q (i.cast (List.length_map D)))) (D r) := by
  let G := s.entries
  let a := normalize E c r
  let v := monicNormalizationValue m (D r)
  let old : PairQueueState (F.map D) := s.denote (F := F)
  let hOld : (G.map D).length = G.length := List.length_map D
  let p' := castCriticalPair hOld.symm p
  let q' : Fin (G.map D).length → P := fun i => D (q (i.cast hOld))
  let left := adjoin E c s p q r
  let right := adjoinRemainderValue m old p' q' (D r)
  have ha : D a = v := denote_normalize E c hr
  have he : (G ++ [a]).map D = G.map D ++ [v] := by rw [List.map_append]; simp only [List.map_cons, List.map_nil, ha]
  have he' : (left.denote (F := F)).entries = right.entries := he
  let hNew := List.length_map D (as := G ++ [a])
  let hRight := congrArg List.length he
  have restrict_eq (t : CriticalPair ((G ++ [a]).map D).length) :
      restrictCriticalPairValue (s := (G.map D).length) (castCriticalPair hRight t) =
        (restrictCriticalPairValue (s := G.length) (castCriticalPair hNew t)).map
          (castCriticalPair hOld.symm) := by
    rw [← restrict_cast (hNew.symm.trans hRight), cast_pair_cast]
  change left.denote (F := F) = right
  refine queue_ext he' ?_ ?_ ?_
  · intro i j
    let i₀ : Fin (G ++ [a]).length := i.cast hNew
    have hj := denote_adjoinRow E c s p q r hr j
    have hcoeff := denote_appendCoefficient E c
      (G := G) (a := a) (fun k => s.inputCoeffs k (j.cast (List.length_map D)))
      (adjoinRow E c s p q r (j.cast (List.length_map D))) i₀
      (hNew.symm.trans (congrArg List.length (by rw [List.map_append]; rfl)))
    change D (appendCoefficientValue s.inputCoeffs (adjoinRow E c s p q r) i₀
      (j.cast (List.length_map D))) = _
    have hl : D (appendCoefficientValue s.inputCoeffs (adjoinRow E c s p q r) i₀
      (j.cast (List.length_map D))) =
        D (appendCoefficientValue (fun k => s.inputCoeffs k (j.cast (List.length_map D)))
          (adjoinRow E c s p q r (j.cast (List.length_map D))) i₀) := by
      rcases index_cases i₀ with ⟨k, hk⟩ | hk
      · rw [← hk, coeff_oldIndex, coeff_oldIndex]
      · rw [hk, coeff_newIndex, coeff_newIndex]
    rw [hl, hcoeff]
    -- The two indexing casts have the same underlying position.
    rcases index_cases i₀ with ⟨k, hk⟩ | hk
    · have hi : i.cast hRight = oldIndex (a := v) (k.cast hOld.symm) := by
        apply Fin.ext
        exact (congrArg Fin.val hk).symm
      change _ = appendCoefficientValue old.inputCoeffs _ (i.cast hRight) j
      rw [← hk, hi]
      rw [show (oldIndex (a := a) k).cast _ = oldIndex (a := D a) (k.cast hOld.symm) from Fin.ext rfl]
      simp only [coeff_oldIndex, old, StoredPairQueue.denote, Fin.cast_cast, Fin.cast_refl]
    · have hi : i.cast hRight = newIndex (G.map D) v := by
        apply Fin.ext
        exact (congrArg Fin.val hk).trans hOld.symm
      change _ = appendCoefficientValue old.inputCoeffs _ (i.cast hRight) j
      rw [hk, hi]
      rw [show (newIndex G a).cast _ = newIndex (G.map D) (D a) from Fin.ext hOld.symm]
      simp only [coeff_newIndex (G := G.map D) (a := v),
        coeff_newIndex (G := G.map D) (a := D a)]
      exact hj
  · intro t
    rw [pending_denote E c]
    change _ ∈ Finset.univ.filter _ ↔ _ ∈ Finset.univ.filter _
    rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      and_iff_right (Finset.mem_univ _)]
    change (restrictCriticalPairValue (s := G.length) (castCriticalPair hNew t)).elim true
        (fun i => decide (i ∈ s.pending.erase p)) = true ↔
      (restrictCriticalPairValue (s := (G.map D).length) (castCriticalPair hRight t)).elim true
        (fun i => decide (i ∈ old.pending.erase p')) = true
    rw [restrict_eq]
    cases heq : restrictCriticalPairValue (s := G.length) (castCriticalPair hNew t) with
    | none => rfl
    | some j =>
      simp only [Option.map_some, Option.elim_some, decide_eq_true_eq, Finset.mem_erase,
        p', ne_eq, cast_pair_eq]
      rw [show castCriticalPair hOld.symm j ∈ old.pending ↔ j ∈ s.pending from
        (pending_denote E c s _).trans (by rw [cast_pair_inverse])]
  · intro t
    dsimp only [left, right, StoredPairQueue.denote, adjoin, adjoinRemainderValue]
    have hExtend (d : Fin G.length → S) (b : S) (b' : P) (hb : D b = b') :
        (fun (i : Fin ((G ++ [a]).map D).length) =>
          D (appendCoefficientValue (a := a) d b (i.cast hNew))) =
          (fun i => appendCoefficientValue (a := v) (fun j => D (d (j.cast hOld))) b'
            (i.cast hRight)) := by
      have hPoint (v' : P)
          (e : ((G ++ [a]).map D).length = (G.map D ++ [v']).length)
          (hv : D a = v') :
          (fun (i : Fin ((G ++ [a]).map D).length) =>
            D (appendCoefficientValue (a := a) d b (i.cast hNew))) =
            (fun i => appendCoefficientValue (a := v') (fun j => D (d (j.cast hOld))) b'
              (i.cast e)) := by
        subst v'
        funext i
        rw [← hb]
        exact denote_appendCoefficient E c d b _ (hNew.symm.trans e)
      exact hPoint v hRight ha
    rw [restrict_eq]
    cases heq : restrictCriticalPairValue (s := G.length) (castCriticalPair hNew t) with
    | none => rfl
    | some j =>
      simp only [Option.map_some, p', cast_pair_eq]
      by_cases hj : j = p
      · simp only [ite_eq_left hj, Option.map_some, Option.some.injEq]
        exact hExtend q _ _ (by rw [denote_scalar, CodedDivision.leader_coeff])
      · simp only [ite_eq_right hj]
        change _ = (((s.resolved (castCriticalPair hOld (castCriticalPair hOld.symm j))).map
          (fun d (i : Fin (G.map D).length) => D (d (i.cast hOld)))).map _).map _
        rw [cast_pair_inverse]
        cases s.resolved j with
        | none => rfl
        | some d =>
          exact congrArg some (hExtend d _ _ (CodedDivision.denote_zero E c))

private theorem divide_correct (F : List S) (s : StoredPairQueue m E c F.length)
    (p : CriticalPair s.entries.length) (hp : p ∈ s.pending)
    (hs : isValidPairQueueValue m (s.denote (F := F))) :
    let old := s.denote (F := F)
    let t := castCriticalPair (List.length_map D (as := s.entries)).symm p
    t ∈ old.pending ∧ divisionAtPair m old ((dividePair E c F s p hp hs).denote (F := F)) t := by
  dsimp only
  let h := List.length_map D (as := s.entries)
  let t := castCriticalPair h.symm p
  refine ⟨(pending_denote E c s t).mpr (by
    change castCriticalPair h t ∈ s.pending
    rwa [show castCriticalPair h t = p from cast_pair_inverse h.symm p]), ?_⟩
  let f := critical E c (s.entries.get p.val.1) (s.entries.get p.val.2)
  let out := CodedDivision.divide E c s.entries f (entries_nonzero E c s hs)
  have ht := (CodedDivision.trace_check E c s.entries f out.1 out.2.1 out.2.2).mp
    (CodedDivision.divide_correct E c s.entries f _).1
  have he := cast_pair_val h.symm p
  have hg : (s.entries.map D).get t.val.1 = D (s.entries.get p.val.1) := by
    rw [denote_get E c, he.1]
    rfl
  have hh : (s.entries.map D).get t.val.2 = D (s.entries.get p.val.2) := by
    rw [denote_get E c, he.2]
    rfl
  have hf : D f = criticalPolynomialValue m ((s.entries.map D).get t.val.1)
      ((s.entries.map D).get t.val.2) := by
    have h₁ := (hs.1 t.val.1).1
    have h₂ := (hs.1 t.val.2).1
    change m.leadingCoeff ((s.entries.map D).get t.val.1) = 1 at h₁
    change m.leadingCoeff ((s.entries.map D).get t.val.2) = 1 at h₂
    rw [hg] at h₁
    rw [hh] at h₂
    rw [hg, hh]
    exact denote_critical E c _ _ h₁ h₂
  rw [hf] at ht
  refine ⟨_, _, _, ht, ?_⟩
  have hz := CodedDivision.eqb_true E c out.2.2 (CodedDivision.zero E c)
  rw [CodedDivision.denote_zero] at hz
  by_cases hzero : CodedDivision.eqb E c out.2.2 (CodedDivision.zero E c) = true
  · left
    refine ⟨hz.mp hzero, ?_⟩
    unfold dividePair
    dsimp only
    rw [ite_eq_left hzero]
    exact resolve_correct E c s p out.2.1
  · right
    refine ⟨fun hr => hzero (hz.mpr hr), ?_⟩
    unfold dividePair
    dsimp only
    rw [ite_eq_right hzero]
    exact adjoin_correct E c s p out.2.1 out.2.2 (fun hr => hzero (hz.mpr hr))

def algorithms : PairQueueAlgorithms m E c where
  init := init E c
  dividePair := dividePair E c
  resolve := fun _ => resolve E c
  init_correct := init_correct E c
  divide_correct := divide_correct E c
  resolve_correct := fun _ => resolve_correct E c

end CodedQueue

theorem effectivePairQueueUpdate : Specs.JointGeometry.Groebner.effectivePairQueueUpdate.{u,v} :=
  fun _ E c => ⟨CodedQueue.algorithms E c⟩

end JointGeometry.Groebner
