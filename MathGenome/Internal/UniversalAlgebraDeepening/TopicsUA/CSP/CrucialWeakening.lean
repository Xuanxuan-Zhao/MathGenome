import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialWeakening
import Mathlib.Data.Multiset.DershowitzManna

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w z

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}

namespace Table

abbrev weakens : CrucialWeakeningSpec.weakensType.{u, v} := @CrucialWeakeningSpec.weakens.{u, v}
abbrev strictlyWeakens : CrucialWeakeningSpec.strictlyWeakensType.{u, v} :=
  @CrucialWeakeningSpec.strictlyWeakens.{u, v}
abbrev ExactCopy : CrucialWeakeningSpec.exactCopyType.{u, v, w} :=
  @CrucialWeakeningSpec.exactCopy.{u, v, w}

variable {T Q R : Table D}

theorem weakens_trans (hT : T.weakens Q) (hQ : Q.weakens R) : T.weakens R := by
  obtain ⟨hQT, hq⟩ := hT
  obtain ⟨hRQ, hr⟩ := hQ
  exact ⟨hRQ.trans hQT, fun r h => hr _ (hq r h)⟩

private theorem weakens_refl (T : Table D) : T.weakens T :=
  ⟨fun _ h => h, fun _ h => h⟩

private theorem normalize_weakens (T : Table D) : T.weakens T.normalize :=
  ⟨T.exists_min_support.choose_spec.1.choose, fun r hr => ⟨r, hr, rfl⟩⟩

theorem strictlyWeakens_of_mem_weakeningTables [∀ x, Finite (D x)]
    (A : ∀ x, Algebra S (D x)) {T Q : Table D}
    (hQ : Q ∈ T.weakeningTables A) : T.strictlyWeakens Q := by
  classical
  unfold weakeningTables weakeningTablesSpec at hQ
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hQ
  have hstrict := (Finset.mem_filter.mp (Finset.mem_toList.mp hR)).2.1
  let L : Table D := ⟨T.scope, R⟩
  have hsupport := L.exists_min_support.choose_spec.1
  exact ⟨hsupport.choose, hsupport.choose_spec.symm ▸ hstrict⟩

theorem cap_subdirect_of_weakens (U : ∀ x, Set (D x)) (h : T.weakens Q)
    (hT : (T.cap U).Subdirect) : (Q.cap U).Subdirect := by
  obtain ⟨hs, hr⟩ := h
  rw [Table.subdirect_iff] at hT ⊢
  intro i b
  obtain ⟨r, hmem, hval⟩ := hT ⟨i.val, hs i.property⟩ b
  exact ⟨Table.restrictTuple hs r, hr _ hmem, hval⟩

private theorem holds_of_weakens (h : T.weakens Q) {a : ∀ x, D x} (ha : T.holds a) :
    Q.holds a :=
  h.choose_spec _ ha

private theorem support_of_invariant {p : Finset V} (hp : p ⊆ T.scope)
    (h : ∀ r t : ScopeTuple D T.scope,
      Table.restrictTuple hp r = Table.restrictTuple hp t → r ∈ T.rows → t ∈ T.rows) :
    T.Supports p := by
  refine (T.supports_iff_of_subset hp).mpr fun t => ⟨?_, fun ht => ⟨t, ht, rfl⟩⟩
  rintro ⟨r, hr, he⟩
  exact h r t he hr

private theorem eq_of_cylinder_eq (hne : ∀ i : T.scope, ¬ T.Dummy i)
    (hs : Q.scope ⊆ T.scope) (he : (Q.cylinder T.scope hs).rows = T.rows) :
    Q = T := by
  classical
  have hp : T.Supports Q.scope := support_of_invariant hs (fun r t e hr => by
    rw [← he] at hr ⊢
    change Table.restrictTuple hs r ∈ Q.rows at hr
    change Table.restrictTuple hs t ∈ Q.rows
    exact e ▸ hr)
  have hs' : T.scope ⊆ Q.scope := by
    intro x hx
    by_contra h
    apply hne ⟨x, hx⟩
    exact T.supports_mono (fun y hy => Finset.mem_erase.mpr
      ⟨fun e => h (by simpa only [e] using hy), hs hy⟩) (Finset.erase_subset _ _) hp
  obtain ⟨p, r⟩ := T
  obtain ⟨q, t⟩ := Q
  change q ⊆ p at hs
  change p ⊆ q at hs'
  have e := Finset.Subset.antisymm hs hs'
  subst q
  exact congrArg (Table.mk p) he

/-- Extend a scoped tuple using arbitrary values on the remaining ambient variables. -/
private theorem exists_assignment (hne : ∀ x, Nonempty (D x)) (r : ScopeTuple D T.scope) :
    ∃ a : ∀ x, D x, (fun i : T.scope => a i.val) = r := by
  classical
  refine ⟨fun x => if h : x ∈ T.scope then r ⟨x, h⟩ else (hne x).some, ?_⟩
  funext i
  exact dite_eq_left i.property

private theorem scope_subset_of_holds_iff (hne : ∀ x, Nonempty (D x))
    (hn : ∀ i : T.scope, ¬ T.Dummy i) (he : ∀ a, T.holds a ↔ Q.holds a) :
    T.scope ⊆ Q.scope := by
  classical
  intro x hx
  by_contra hmissing
  apply hn ⟨x, hx⟩
  refine support_of_invariant (Finset.erase_subset _ _) ?_
  intro r t hrt hr
  obtain ⟨a, ha⟩ := exists_assignment hne r
  let b (y : V) : D y := if hy : y ∈ T.scope then t ⟨y, hy⟩ else a y
  have hb : (fun i : T.scope => b i.val) = t := by
    funext i
    exact dite_eq_left i.property
  have hab : (fun i : Q.scope => a i.val) = (fun i : Q.scope => b i.val) := by
    funext j
    by_cases hj : j.val ∈ T.scope
    · have hj' : j.val ∈ T.scope.erase x :=
        Finset.mem_erase.mpr ⟨fun ej => hmissing (ej ▸ j.property), hj⟩
      change a j.val = b j.val
      rw [show b j.val = t ⟨j.val, hj⟩ from dite_eq_left hj]
      exact (congrFun ha ⟨j.val, hj⟩).trans (congrFun hrt ⟨j.val, hj'⟩)
    · exact (show b j.val = a j.val from dite_eq_right hj).symm
  have hTa : T.holds a := by
    change (fun i : T.scope => a i.val) ∈ T.rows
    rwa [ha]
  have hQb : Q.holds b := by
    change (fun i : Q.scope => b i.val) ∈ Q.rows
    rw [← hab]
    exact (he a).mp hTa
  have hTb := (he b).mpr hQb
  change (fun i : T.scope => b i.val) ∈ T.rows at hTb
  rwa [hb] at hTb

private theorem eq_of_holds_iff (hne : ∀ x, Nonempty (D x))
    (hT : ∀ i : T.scope, ¬ T.Dummy i) (hQ : ∀ i : Q.scope, ¬ Q.Dummy i)
    (h : ∀ a, T.holds a ↔ Q.holds a) : T = Q := by
  have hs := Finset.Subset.antisymm (scope_subset_of_holds_iff hne hT h)
    (scope_subset_of_holds_iff hne hQ (fun a => (h a).symm))
  obtain ⟨p, r⟩ := T
  obtain ⟨q, t⟩ := Q
  change p = q at hs
  subst q
  congr 1
  ext row
  obtain ⟨a, ea⟩ := exists_assignment (T := Table.mk p r) hne row
  have he := h a
  change (fun i : p => a i.val) ∈ r ↔ (fun i : p => a i.val) ∈ t at he
  rwa [ea] at he

end Table

namespace TableInstance

abbrev Descendant : CrucialWeakeningSpec.descendantType.{u, v} :=
  @CrucialWeakeningSpec.descendant.{u, v}
abbrev Normalized : CrucialWeakeningSpec.normalizedType.{u, v} :=
  @CrucialWeakeningSpec.normalized.{u, v}
noncomputable abbrev deduplicate : CrucialWeakeningSpec.deduplicateType.{u, v} :=
  @CrucialWeakeningSpec.deduplicate.{u, v}
noncomputable abbrev normalize : CrucialWeakeningSpec.normalizeInstanceType.{u, v} :=
  @CrucialWeakeningSpec.normalizeInstance.{u, v}
abbrev SolvableWith : CrucialWeakeningSpec.solvableWithType.{u, v} :=
  @CrucialWeakeningSpec.solvableWith.{u, v}
abbrev WeakeningStep : CrucialWeakeningSpec.weakeningStepType.{s, u, v} :=
  @CrucialWeakeningSpec.weakeningStep.{s, u, v}

variable {I J K : TableInstance D}

private theorem table_mem_constraints (I : TableInstance D) (k : I.Index) :
    I.table k ∈ I.constraints :=
  List.mem_iff_get.mpr ⟨k, rfl⟩

private theorem compatible_iff_mem (A : ∀ x, Algebra S (D x)) :
    I.Compatible A ↔ ∀ T ∈ I.constraints, T.Compatible A :=
  ⟨fun h T hm => by obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hm; exact h k,
    fun h k => h _ (I.table_mem_constraints k)⟩

private theorem Descendant.trans (hI : I.Descendant J) (hJ : J.Descendant K) : I.Descendant K := by
  intro R hR
  obtain ⟨Q, hQ, hQR⟩ := hJ R hR
  obtain ⟨T, hT, hTQ⟩ := hI Q hQ
  exact ⟨T, hT, Table.weakens_trans hTQ hQR⟩

theorem arcConsistentCap_of_descendant (U : ∀ x, Set (D x))
    (h : I.Descendant J) (hI : I.ArcConsistentCap U) : J.ArcConsistentCap U := by
  intro k
  have hm := (J.cap U).table_mem_constraints k
  obtain ⟨Q, hQ, e⟩ := List.mem_map.mp hm
  obtain ⟨T, hT, hweak⟩ := h Q hQ
  have hTc : T.cap U ∈ (I.cap U).constraints := List.mem_map.mpr ⟨T, hT, rfl⟩
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp hTc
  rw [← e]
  apply Table.cap_subdirect_of_weakens U hweak
  rw [← hl]
  exact hI l

@[simp] private theorem mem_deduplicate {T : Table D} :
    T ∈ I.deduplicate.constraints ↔ T ∈ I.constraints := by
  classical
  exact List.mem_dedup

private theorem deduplicate_solutions (I : TableInstance D) :
    I.deduplicate.solutions = I.solutions := by
  ext a
  simp only [I.deduplicate.mem_solutions_iff, I.mem_solutions_iff, mem_deduplicate]

theorem normalize_properties (I : TableInstance D) (A : ∀ x, Algebra S (D x)) :
    I.normalize.Normalized ∧ I.normalize.solutions = I.solutions ∧
      I.Descendant I.normalize ∧ (I.Compatible A → I.normalize.Compatible A) := by
  classical
  have hm : ∀ Q, Q ∈ I.normalize.constraints ↔ ∃ T ∈ I.constraints, T.normalize = Q := by
    intro Q
    change Q ∈ (deduplicate ⟨I.constraints.map Table.normalize⟩).constraints ↔ _
    rw [mem_deduplicate]
    exact List.mem_map
  refine ⟨⟨List.nodup_dedup _, ?_⟩, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨T, _, rfl⟩ := (hm Q).mp hQ
    exact T.normalize_no_dummy
  · ext a
    rw [I.normalize.mem_solutions_iff, I.mem_solutions_iff]
    exact ⟨fun h T hT => (T.normalize_holds_iff a).mp (h _ ((hm _).mpr ⟨T, hT, rfl⟩)),
      fun h Q hQ => by
        obtain ⟨T, hT, rfl⟩ := (hm Q).mp hQ
        exact (T.normalize_holds_iff a).mpr (h T hT)⟩
  · intro Q hQ
    obtain ⟨T, hT, rfl⟩ := (hm Q).mp hQ
    exact ⟨T, hT, T.normalize_weakens⟩
  · rw [compatible_iff_mem, compatible_iff_mem]
    intro h Q hQ
    obtain ⟨T, hT, rfl⟩ := (hm Q).mp hQ
    exact T.normalize_compatible A (h T hT)

private theorem mem_step [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) (k : I.Index)
    {Q : Table D} :
    Q ∈ (I.replaceByWeakenings A k).deduplicate.constraints ↔
    Q ∈ I.constraints.eraseIdx k.val ∨ Q ∈ (I.table k).weakeningTables A := by
  rw [mem_deduplicate]
  exact List.mem_append

private theorem step_properties [∀ x, Finite (D x)]
    {A : ∀ x, Algebra S (D x)} {eligible : Table D → Prop} {P : Set (∀ x, D x)}
    (h : I.WeakeningStep A eligible P J) :
    I.Descendant J ∧ (I.Normalized → J.Normalized) ∧
      (I.Compatible A → J.Compatible A) ∧ ¬ J.SolvableWith P := by
  obtain ⟨k, _, rfl, hfail⟩ := h
  refine ⟨?_, ?_, ?_, hfail⟩
  · intro Q hQ
    rcases (mem_step A k).mp hQ with h | h
    · exact ⟨Q, (List.eraseIdx_sublist ..).subset h, Q.weakens_refl⟩
    · obtain ⟨hs, hr⟩ := Table.strictlyWeakens_of_mem_weakeningTables A h
      exact ⟨I.table k, I.table_mem_constraints k, hs, hr.1⟩
  · intro hn
    classical
    refine ⟨List.nodup_dedup _, ?_⟩
    intro Q hQ
    rcases (mem_step A k).mp hQ with h | h
    · exact hn.2 Q ((List.eraseIdx_sublist ..).subset h)
    · exact ((I.table k).weakeningTable_properties A h).2
  · rw [compatible_iff_mem, compatible_iff_mem]
    intro hc Q hQ
    rcases (mem_step A k).mp hQ with h | h
    · exact hc Q ((List.eraseIdx_sublist ..).subset h)
    · exact ((I.table k).weakeningTable_properties A h).1

private theorem solvableWith_caps_iff (U : ∀ x, Set (D x)) :
    I.SolvableWith {a | ∀ x, a x ∈ U x} ↔ (I.cap U).Solvable := by
  rw [I.cap_solvable_iff]
  exact ⟨fun ⟨a, ha, hs⟩ => ⟨a, hs, ha⟩, fun ⟨a, hs, ha⟩ => ⟨a, ha, hs⟩⟩

theorem CrucialTable.critical [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)) (k : I.Index)
    (hc : (I.table k).Compatible A) (h : I.CrucialTable A U k) : (I.table k).Critical A := by
  exact I.critical_of_failure_restoration A k _ hc
    (fun hf => h.1 (solvableWith_caps_iff U |>.mp hf))
    (solvableWith_caps_iff U |>.mpr h.2.1)

theorem mem_of_ineligible [∀ x, Finite (D x)] {I J : TableInstance D} (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (P : Set (∀ x, D x)) {T : Table D}
    (h : Relation.ReflTransGen (WeakeningStep A eligible P) I J)
    (hT : T ∈ I.constraints) (he : ¬ eligible T) : T ∈ J.constraints := by
  induction h with
  | refl => exact hT
  | tail _ hs ih =>
    obtain ⟨k, hok, rfl, _⟩ := hs
    refine (mem_step A k).mpr (Or.inl ?_)
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp ih
    exact List.mem_eraseIdx_iff_getElem.mpr
      ⟨l.val, l.isLt, fun e => by
        have elk : l = k := Fin.ext e
        subst l
        exact he (hl ▸ hok), hl⟩

theorem Descendant.occurrence (h : I.Descendant J) (k : J.Index) :
    ∃ l : I.Index, ∃ hs : (J.table k).scope ⊆ (I.table l).scope,
      ((I.table l).project (J.table k).scope hs).rows ⊆ (J.table k).rows := by
  obtain ⟨T, hT, hs, hr⟩ := h _ (J.table_mem_constraints k)
  obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hT
  refine ⟨l, hs, ?_⟩
  rintro _ ⟨r, hr', rfl⟩
  exact hr r hr'

theorem Descendant.isExpandedCover (h : I.Descendant J) : IsExpandedCover I id J := by
  intro k
  obtain ⟨l, hs, hr⟩ := h.occurrence k
  exact Or.inl ⟨Subtype.val_injective, l, fun i => hs i.property, fun r hrow =>
    hr ⟨r, hrow, rfl⟩⟩

/-- Full nullary tables can be erased while keeping the original ambient variables. -/
theorem omitNullary_descendant (I : TableInstance D)
    (h : ∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty) :
    I.Descendant I.omitNullary ∧ I.omitNullary.solutions = I.solutions := by
  refine ⟨?_, I.omitNullary_solutions h⟩
  intro Q hQ
  change Q ∈ I.constraints.filter (fun T => decide T.scope.Nonempty) at hQ
  exact ⟨Q, (List.mem_filter.mp hQ).1, Q.weakens_refl⟩

private theorem exists_cylinder_eq_of_replacement_solvable [∀ x, Finite (D x)]
    (A : ∀ x, Algebra S (D x)) (P : Set (∀ x, D x)) (k : I.Index)
    (hc : J.Compatible A) (hd : I.Descendant J)
    (hsol : (I.replaceByWeakenings A k).SolvableWith P) (hf : ¬ J.SolvableWith P) :
    ∃ Q ∈ J.constraints, ∃ hs : Q.scope ⊆ (I.table k).scope,
      (Q.cylinder (I.table k).scope hs).rows = (I.table k).rows := by
  classical
  by_contra hn
  obtain ⟨a, ha, hsol⟩ := hsol
  obtain ⟨hother, hweak⟩ := (I.replaceByWeakenings_solutions_iff A k a).mp hsol
  refine hf ⟨a, ha, (J.mem_solutions_iff a).mpr ?_⟩
  intro Q hQ
  obtain ⟨T, hT, hTQ⟩ := hd Q hQ
  obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hT
  by_cases e : l = k
  · subst l
    obtain ⟨hs, hr⟩ := hTQ
    have hstrict : (I.table k).rows ⊂ (Q.cylinder (I.table k).scope hs).rows :=
      lt_of_le_of_ne hr (fun he => hn ⟨Q, hQ, hs, he.symm⟩)
    exact hweak _ ⟨hstrict, Q.cylinder_compatible A ((compatible_iff_mem A).mp hc Q hQ) hs⟩
  · exact Table.holds_of_weakens hTQ (hother l e)

theorem mem_of_replacement_solvable [∀ x, Finite (D x)]
    {I J : TableInstance D} (A : ∀ x, Algebra S (D x)) (P : Set (∀ x, D x)) (k : I.Index)
    (hnd : ∀ i : (I.table k).scope, ¬ (I.table k).Dummy i) (hc : J.Compatible A)
    (hd : I.Descendant J) (hsol : (I.replaceByWeakenings A k).SolvableWith P)
    (hf : ¬ J.SolvableWith P) : I.table k ∈ J.constraints := by
  obtain ⟨Q, hQ, hs, he⟩ := exists_cylinder_eq_of_replacement_solvable A P k hc hd hsol hf
  exact Table.eq_of_cylinder_eq hnd hs he ▸ hQ

theorem normalize_mem_of_replacement_solvable [∀ x, Finite (D x)] (hne : ∀ x, Nonempty (D x))
    {I J : TableInstance D} (A : ∀ x, Algebra S (D x)) (P : Set (∀ x, D x)) (k : I.Index)
    (hn : J.Normalized) (hc : J.Compatible A)
    (hd : I.Descendant J) (hsol : (I.replaceByWeakenings A k).SolvableWith P)
    (hf : ¬ J.SolvableWith P) : (I.table k).normalize ∈ J.constraints := by
  obtain ⟨Q, hQ, hs, he⟩ := exists_cylinder_eq_of_replacement_solvable A P k hc hd hsol hf
  have heq : (I.table k).normalize = Q := by
    apply Table.eq_of_holds_iff hne (I.table k).normalize_no_dummy (hn.2 Q hQ)
    intro a
    rw [(I.table k).normalize_holds_iff]
    change _ ∈ (I.table k).rows ↔ Q.holds a
    rw [← he]
    rfl
  exact heq.symm ▸ hQ

theorem descendant_of_weakeningPath [∀ x, Finite (D x)]
    {I J : TableInstance D} {A : ∀ x, Algebra S (D x)} {eligible : Table D → Prop} {P : Set (∀ x, D x)}
    (h : Relation.ReflTransGen (WeakeningStep A eligible P) I J) : I.Descendant J := by
  induction h with
  | refl => exact fun T hT => ⟨T, hT, T.weakens_refl⟩
  | tail _ he ih => exact Descendant.trans ih (step_properties he).1

/-- The rank of a table counts its rejected ambient assignments, regardless of its scope. -/
private noncomputable def tableRank [Finite V] [∀ x, Finite (D x)] (T : Table D) : Nat := by
  classical
  letI := Fintype.ofFinite (∀ x, D x)
  exact (Finset.univ.filter (fun a => ¬ T.holds a)).card

private theorem rank_lt_of_strictlyWeakens [Finite V] [∀ x, Finite (D x)]
    {T Q : Table D} (hne : ∀ x, Nonempty (D x)) (h : T.strictlyWeakens Q) :
    tableRank Q < tableRank T := by
  classical
  let := Fintype.ofFinite (∀ x, D x)
  obtain ⟨hs, hr⟩ := h
  apply Finset.card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact fun ht => ha (hr.1 ht)
  · intro he
    obtain ⟨r, hq, ht⟩ := Set.exists_of_ssubset hr
    obtain ⟨a, ea⟩ := Table.exists_assignment hne r
    have ha : a ∈ Finset.univ.filter (fun a => ¬ T.holds a) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (fun i : T.scope => a i.val) ∉ T.rows
      rwa [ea]
    rw [← he] at ha
    apply (Finset.mem_filter.mp ha).2
    change Table.restrictTuple hs (fun i : T.scope => a i.val) ∈ Q.rows
    rw [ea]
    exact hq

/-- Deleting extra occurrences after replacement still decreases the multiset order. -/
private theorem multiset_eq_or_decreases_of_le {M N : Multiset Nat} (h : M ≤ N) :
    M = N ∨ M.IsDershowitzMannaLT N := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  by_cases hz : R = 0
  · exact Or.inl (by simp [hz])
  · exact Or.inr ⟨M, 0, R, hz, by simp, rfl, by simp⟩

theorem wellFounded_weakeningStep [Finite V] [∀ x, Finite (D x)]
    (hne : ∀ x, Nonempty (D x)) (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (P : Set (∀ x, D x)) :
    WellFounded (fun J I => WeakeningStep A eligible P I J) := by
  classical
  let ranks (L : TableInstance D) : Multiset Nat := (L.constraints.map tableRank : List Nat)
  refine ((InvImage.wf ranks Multiset.wellFounded_isDershowitzMannaLT)).mono ?_
  intro J I h
  obtain ⟨k, _, rfl, _⟩ := h
  let L := I.replaceByWeakenings A k
  have hraw : (ranks L).IsDershowitzMannaLT (ranks I) := by
    let kept : Multiset Nat := ((I.constraints.eraseIdx k.val).map tableRank : List Nat)
    let added : Multiset Nat := (((I.table k).weakeningTables A).map tableRank : List Nat)
    refine ⟨kept, added, {tableRank (I.table k)}, by simp, ?_, ?_, ?_⟩
    · change ((I.constraints.eraseIdx k.val ++ (I.table k).weakeningTables A).map tableRank :
        List Nat) = kept + added
      simp only [List.map_append, kept, added, Multiset.coe_add]
    · have hp := (I.constraints.getElem_cons_eraseIdx_perm k.isLt).map
          (tableRank (V := V) (D := D))
      have he := Multiset.coe_eq_coe.mpr hp.symm
      rw [add_comm, Multiset.singleton_add, Multiset.cons_coe]
      exact he
    · intro a ha
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
      exact ⟨tableRank (I.table k), by simp,
        rank_lt_of_strictlyWeakens hne (Table.strictlyWeakens_of_mem_weakeningTables A hQ)⟩
  have hle : ranks L.deduplicate ≤ ranks L := by
    apply Multiset.coe_le.mpr
    exact ((List.dedup_sublist L.constraints).map tableRank).subperm
  change (ranks L.deduplicate).IsDershowitzMannaLT (ranks I)
  rcases multiset_eq_or_decreases_of_le hle with he | hd
  · rw [he]
    exact hraw
  · exact hd.trans hraw

/-- Every intermediate normalized instance retains compatible tables and preserves each
original implication along its ancestry. -/
private theorem weakeningPath_properties [∀ x, Finite (D x)]
    {A : ∀ x, Algebra S (D x)} {eligible : Table D → Prop} {P : Set (∀ x, D x)}
    (h : Relation.ReflTransGen (WeakeningStep A eligible P) I J)
    (hn : I.Normalized) (hc : I.Compatible A) (hf : ¬ I.SolvableWith P) :
    J.Normalized ∧ J.Compatible A ∧ ¬ J.SolvableWith P := by
  induction h with
  | refl => exact ⟨hn, hc, hf⟩
  | tail _ he ih =>
    obtain ⟨_, hnorm, hcomp, hfail⟩ := step_properties he
    exact ⟨hnorm ih.1, hcomp ih.2.1, hfail⟩

theorem normalize_mem_of_weakeningPath [∀ x, Finite (D x)] (hne : ∀ x, Nonempty (D x))
    {I J : TableInstance D} (A : ∀ x, Algebra S (D x)) (eligible : Table D → Prop) (U : ∀ x, Set (D x))
    (k : I.Index) (hc : I.Compatible A) (hf : ¬ (I.cap U).Solvable)
    (hs : ((I.replaceByWeakenings A k).cap U).Solvable)
    (h : Relation.ReflTransGen (WeakeningStep A eligible {a | ∀ x, a x ∈ U x}) I.normalize J) :
    (I.table k).normalize ∈ J.constraints := by
  obtain ⟨hn, he, hd, hcomp⟩ := I.normalize_properties A
  have hf' : ¬ I.normalize.SolvableWith {a | ∀ x, a x ∈ U x} := by
    rintro ⟨a, ha, hsol⟩
    apply hf
    change a ∈ I.normalize.solutions at hsol
    rw [he] at hsol
    exact (solvableWith_caps_iff (I := I) U).mp ⟨a, ha, hsol⟩
  obtain ⟨hJn, hJc, hJf⟩ := weakeningPath_properties h hn (hcomp hc) hf'
  exact normalize_mem_of_replacement_solvable hne A _ k hJn hJc
    (Descendant.trans hd (descendant_of_weakeningPath h))
    ((solvableWith_caps_iff U).mpr hs) hJf

private theorem exists_terminal_of_wellFounded {α : Type*} {r : α → α → Prop}
    (hwf : WellFounded fun y x => r x y) (x : α) :
    ∃ y, Relation.ReflTransGen r x y ∧ ∀ z, ¬ r y z := by
  classical
  induction x using hwf.induction with
  | h x ih =>
    by_cases hnext : ∃ y, r x y
    · obtain ⟨y, hxy⟩ := hnext
      obtain ⟨z, hyz, hz⟩ := ih y hxy
      exact ⟨z, (Relation.ReflTransGen.single hxy).trans hyz, hz⟩
    · exact ⟨x, .refl, fun y hy => hnext ⟨y, hy⟩⟩

theorem exists_maximal_weakening [Finite V] [∀ x, Finite (D x)]
    (hne : ∀ x, Nonempty (D x)) (I : TableInstance D) (A : ∀ x, Algebra S (D x))
    (eligible : Table D → Prop) (P : Set (∀ x, D x))
    (hc : I.Compatible A) (hf : ¬ I.SolvableWith P) :
    ∃ J, Relation.ReflTransGen (WeakeningStep A eligible P) I.normalize J ∧
      J.Normalized ∧ J.Compatible A ∧ I.Descendant J ∧ ¬ J.SolvableWith P ∧
      ∀ k : J.Index, eligible (J.table k) → (J.replaceByWeakenings A k).SolvableWith P := by
  classical
  obtain ⟨J, hpath, hterminal⟩ :=
    exists_terminal_of_wellFounded (wellFounded_weakeningStep hne A eligible P) I.normalize
  obtain ⟨hn, hsol, hd, hcomp⟩ := I.normalize_properties A
  have hf' : ¬ I.normalize.SolvableWith P := by
    rintro ⟨a, ha, hs⟩
    apply hf
    change a ∈ I.normalize.solutions at hs
    rw [hsol] at hs
    exact ⟨a, ha, hs⟩
  obtain ⟨hJn, hJc, hJf⟩ := weakeningPath_properties hpath hn (hcomp hc) hf'
  refine ⟨J, hpath, hJn, hJc, Descendant.trans hd (descendant_of_weakeningPath hpath), hJf, ?_⟩
  intro k he
  by_contra hfail
  apply hterminal (J.replaceByWeakenings A k).deduplicate
  refine ⟨k, he, rfl, fun ⟨a, ha, hs⟩ => hfail ⟨a, ha, ?_⟩⟩
  change a ∈ (J.replaceByWeakenings A k).deduplicate.solutions at hs
  rwa [deduplicate_solutions] at hs

theorem exists_crucial_descendant [Finite V] [∀ x, Finite (D x)] (I : TableInstance D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x))
    (hne : ∀ x, (U x).Nonempty) (hc : I.Compatible A) (hf : ¬ (I.cap U).Solvable) :
    ∃ J, Relation.ReflTransGen (WeakeningStep A (fun _ => True) {a | ∀ x, a x ∈ U x})
        I.normalize J ∧ J.Normalized ∧ J.Compatible A ∧ I.Descendant J ∧ J.Crucial A U := by
  classical
  have hdom : ∀ x, Nonempty (D x) := fun x => ⟨(hne x).choose⟩
  obtain ⟨J, hstep, hn, hcomp, hd, hfail, hrest⟩ :=
    exists_maximal_weakening hdom I A (fun _ => True) _ hc
      (fun h => hf ((solvableWith_caps_iff U).mp h))
  refine ⟨J, hstep, hn, hcomp, hd, ?_, fun k =>
    ⟨fun h => hfail ((solvableWith_caps_iff U).mpr h),
      (solvableWith_caps_iff U).mp (hrest k trivial), hn.2 _ (J.table_mem_constraints k)⟩⟩
  by_contra hindex
  exact hfail ⟨fun x => (hne x).choose, fun x => (hne x).choose_spec,
    fun k => (hindex ⟨k⟩).elim⟩

end TableInstance

theorem expandedCover_trans {V : Type v} {W : Type w} {X : Type z} {D : V → Type u}
    {I : TableInstance D} {p : W → V} {J : TableInstance (fun w => D (p w))}
    {q : X → W} {K : TableInstance (fun x => D (p (q x)))}
    (hI : IsExpandedCover I p J) (hJ : IsExpandedCover J q K) :
    IsExpandedCover I (p ∘ q) K := by
  intro k
  rcases hJ k with ⟨hinj, l, hl, hrows⟩ | ⟨hs, hdiag⟩
  · rcases hI l with ⟨hinj', m, hm, hrows'⟩ | ⟨hs', hdiag'⟩
    · refine Or.inl ⟨?_, m, fun i => hm ⟨q i.val, hl i⟩, fun r hr => ?_⟩
      · intro i j hij
        apply hinj
        exact congrArg Subtype.val (hinj' (a₁ := ⟨q i.val, hl i⟩) (a₂ := ⟨q j.val, hl j⟩) hij)
      · exact hrows _ (hrows' r hr)
    · exact Or.inr ⟨fun i j => hs' ⟨q i.val, hl i⟩ ⟨q j.val, hl j⟩,
        fun a => hrows _ (hdiag' a)⟩
  · exact Or.inr ⟨fun i j => congrArg p (hs i j), fun a => hdiag (fun w => a (p w))⟩

/-- Transport along the original copy map after weakening and normalizing the cover. -/
theorem expandedCover_descendant_preserves_supported_incidence_consistency {W : Type w}
    (I : AmbientTableInstance D) (parent : W → V)
    {J : TableInstance (fun x => D (parent x))}
    (K : AmbientTableInstance (fun x => D (parent x)))
    (h : IsExpandedCover I.toTableInstance parent J)
    (hd : J.Descendant K.toTableInstance)
    (hc : I.toTableInstance.CycleConsistent)
    (hi : I.toTableInstance.SupportedIncidenceIrreducible)
    (hn : ∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) :
    K.toTableInstance.CycleConsistent ∧ K.toTableInstance.SupportedIncidenceIrreducible ∧
      ∀ k : K.toTableInstance.Index, (K.toTableInstance.table k).rows.Nonempty := by
  have hK : IsExpandedCover I.toTableInstance parent K.toTableInstance :=
    expandedCover_trans h hd.isExpandedCover
  obtain ⟨hKc, hKi⟩ :=
    TableInstance.expandedCover_preserves_supported_incidence_consistency I parent K hK hc hi hn
  refine ⟨hKc, hKi, fun k => ?_⟩
  rcases hK k with ⟨_, l, _, hrows⟩ | ⟨_, hdiag⟩
  · obtain ⟨r, hr⟩ := hn l
    exact ⟨_, hrows r hr⟩
  · exact ⟨_, hdiag (fun x => (I.nonemptyDomain x).some)⟩

theorem expandedCover_lift_cap_solution {V : Type v} {W : Type w} {D : V → Type u}
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (U : ∀ x, Set (D x)) (h : IsExpandedCover I parent J) (hs : (I.cap U).Solvable) :
    (J.cap (fun x => U (parent x))).Solvable := by
  obtain ⟨a, ha, hcap⟩ := (I.cap_solvable_iff U).mp hs
  exact (J.cap_solvable_iff _).mpr ⟨_, expandedCover_lift_solution h a ha, fun x => hcap _⟩

namespace Table

private theorem exactCopy_of_copyRows_eq {W : Type w} {parent : W → V} {T : Table D}
    {Q : Table (fun x => D (parent x))}
    (hnd : ∀ i : T.scope, ¬ T.Dummy i)
    (h : ∀ i : Q.scope, parent i.val ∈ T.scope)
    (hinj : Function.Injective (fun i : Q.scope => parent i.val))
    (he : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow parent h r ∈ Q.rows) :
    T.ExactCopy parent Q := by
  classical
  refine ⟨h, ⟨fun i j e => hinj (congrArg Subtype.val e), ?_⟩, he⟩
  intro i
  by_contra hi
  apply hnd i
  apply support_of_invariant (Finset.erase_subset _ _)
  intro r t hrt hr
  apply (he t).mpr
  suffices hcopy : ExpandedCoverSpec.copyRow parent h r = ExpandedCoverSpec.copyRow parent h t by
    rw [← hcopy]
    exact (he r).mp hr
  funext j
  have hj : parent j.val ∈ T.scope.erase i.val :=
    Finset.mem_erase.mpr ⟨fun e => hi ⟨j, Subtype.ext e⟩, h j⟩
  exact congrFun hrt ⟨parent j.val, hj⟩

private theorem compatible_copyRows {W : Type w} {parent : W → V} {T : Table D}
    {Q : Table (fun x => D (parent x))} (A : ∀ x, Algebra S (D x))
    (h : ∀ i : Q.scope, parent i.val ∈ T.scope)
    (hc : Q.Compatible (fun x => A (parent x))) :
    (Table.mk T.scope {r | ExpandedCoverSpec.copyRow parent h r ∈ Q.rows}).Compatible A := by
  intro f a ha
  exact hc f (fun i => ExpandedCoverSpec.copyRow parent h (a i)) ha

end Table

namespace TableInstance

theorem exists_exactCopy_of_admissible_replacement [∀ x, Finite (D x)] {W : Type w}
    (I : TableInstance D) (A : ∀ x, Algebra S (D x)) (k : I.Index)
    {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (P : Set (∀ x, D x)) (P' : Set (∀ x, D (parent x)))
    (hlift : ∀ a ∈ P, (fun x => a (parent x)) ∈ P')
    (hnd : ∀ i : (I.table k).scope, ¬ (I.table k).Dummy i)
    (hc : J.Compatible (fun x => A (parent x))) (hcov : IsExpandedCover I parent J)
    (hs : (I.replaceByWeakenings A k).SolvableWith P) (hf : ¬ J.SolvableWith P') :
    ∃ l : J.Index, (I.table k).ExactCopy parent (J.table l) := by
  classical
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨hother, hweak⟩ := (I.replaceByWeakenings_solutions_iff A k a).mp hs
  have hfail : ¬ (∀ l, (J.table l).holds (fun x => a (parent x))) :=
    fun hsol => hf ⟨_, hlift a ha, hsol⟩
  obtain ⟨l, hl⟩ := not_forall.mp hfail
  rcases hcov l with ⟨hinj, m, hm, hr⟩ | ⟨_, hdiag⟩
  · have e : m = k := by
      by_contra hne
      exact hl (hr _ (hother m hne))
    subst m
    let R : Set (ScopeTuple D (I.table k).scope) :=
      {r | ExpandedCoverSpec.copyRow parent hm r ∈ (J.table l).rows}
    have hsub : (I.table k).rows ⊆ R := fun r h => hr r h
    have he : (I.table k).rows = R := by
      by_contra hne
      have hstrict : (I.table k).StrictWeakening A R :=
        ⟨lt_of_le_of_ne hsub hne, Table.compatible_copyRows A hm (hc l)⟩
      exact hl (hweak R hstrict)
    exact ⟨l, Table.exactCopy_of_copyRows_eq hnd hm hinj (fun r => by
      change r ∈ (I.table k).rows ↔ r ∈ R
      rw [he])⟩
  · exact (hl (hdiag a)).elim

theorem exists_exactCopy_of_replacement_solvable {V : Type v} {W : Type w}
    {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} [∀ x, Finite (D x)]
    (I : TableInstance D) (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)) (k : I.Index)
    {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (hnd : ∀ i : (I.table k).scope, ¬ (I.table k).Dummy i)
    (hc : J.Compatible (fun x => A (parent x))) (hcov : IsExpandedCover I parent J)
    (hs : ((I.replaceByWeakenings A k).cap U).Solvable)
    (hf : ¬ (J.cap (fun x => U (parent x))).Solvable) :
    ∃ l : J.Index, (I.table k).ExactCopy parent (J.table l) :=
  I.exists_exactCopy_of_admissible_replacement A k {a | ∀ x, a x ∈ U x}
    {a | ∀ x, a x ∈ U (parent x)} (fun _ ha x => ha (parent x)) hnd hc hcov
    ((solvableWith_caps_iff U).mpr hs) (fun h => hf ((solvableWith_caps_iff _).mp h))

end TableInstance

/-- Compatible descendants preserve the labelled cover with the same parent map. -/
theorem labelledExpandedCover_of_descendant {W : Type w}
    {I : TableInstance D} {parent : W → V} {J K : TableInstance (fun x => D (parent x))}
    {old : W → Option V} {A : ∀ x, Algebra S (D x)} {B : ∀ x, Algebra S (D (parent x))}
    (h : IsLabelledExpandedCover I parent J old A B) (hd : J.Descendant K)
    (hc : K.Compatible B) : IsLabelledExpandedCover I parent K old A B := by
  have hcover : IsExpandedCover I parent K :=
    expandedCover_trans h.isAlgebraExpandedCover.2 hd.isExpandedCover
  refine ⟨h.1, h.2.1, fun k => ?_⟩
  exact (hcover k).imp (fun hk => ⟨hc k, hk⟩) id

private theorem cap_table_eq {I : TableInstance D} (U : ∀ x, Set (D x))
    (k : (I.cap U).Index) (l : I.Index) (e : k.val = l.val) :
    (I.cap U).table k = (I.table l).cap U := by
  have hk : k.val < (I.constraints.map fun T => T.cap U).length := k.isLt
  change (I.constraints.map fun T => T.cap U)[k.val]'hk =
    (I.constraints[l.val]'(l.isLt)).cap U
  rw [List.getElem_map]
  congr

theorem expandedCover_cap {W : Type w}
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    (U : ∀ x, Set (D x)) (h : IsExpandedCover I parent J) :
    IsExpandedCover (I.cap U) parent (J.cap (fun x => U (parent x))) := by
  intro k
  let l : J.Index := ⟨k.val, by simpa [TableInstance.cap, TableInstance.capSpec] using k.isLt⟩
  rw [cap_table_eq (fun x => U (parent x)) k l rfl]
  rcases h l with ⟨hinj, m, hm, hr⟩ | ⟨hs, hdiag⟩
  · let mc : (I.cap U).Index :=
      ⟨m.val, by simp [TableInstance.cap, TableInstance.capSpec]⟩
    refine Or.inl ⟨hinj, mc, ?_⟩
    rw [cap_table_eq U mc m rfl]
    exact ⟨hm, fun r hmem => hr (fun i => (r i).val) hmem⟩
  · exact Or.inr ⟨hs, fun a => hdiag (fun x => (a x).val)⟩

end TopicsUA.CSP
