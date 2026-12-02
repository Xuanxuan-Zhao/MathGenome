import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ExplicitCSPTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SpecialWNU
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.ExplicitCSPTables

open UniversalAlgebra
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

universe u v w

abbrev project := @TopicsUA.CSP.ExplicitCSPTablesSpec.project
abbrev cylinder := @TopicsUA.CSP.ExplicitCSPTablesSpec.cylinder
abbrev supportTest := @TopicsUA.CSP.ExplicitCSPTablesSpec.supportTest
abbrev essentialScope := @TopicsUA.CSP.ExplicitCSPTablesSpec.essentialScope
abbrev normalize := @TopicsUA.CSP.ExplicitCSPTablesSpec.normalize
abbrev isFull := @TopicsUA.CSP.ExplicitCSPTablesSpec.isFull
abbrev normalizeInput := @TopicsUA.CSP.ExplicitCSPTablesSpec.normalizeInput
abbrev normalizeInputCount := @TopicsUA.CSP.ExplicitCSPTablesSpec.normalizeInputCount
abbrev closedRows := @TopicsUA.CSP.ExplicitCSPTablesSpec.closedRows
abbrev compatibleRows := @TopicsUA.CSP.ExplicitCSPTablesSpec.compatibleRows
abbrev strictRows := @TopicsUA.CSP.ExplicitCSPTablesSpec.strictRows
abbrev weakenings := @TopicsUA.CSP.ExplicitCSPTablesSpec.weakenings
abbrev cap := @TopicsUA.CSP.ExplicitCSPTablesSpec.cap
abbrev normalizeCapped := @TopicsUA.CSP.ExplicitCSPTablesSpec.normalizeCapped
abbrev testAssignment := @TopicsUA.CSP.ExplicitCSPTablesSpec.testAssignment
abbrev replaceOne := @TopicsUA.CSP.ExplicitCSPTablesSpec.replaceOne
abbrev replaceAll := @TopicsUA.CSP.ExplicitCSPTablesSpec.replaceAll
abbrev unarySize := @TopicsUA.CSP.ExplicitCSPTablesSpec.unarySize
abbrev unarySizeSum := @TopicsUA.CSP.ExplicitCSPTablesSpec.unarySizeSum
abbrev rank := @TopicsUA.CSP.ExplicitCSPTablesSpec.rank
abbrev represents := @TopicsUA.CSP.ExplicitCSPTablesSpec.represents
abbrev preserves := @TopicsUA.CSP.ExplicitCSPTablesSpec.preserves
abbrev occurrence := @TopicsUA.CSP.ExplicitCSPTablesSpec.occurrence
abbrev compile := @TopicsUA.CSP.ExplicitCSPTablesSpec.compile
abbrev compileWord := @TopicsUA.CSP.ExplicitCSPTablesSpec.compileWord
abbrev allDomains := @TopicsUA.CSP.ExplicitCSPTablesSpec.allDomains
abbrev boundedScopes := @TopicsUA.CSP.ExplicitCSPTablesSpec.boundedScopes
abbrev tableCatalogue := @TopicsUA.CSP.ExplicitCSPTablesSpec.tableCatalogue
abbrev allChoices := @TopicsUA.CSP.ExplicitCSPTablesSpec.allChoices
abbrev validChoice := @TopicsUA.CSP.ExplicitCSPTablesSpec.validChoice
abbrev lookup := @TopicsUA.CSP.ExplicitCSPTablesSpec.lookup
abbrev RelationData := @TopicsUA.CSP.ExplicitCSPTablesSpec.RelationData
abbrev Choice := @TopicsUA.CSP.ExplicitCSPTablesSpec.Choice

section FiniteTables

variable {V : Type v} {D : V → Type u}
variable [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

private theorem toTable_injective : Function.Injective (ExplicitTable.toTable (D := D)) := by
  rintro ⟨p, R⟩ ⟨q, S⟩ h
  have e := congrArg Table.scope h
  change p = q at e
  subst q
  have he : (R : Set (ScopeTuple D p)) = ↑S :=
    (Table.mk.injEq _ _ _ _).mp h |>.2.eq
  exact congrArg (ExplicitTable.mk p) (Finset.coe_injective he)

theorem project_correct : ExplicitCSPTablesSpec.ProjectCorrectStatement.{u,v} := by
  intro V D _ _ _ T p h
  change Table.mk p ((T.rows.image (Table.restrictTupleSpec h) : Set (ScopeTuple D p))) = _
  congr 1
  ext r
  exact Finset.mem_image

theorem cylinder_correct : ExplicitCSPTablesSpec.CylinderCorrectStatement.{u,v} := by
  intro V D _ _ _ T q h
  change Table.mk q (((Finset.univ.filter (fun r => Table.restrictTupleSpec h r ∈ T.rows)) : Set (ScopeTuple D q))) = _
  congr 1
  ext r
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

theorem cap_correct : ExplicitCSPTablesSpec.CapCorrectStatement.{u,v} := by
  intro V D _ _ _ T U
  change Table.mk T.scope (((Finset.univ.filter (fun r : ScopeTuple (fun x => ↥(U x)) T.scope =>
    (fun i => (r i).val) ∈ T.rows)) : Set (ScopeTuple (fun x => ↥(U x)) T.scope))) = _
  congr 1
  ext r
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

private theorem supportTest_iff (T : ExplicitTable D) (p : Finset V) (h : p ⊆ T.scope) :
    supportTest T p h ↔ T.toTable.Supports p := by
  have he : (cylinder (project T p h) T.scope h).toTable =
      (T.toTable.project p h).cylinder T.scope h := by
    have hp := project_correct T p h
    have hc := cylinder_correct (project T p h) T.scope h
    calc
      _ = (project T p h).toTable.cylinder T.scope h := hc
      _ = _ := by
        have aux (P Q : Table D) (e : P = Q) (hP : P.scope ⊆ T.scope) (hQ : Q.scope ⊆ T.scope) :
            P.cylinder T.scope hP = Q.cylinder T.scope hQ := by cases e; rfl
        exact aux _ _ hp _ _
  change (cylinder (project T p h) T.scope h).rows = T.rows ↔ _
  refine Finset.coe_inj.symm.trans ?_
  change (cylinder (project T p h) T.scope h).toTable.rows = T.toTable.rows ↔ _
  have heq := (Table.mk.injEq _ _ _ _).mp he |>.2.eq
  exact ⟨fun hR => ⟨h, heq.symm.trans hR⟩, fun ⟨_, hR⟩ => heq.trans hR⟩

theorem normalize_correct : ExplicitCSPTablesSpec.NormalizeCorrectStatement.{u,v} := by
  intro V D _ _ _ T
  have e : essentialScope T = T.toTable.normalize.scope := by
    ext x
    by_cases hx : x ∈ T.scope
    · refine Iff.trans Finset.mem_filter (Iff.trans (and_iff_right hx) ?_)
      refine (not_congr ((supportTest_iff T _ _).trans ?_)).trans
        (T.toTable.normalize_scope_iff ⟨x, hx⟩).symm
      unfold Table.Dummy Table.DummySpec
      have he : T.scope.erase x = @Finset.erase V (Classical.decEq V) T.scope x :=
        Finset.ext fun y => by simp only [Finset.mem_erase]
      exact he ▸ Iff.rfl
    · have hout : x ∉ T.toTable.normalize.scope :=
        fun h => hx (T.toTable.exists_min_support.choose_spec.1.choose h)
      simp [ExplicitCSPTablesSpec.essentialScope, hx, hout]
  calc
    (normalize T).toTable = T.toTable.project (essentialScope T) _ := project_correct _ _ _
    _ = _ := by
      have aux (p q : Finset V) (he : p = q) (hp : p ⊆ T.toTable.scope)
          (hq : q ⊆ T.toTable.scope) : T.toTable.project p hp = T.toTable.project q hq := by
        cases he
        rfl
      exact aux _ _ e _ _

private theorem explicit_solution_iff (ts : List (ExplicitTable D)) (a : ∀ x, D x) :
    a ∈ (explicitTableInstance ts).solutions ↔ ∀ T ∈ ts, T.toTable.holds a := by
  rw [TableInstance.mem_solutions_iff]
  simp only [explicitTableInstance, List.mem_map]
  exact ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, fun h _ ⟨T, hT, e⟩ => e ▸ h T hT⟩

private theorem full_holds (T : ExplicitTable D) (h : isFull T) (a : ∀ x, D x) :
    T.toTable.holds a := by
  change (fun i : T.scope => a i.val) ∈ T.rows
  change T.rows = Finset.univ at h
  rw [h]
  exact Finset.mem_univ _

private theorem mem_normalized_list (ts : List (ExplicitTable D)) (T : ExplicitTable D) :
    T ∈ ((ts.map normalize).filter (fun Q => decide (¬ isFull Q))).dedup ↔
      (∃ R ∈ ts, normalize R = T) ∧ ¬ isFull T := by
  simp [List.mem_filter]

theorem normalize_input_correct : ExplicitCSPTablesSpec.NormalizeInputCorrectStatement.{u,v} := by
  intro V D _ _ _ _ ts a
  simp only [explicit_solution_iff]
  have he : (∀ x, Fintype.card (D x) ≠ 0) := fun x =>
    (Fintype.card_pos_iff.mpr ⟨a x⟩).ne'
  constructor
  · rintro ⟨out, hout, hsol⟩ T hT
    unfold ExplicitCSPTablesSpec.normalizeInput at hout
    split at hout
    · cases hout
      have h : (normalize T).toTable.holds a := by
        by_cases hf : isFull (normalize T)
        · exact full_holds _ hf _
        · exact hsol _ ((mem_normalized_list _ _).mpr ⟨⟨T, hT, rfl⟩, hf⟩)
      rw [normalize_correct] at h
      exact (T.toTable.normalize_holds_iff _).mp h
    · contradiction
  · intro hsol
    have hr : ∀ T ∈ ts, T.rows.Nonempty := fun T hT => ⟨_, hsol T hT⟩
    refine ⟨_, ite_eq_left ⟨he, hr⟩, ?_⟩
    intro T hT
    obtain ⟨⟨R, hR, rfl⟩, _⟩ := (mem_normalized_list _ _).mp hT
    rw [normalize_correct]
    exact (R.toTable.normalize_holds_iff _).mpr (hsol R hR)

theorem normalize_input_form : ExplicitCSPTablesSpec.NormalizeInputFormStatement.{u,v} := by
  intro V D _ _ _ _ ts out hout
  unfold ExplicitCSPTablesSpec.normalizeInput at hout
  split at hout
  next h =>
    cases hout
    refine ⟨List.nodup_dedup _, fun x => Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (h.1 x)), ?_⟩
    intro T hT
    obtain ⟨⟨R, hR, rfl⟩, hf⟩ := (mem_normalized_list _ _).mp hT
    refine ⟨(h.2 R hR).image _, hf, ?_, ⟨R, hR, rfl⟩⟩
    change ∀ i : (normalize R).toTable.scope, ¬ (normalize R).toTable.Dummy i
    rw [normalize_correct]
    exact R.toTable.normalize_no_dummy
  next => contradiction

theorem reject_exactly : ExplicitCSPTablesSpec.RejectExactlyStatement.{u,v} := by
  intro V D _ _ _ _
  classical
  intro ts
  have hc (x : V) : Fintype.card (D x) = 0 ↔ IsEmpty (D x) :=
    Fintype.card_eq_zero_iff
  unfold ExplicitCSPTablesSpec.normalizeInput
  rw [ite_eq_right_iff]
  simp only [Option.some_ne_none, imp_false, not_and_or, not_forall, not_not, hc,
    exists_prop, Finset.not_nonempty_iff_eq_empty]

theorem base_cases : ExplicitCSPTablesSpec.BaseCasesStatement.{u,v} := by
  intro V D _ _ _
  classical
  constructor
  · intro h
    exact ⟨fun x => Classical.choice (h x), (explicit_solution_iff _ _).mpr (by simp)⟩
  · intro ts a h
    constructor
    · rintro ⟨b, hb⟩
      have e : b = a := funext (fun x => h x (b x))
      rwa [e] at hb
    · exact fun ha => ⟨a, ha⟩

theorem singleton_test : ExplicitCSPTablesSpec.SingletonTestStatement.{u,v} := by
  intro V D _ _ _ ts a ha
  rw [base_cases.2 ts a ha, explicit_solution_iff]
  simp [ExplicitCSPTablesSpec.testAssignment, List.all_eq_true, Table.holdsSpec,
    ExplicitTable.toTable]

theorem normalize_capped_correct : ExplicitCSPTablesSpec.NormalizeCappedCorrectStatement.{u,v} := by
  intro V D _ _ _ _ ts U a
  unfold ExplicitCSPTablesSpec.normalizeCapped
  rw [normalize_input_correct, explicit_solution_iff, explicit_solution_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun T => imp_congr_right fun _ => ?_
  rw [cap_correct]
  rfl

theorem normalize_input_size : ExplicitCSPTablesSpec.NormalizeInputSizeStatement.{u,v} := by
  intro V D _ _ _ _ ts out h
  unfold ExplicitCSPTablesSpec.normalizeInput at h
  split at h
  · cases h
    exact ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans_eq (List.length_map _)
  · contradiction

open ExplicitCSPTablesSpec (scanAnyCount dedupCount normalizationCandidates)

private theorem scanAnyCount_correct {α : Type*} (p : α → Bool) (xs : List α) :
    (scanAnyCount p xs).1 = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [scanAnyCount, List.any_cons, h, ih]

private theorem scanAnyCount_bound {α : Type*} (p : α → Bool) (xs : List α) :
    (scanAnyCount p xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    cases h : p a <;> simp [scanAnyCount, h]
    omega

private theorem dedupCount_correct {α : Type*} [DecidableEq α] (xs : List α) :
    (dedupCount xs).1 = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : ((xs.dedup.any fun b => decide (a = b)) = true) ↔ a ∈ xs := by
      rw [List.any_eq_true]
      simp only [decide_eq_true_eq, List.mem_dedup]
      exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
    simp only [dedupCount, scanAnyCount_correct, ih, List.dedup_cons]
    by_cases ha : a ∈ xs <;> simp [h, ha]

private theorem dedupCount_bound {α : Type*} [DecidableEq α] (xs : List α) :
    (dedupCount xs).2 ≤ xs.length ^ 2 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    have hsearch := scanAnyCount_bound (fun b => decide (a = b)) (dedupCount xs).1
    have hlen := (List.dedup_sublist xs).length_le
    rw [← dedupCount_correct] at hlen
    simp only [dedupCount, List.length_cons, pow_two, Nat.succ_mul, Nat.mul_succ] at *
    omega

private theorem normalizationCandidates_correct (ts : List (ExplicitTable D)) :
    (normalizationCandidates ts).1 =
      (ts.map normalize).filter (fun Q => decide (¬ isFull Q)) := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    by_cases h : isFull (normalize T) <;>
      simp [normalizationCandidates, h, ih]

private theorem normalizationCandidates_bound (ts : List (ExplicitTable D)) (k : Nat)
    (h : ∀ T ∈ ts, T.scope.card ≤ k) :
    (normalizationCandidates ts).2 ≤ (k + 3) * ts.length := by
  induction ts with
  | nil => simp [normalizationCandidates]
  | cons T ts ih =>
    have hT := h T List.mem_cons_self
    have hts := ih (fun R hR => h R (List.mem_cons_of_mem _ hR))
    simp only [normalizationCandidates, List.length_cons, Nat.mul_succ]
    omega

private theorem scan_nonempty_tables (ts : List (ExplicitTable D)) :
    (scanAnyCount (fun T => decide (¬ T.rows.Nonempty)) ts).1 = false ↔
      ∀ T ∈ ts, T.rows.Nonempty := by
  rw [scanAnyCount_correct]
  simp only [List.any_eq_false, Bool.not_eq_true, decide_eq_false_iff_not, not_not]

theorem normalize_input_count_correct : ExplicitCSPTablesSpec.NormalizeInputCountCorrectStatement.{u,v} := by
  intro V D _ _ _ _ ts
  unfold ExplicitCSPTablesSpec.normalizeInputCount ExplicitCSPTablesSpec.normalizeInput
  simp only [scan_nonempty_tables]
  split
  · simp only [dedupCount_correct, normalizationCandidates_correct]
  · rfl

theorem normalize_input_count_bound : ExplicitCSPTablesSpec.NormalizeInputCountBoundStatement.{u,v} := by
  intro V D _ _ _ _ ts k h
  have hscan := scanAnyCount_bound (fun T : ExplicitTable D => decide (¬ T.rows.Nonempty)) ts
  have hcand := normalizationCandidates_bound ts k h
  have hlen : (normalizationCandidates ts).1.length ≤ ts.length := by
    rw [normalizationCandidates_correct]
    exact (List.length_filter_le _ _).trans_eq (List.length_map _)
  have hdedup := (dedupCount_bound (normalizationCandidates ts).1).trans
    (Nat.pow_le_pow_left hlen 2)
  unfold ExplicitCSPTablesSpec.normalizeInputCount
  have he : (k + 5) * ts.length =
      (k + 3) * ts.length + ts.length + ts.length := by simp [Nat.add_mul]; omega
  rw [he]
  dsimp only
  split <;> dsimp only <;> omega

theorem capped_normalization_work : ExplicitCSPTablesSpec.CappedNormalizationWorkStatement.{u,v} := by
  intro V D _ _ _ _ ts U k h
  dsimp only
  refine ⟨normalize_input_count_correct _, ?_⟩
  simpa only [List.length_map] using
    normalize_input_count_bound (ts.map (fun T => cap T U)) k (by
      intro T hT
      obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hT
      exact h R hR)

theorem projected_scopes : ExplicitCSPTablesSpec.ProjectedScopesStatement.{u,v} := by
  intro V D _ _ _
  exact fun _ _ => Finset.mem_powerset

theorem restricted_compatible : ExplicitCSPTablesSpec.RestrictedCompatibleStatement.{u,v} := by
  intro V D _ _ _ m f T U hU hT
  rw [cap_correct]
  exact T.toTable.cap_compatible (WalksSpec.domainAlgebras f) _ hU hT

theorem compatible_rows_correct : ExplicitCSPTablesSpec.CompatibleRowsCorrectStatement.{u,v} := by
  intro V D _ _ _ m f p R
  rw [ExplicitCSPTablesSpec.compatibleRows, Finset.mem_filter, Finset.mem_powerset,
    and_iff_right (Finset.subset_univ _)]
  change closedRows f ⟨p, R⟩ ↔ IsSubuniverse (Algebra.pi (fun i : p => WalksSpec.domainAlgebras f i.val))
    (↑R : Set (ScopeTuple D p))
  constructor
  · intro h s a ha
    exact h a ha
  · intro h a ha
    exact h () a ha

private theorem strictRows_correct {m : Nat} (f : DomainOperations D m) (T : ExplicitTable D)
    (R : Finset (ScopeTuple D T.scope)) :
    R ∈ strictRows f T ↔ T.toTable.StrictWeakening (WalksSpec.domainAlgebras f) (R : Set (ScopeTuple D T.scope)) := by
  change R ∈ ExplicitCSPTablesSpec.strictRows f T ↔ _
  rw [ExplicitCSPTablesSpec.strictRows, Finset.mem_filter, compatible_rows_correct]
  change _ ∧ T.rows ⊂ R ↔
    ((T.rows : Set (ScopeTuple D T.scope)) ⊂ (R : Set (ScopeTuple D T.scope))) ∧ _
  rw [Finset.coe_ssubset]
  exact and_comm

theorem weakening_membership : ExplicitCSPTablesSpec.WeakeningMembershipStatement.{u,v} := by
  intro V D _ _ _ m f T Q
  classical
  rw [ExplicitCSPTablesSpec.weakenings, Finset.mem_filter, Finset.mem_image, and_comm]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨(R : Set (ScopeTuple D T.scope)), (strictRows_correct f T R).mp hR, normalize_correct _⟩
  · rintro ⟨R, hR, he⟩
    rw [← Set.coe_toFinset R] at hR he
    exact ⟨R.toFinset, (strictRows_correct f T _).mpr hR,
      toTable_injective ((normalize_correct _).trans he.symm)⟩

theorem weakening_correct : ExplicitCSPTablesSpec.WeakeningCorrectStatement.{u,v} := by
  intro V D _ _ _ m f T a
  constructor
  · intro h R hR
    obtain ⟨Q, hQ⟩ := (Table.mk T.scope R).exists_explicit
    have hn : (normalize Q).toTable = (Table.mk T.scope R).normalize := by
      rw [normalize_correct, hQ]
    have ha : (normalize Q).toTable.holds a := by
      by_cases hf : isFull (normalize Q)
      · exact full_holds _ hf _
      · exact h _ ((weakening_membership f T _).mpr ⟨hf, R, hR, hn⟩)
    rw [hn] at ha
    exact ((Table.mk T.scope R).normalize_holds_iff a).mp ha
  · intro h Q hQ
    obtain ⟨_, R, hR, e⟩ := (weakening_membership f T Q).mp hQ
    rw [e]
    exact ((Table.mk T.scope R).normalize_holds_iff a).mpr (h R hR)

private theorem normalize_scope_subset (T : ExplicitTable D) :
    (normalize T).scope ⊆ T.scope :=
  Finset.filter_subset _ _

private theorem normalized_cylinder_rows (T : ExplicitTable D) :
    (cylinder (normalize T) T.scope (normalize_scope_subset T)).rows = T.rows := by
  have e : (normalize T).scope = T.toTable.normalize.scope :=
    congrArg Table.scope (normalize_correct T)
  have h : T.toTable.Supports (normalize T).scope := by
    rw [e]
    exact T.toTable.exists_min_support.choose_spec.1
  exact (supportTest_iff T _ (normalize_scope_subset T)).mpr h

private theorem normalize_cylinder (Q : ExplicitTable D) (p : Finset V) (hp : Q.scope ⊆ p)
    (defaultRow : ScopeTuple D p) (hQ : ∀ i : Q.scope, ¬ Q.toTable.Dummy i) :
    normalize (cylinder Q p hp) = Q := by
  classical
  let C := cylinder Q p hp
  let liftRow (r : ScopeTuple D Q.scope) : ScopeTuple D p :=
    fun i => if hx : i.val ∈ Q.scope then r ⟨i.val, hx⟩ else defaultRow i
  have hlift (r : ScopeTuple D Q.scope) : Table.restrictTupleSpec hp (liftRow r) = r := by
    funext i
    simp [Table.restrictTupleSpec, liftRow, i.property]
  have hmem (r : ScopeTuple D p) : r ∈ C.toTable.rows ↔ Table.restrictTupleSpec hp r ∈ Q.rows :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hproj : (C.toTable.project Q.scope hp).rows = Q.toTable.rows := by
    ext r
    change (∃ a ∈ C.toTable.rows, Table.restrictTupleSpec hp a = r) ↔ r ∈ Q.rows
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hmem a).mp ha
    · intro hr
      exact ⟨liftRow r, (hmem _).mpr (by rwa [hlift]), hlift r⟩
  have hsup : C.toTable.Supports Q.scope := by
    refine (C.toTable.supports_iff_of_subset hp).mpr fun r => ?_
    rw [hproj]
    exact (hmem r).symm
  have hscope : C.toTable.normalize.scope = Q.scope := by
    let : DecidableEq V := Classical.decEq V
    ext x
    have htest (hx : x ∈ p) : x ∈ C.toTable.normalize.scope ↔ ¬ C.toTable.Dummy ⟨x, hx⟩ :=
      C.toTable.normalize_scope_iff ⟨x, hx⟩
    constructor
    · intro hx
      have hxp := C.toTable.exists_min_support.choose_spec.1.choose hx
      by_contra hn
      apply (htest hxp).mp hx
      exact C.toTable.supports_mono (fun y hy => Finset.mem_erase.mpr
        ⟨fun e => hn ((show y = x from e) ▸ hy), hp hy⟩) (Finset.erase_subset _ _) hsup
    · intro hx
      apply (htest (hp hx)).mpr
      intro hd
      apply hQ ⟨x, hx⟩
      let hsub : Q.scope.erase x ⊆ Q.scope := Finset.erase_subset _ _
      apply (Q.toTable.supports_iff_of_subset hsub).mpr
      intro r
      constructor
      · rintro ⟨s, hs, he⟩
        have hdc := (C.toTable.supports_iff_of_subset (Finset.erase_subset x p)).mp hd
        have hc : liftRow r ∈ C.toTable.rows := by
          apply (hdc _).mp
          refine ⟨liftRow s, (hmem _).mpr (by rwa [hlift]), ?_⟩
          funext i
          have hi := Finset.mem_erase.mp i.property
          by_cases hq : i.val ∈ Q.scope
          · simpa [Table.restrictTupleSpec, liftRow, hq] using
              congrFun he ⟨i.val, Finset.mem_erase.mpr ⟨hi.1, hq⟩⟩
          · simp [Table.restrictTupleSpec, liftRow, hq]
        change r ∈ Q.rows
        simpa only [hlift] using (hmem _).mp hc
      · exact fun hr => ⟨r, hr, rfl⟩
  have hn : C.toTable.normalize = C.toTable.project Q.scope hp := by
    have aux (q r : Finset V) (e : q = r) (hq : q ⊆ C.scope) (hr : r ⊆ C.scope) :
        C.toTable.project q hq = C.toTable.project r hr := by cases e; rfl
    exact aux _ _ hscope _ _
  apply toTable_injective
  change (normalize C).toTable = Q.toTable
  rw [normalize_correct C]
  change C.toTable.normalize = Q.toTable
  rw [hn]
  change Table.mk Q.scope (C.toTable.project Q.scope hp).rows = Q.toTable
  rw [hproj]
  rfl

theorem weakening_cylinder : ExplicitCSPTablesSpec.WeakeningCylinderStatement.{u,v} := by
  intro V D _ _ _ m f T Q
  classical
  constructor
  · intro h
    obtain ⟨himage, hfull⟩ := Finset.mem_filter.mp h
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp himage
    let U : ExplicitTable D := ⟨T.scope, R⟩
    have hs := (strictRows_correct f T R).mp hR
    refine ⟨hfull, ?_, normalize_scope_subset U, ?_, ?_⟩
    · change ∀ i : (normalize U).toTable.scope, ¬ (normalize U).toTable.Dummy i
      exact (normalize_correct U).symm ▸ U.toTable.normalize_no_dummy
    · rw [normalize_correct]
      exact U.toTable.normalize_compatible _ hs.2
    · rw [normalized_cylinder_rows U]
      exact (Finset.coe_ssubset).mp hs.1
  · rintro ⟨hfull, hdummy, hp, hcomp, hstrict⟩
    let C := cylinder Q T.scope hp
    have hc : C.toTable.Compatible (WalksSpec.domainAlgebras f) := by
      rw [cylinder_correct]
      exact Q.toTable.cylinder_compatible _ hcomp hp
    have hR : C.rows ∈ strictRows f T :=
      (strictRows_correct f T _).mpr ⟨Finset.coe_ssubset.mpr hstrict, hc⟩
    obtain ⟨z, _, _⟩ := Finset.exists_of_ssubset hstrict
    have he : normalize C = Q := normalize_cylinder Q _ hp z hdummy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨C.rows, hR, he⟩, hfull⟩

theorem replace_one_correct : ExplicitCSPTablesSpec.ReplaceOneCorrectStatement.{u,v} := by
  intro V D _ _ _ m f ts j a
  dsimp only
  rw [TableInstance.replaceByWeakenings_solutions_iff]
  have hget : (explicitTableInstance ts).table
      ⟨j.val, by simp [explicitTableInstance]⟩ = ts[j].toTable := by
    simp [TableInstance.table, explicitTableInstance]
  rw [hget]
  simp only [ExplicitCSPTablesSpec.replaceOne, Finset.mem_union, or_imp, forall_and,
    List.mem_toFinset]
  refine and_congr ?_ (weakening_correct f ts[j] a)
  constructor
  · intro h i hi
    have hlt : i.val < ts.length := by
      simpa [TableInstance.Index, explicitTableInstance] using i.isLt
    have hne : i.val ≠ j.val := fun e => hi (Fin.ext e)
    have ht : ts[i.val] ∈ ts.eraseIdx j.val :=
      List.mem_eraseIdx_iff_getElem.mpr ⟨i.val, hlt, hne, rfl⟩
    simpa [TableInstance.table, explicitTableInstance] using h _ ht
  · intro h T hT
    obtain ⟨i, hlt, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hT
    have hi : i < (explicitTableInstance ts).constraints.length := by simpa [explicitTableInstance]
    simpa [TableInstance.table, explicitTableInstance] using
      h (⟨i, hi⟩ : (explicitTableInstance ts).Index) (fun e => hne (congrArg Fin.val e))

theorem replace_all_correct : ExplicitCSPTablesSpec.ReplaceAllCorrectStatement.{u,v} := by
  intro V D _ _ _ m f ts a
  simp only [ExplicitCSPTablesSpec.replaceAll, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · intro h T hT
    exact (weakening_correct f T a).mp (fun Q hQ => h Q ⟨T, hT, hQ⟩)
  · rintro h Q ⟨T, hT, hQ⟩
    exact (weakening_correct f T a).mpr (h T hT) Q hQ

end FiniteTables

section Template

variable {L : Signature.{w}} (B : Template.{w, u} L)

private theorem preserves_eval {n m : Nat} (f : (Fin n → B.Carrier) → B.Carrier)
    (hf : preserves B f) (t : Term (OperationIdentitiesSpec.signature n) (Fin m)) :
    preserves B (t.eval (OperationIdentitiesSpec.algebra f)) := by
  induction t with
  | var i =>
    intro s a ha
    simpa only [Term.eval_var] using ha i
  | app σ ts ih =>
    intro s a ha
    simp only [Term.eval_app]
    exact hf s (fun j i => (ts j).eval (OperationIdentitiesSpec.algebra f) (fun b => a b i))
      (fun j => ih j s a ha)

theorem special_polymorphism : ExplicitCSPTablesSpec.SpecialPolymorphism.{w,u} := by
  intro L B n f hn hw hf
  obtain ⟨m, t, hm, ho, hs⟩ := exists_specialWNUTerm_oneOperation f hw
  exact ⟨m, t, hm, ho, hs, preserves_eval B f hf t⟩

theorem relation_data_exists : ExplicitCSPTablesSpec.RelationDataExists.{w,u} := by
  classical
  intro L B
  exact ⟨fun s => (B.Rel s).toFinset, fun s => Set.coe_toFinset _⟩

variable [DecidableEq B.Carrier]

private theorem occurrence_correct (rel : RelationData B) (hr : represents B rel)
    {n : Nat} (c : Constraint L n) :
    (occurrence B rel c).toTable = WalksSpec.fixedTemplateTable B c := by
  change Table.mk (Finset.univ.image c.2) _ = Table.mk (Finset.univ.image c.2) _
  congr 1
  ext r
  let t : Fin (L.arity c.1) → B.Carrier := fun j =>
    r ⟨c.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  change ((r ∈ Finset.univ.filter (fun r =>
    (fun j => r ⟨c.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) ∈ rel c.1)) ↔ _)
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact Set.ext_iff.mp (hr c.1) t

private theorem occurrence_scope_bound (rel : RelationData B) {n : Nat} (c : Constraint L n) :
    (occurrence B rel c).scope.card ≤ TimeModelSpec.maxArity L := by
  exact Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.le_sup (f := L.arity) (Finset.mem_univ c.1))

theorem compile_normalization_work : ExplicitCSPTablesSpec.CompileNormalizationWork.{w,u} := by
  intro L B _ rel I
  dsimp only
  refine ⟨normalize_input_count_correct _, ?_⟩
  simpa only [Fintype.card_fin, List.length_map] using
    normalize_input_count_bound (I.constraints.map (occurrence B rel)) (TimeModelSpec.maxArity L)
      (by
        intro T hT
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hT
        exact occurrence_scope_bound B rel c)

theorem compile_correct : ExplicitCSPTablesSpec.CompileCorrect.{w,u} := by
  intro L B _ rel hr I a
  change (∃ out, normalizeInput (I.constraints.map (occurrence B rel)) = some out ∧
    a ∈ (explicitTableInstance out).solutions) ↔ I.Satisfies B a
  have han := normalize_input_correct (I.constraints.map (occurrence B rel))
    (a : Fin I.numVars → B.Carrier)
  refine han.trans ?_
  have hei : explicitTableInstance (I.constraints.map (occurrence B rel)) = I.toTableInstance B := by
    change TableInstance.mk ((I.constraints.map (occurrence B rel)).map ExplicitTable.toTable) =
      TableInstance.mk (I.constraints.map (WalksSpec.fixedTemplateTable B))
    simp only [List.map_map, Function.comp_def, occurrence_correct B rel hr]
  exact (Iff.of_eq (congrArg (fun J => a ∈ J.solutions) hei)).trans
    (I.toTableInstance_solutions_iff B a)

theorem compile_compatible : ExplicitCSPTablesSpec.CompileCompatible.{w,u} := by
  intro L B _ rel hr m f hf I out ho
  have hn := (normalize_input_form _ _ ho).2.2
  have original (c : Constraint L I.numVars) :
      (WalksSpec.fixedTemplateTable B c).Compatible (WalksSpec.domainAlgebras (fun _ => f)) := by
    intro s a ha
    let t : Fin (L.arity c.1) → (Finset.univ.image c.2 : Finset (Fin I.numVars)) :=
      fun j => ⟨c.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    exact hf c.1 (fun j i => a j (t i)) ha
  have htable (T : ExplicitTable (fun _ : Fin I.numVars => B.Carrier)) (hT : T ∈ out) :
      T.toTable.Compatible (WalksSpec.domainAlgebras (fun _ => f)) ∧
      T.scope.card ≤ TimeModelSpec.maxArity L := by
    obtain ⟨R, hR, rfl⟩ := (hn T hT).2.2.2
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hR
    have hn' := normalize_correct (occurrence B rel c)
    rw [occurrence_correct B rel hr] at hn'
    constructor
    · rw [hn']
      exact (WalksSpec.fixedTemplateTable B c).normalize_compatible _ (original c)
    · have hsub : (normalize (occurrence B rel c)).scope ⊆ Finset.univ.image c.2 :=
        Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (occurrence_scope_bound B rel c)
  refine ⟨?_, fun T hT => (htable T hT).2⟩
  intro k
  have hk := List.get_mem (l := (explicitTableInstance out).constraints) k
  obtain ⟨T, hT, he⟩ := List.mem_map.mp hk
  change T.toTable = (explicitTableInstance out).table k at he
  rw [← he]
  exact (htable T hT).1

theorem compile_word_correct : ExplicitCSPTablesSpec.CompileWordCorrect.{w,u} := by
  intro L B _ rel hr e w
  unfold ExplicitCSPTablesSpec.compileWord TimeModelSpec.cspLanguage
  cases hd : TimeModelSpec.decodeInstance e w with
  | none => simp
  | some I =>
    constructor
    · rintro ⟨out, ho, hs⟩
      cases h : compile B rel I with
      | none => simp [h] at ho
      | some tables =>
        simp only [h, Option.map_some, Option.some.injEq] at ho
        subst out
        obtain ⟨a, ha⟩ := hs
        exact ⟨I, rfl, a, (compile_correct B rel hr I a).mp ⟨tables, h, ha⟩⟩
    · rintro ⟨J, hJ, a, ha⟩
      cases hJ
      obtain ⟨tables, hout, hsol⟩ := (compile_correct B rel hr I a).mpr ha
      exact ⟨⟨I.numVars, tables⟩, by simp [hout], a, hsol⟩

end Template

section Dictionaries

theorem domain_enumeration : ExplicitCSPTablesSpec.DomainEnumeration.{u} := by
  intro A _ _ U
  exact Finset.mem_powerset.mpr (Finset.subset_univ _)

theorem dictionary_correct : ExplicitCSPTablesSpec.DictionaryCorrect.{u} := by
  classical
  intro A _ _ m f
  have hall (c : Choice A) : c ∈ allChoices := by
    cases c with
    | ba C =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (domain_enumeration C)))
    | center C =>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (domain_enumeration C)))
    | pc G C =>
      apply Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨(G, C),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), domain_enumeration C⟩,
        rfl⟩
  refine ⟨(allDomains ×ˢ allChoices).filter (fun uc => validChoice f uc.1 uc.2), ?_⟩
  intro U c
  have hU : U ∈ ExplicitCSPTablesSpec.allDomains := domain_enumeration U
  simp [ExplicitCSPTablesSpec.lookup, hall, hU]

theorem dictionary_bound : ExplicitCSPTablesSpec.DictionaryBound.{u} := by
  intro A _ _
  have hd : (allDomains (A := A)).card = 2 ^ Fintype.card A := by
    simp [ExplicitCSPTablesSpec.allDomains]
  refine ⟨hd, ?_⟩
  unfold ExplicitCSPTablesSpec.allChoices
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) (le_refl _)).trans ?_
  rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_prod, hd]
  omega

theorem scope_bound : ExplicitCSPTablesSpec.ScopeBound := by
  intro n k
  constructor
  · intro p
    simp only [ExplicitCSPTablesSpec.boundedScopes, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨j, hj, e⟩ => e.symm ▸ Nat.le_of_lt_succ hj,
      fun h => ⟨p.card, Nat.lt_succ_of_le h, rfl⟩⟩
  · unfold ExplicitCSPTablesSpec.boundedScopes
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (n + 1) ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n _).trans
          ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      _ = _ := by simp

end Dictionaries

section Rank

variable {V : Type v} {D : V → Type u}
variable [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

private theorem tuple_bound (d k : Nat) (p : Finset V) (hd : 0 < d)
    (hD : ∀ x, Fintype.card (D x) ≤ d) (hp : p.card ≤ k) :
    Fintype.card (ScopeTuple D p) ≤ d ^ k := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : p, d := Finset.prod_le_prod (fun i _ => hD i.val)
    _ = d ^ p.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hd hp

theorem enumeration_bounds : ExplicitCSPTablesSpec.EnumerationBoundsStatement.{u,v} := by
  intro V D _ _ _ m f d k T hd hD hT
  have h := tuple_bound (D := D) d k T.scope hd hD hT
  have hrows : (compatibleRows f T.scope).card ≤ 2 ^ (d ^ k) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powerset, Finset.card_univ]
    exact Nat.pow_le_pow_right (by decide) h
  refine ⟨h, hrows, ?_⟩
  exact (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hrows))

theorem closure_checks : ExplicitCSPTablesSpec.ClosureChecksStatement.{u,v} := by
  intro V D _ _ _ m d k T hd hD hT
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left (tuple_bound (D := D) d k T.scope hd hD hT) _

private theorem unary_bound (d : Nat) (T : ExplicitTable D)
    (hD : ∀ x, Fintype.card (D x) ≤ d) :
    unarySizeSum T ≤ T.scope.card * d := by
  change (∑ i : T.scope, (T.rows.image (fun r => r i)).card) ≤ _
  calc
    _ ≤ ∑ _i : T.scope, d := Finset.sum_le_sum (fun i _ =>
      (Finset.card_le_univ _).trans (hD i.val))
    _ = _ := by simp

private theorem rank_lower (d k : Nat) (T : ExplicitTable D) :
    T.scope.card * (k * d + 1) * (d ^ k + 1) ≤ rank d k T := by
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

private theorem rank_upper (d k : Nat) (T : ExplicitTable D)
    (hD : ∀ x, Fintype.card (D x) ≤ d) (hT : T.scope.card ≤ k) :
    rank d k T < (T.scope.card + 1) * (k * d + 1) * (d ^ k + 1) := by
  have hu : unarySizeSum T ≤ k * d :=
    (unary_bound d T hD).trans (Nat.mul_le_mul_right d hT)
  let b := d ^ k + 1
  have hmul : (T.scope.card * (k * d + 1) + unarySizeSum T + 1) * b ≤
      (T.scope.card + 1) * (k * d + 1) * b := by
    rw [Nat.add_mul T.scope.card]
    exact Nat.mul_le_mul_right _ (by omega)
  change (T.scope.card * (k * d + 1) + unarySizeSum T) * b +
    (d ^ k - T.rows.card) < (T.scope.card + 1) * (k * d + 1) * b
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hsmall : d ^ k - T.rows.card < b := by dsimp [b]; omega
  omega

theorem rank_bound : ExplicitCSPTablesSpec.RankBoundStatement.{u,v} := by
  intro V D _ _ _ d k T hD hT
  exact (rank_upper d k T hD hT).trans_le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hT)))

private theorem rank_of_smaller_scope {E : V → Type w} [∀ x, Fintype (E x)]
    [∀ x, DecidableEq (E x)] (d k : Nat) (T : ExplicitTable D) (Q : ExplicitTable E)
    (hE : ∀ x, Fintype.card (E x) ≤ d) (hq : Q.scope.card < T.scope.card)
    (hT : T.scope.card ≤ k) : rank d k Q < rank d k T := by
  exact ((rank_upper d k Q hE (hq.le.trans hT)).trans_le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq))).trans_le (rank_lower d k T)

private theorem unary_size_subdirect (T : ExplicitTable D) (h : T.toTable.Subdirect) (i : T.scope) :
    unarySize T i = Fintype.card (D i.val) := by
  change (T.rows.image (fun r => r i)).card = _
  suffices he : T.rows.image (fun r => r i) = Finset.univ by simp [he]
  ext a
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨r, hr, e⟩ := (T.toTable.subdirect_iff.mp h) i a
  exact Finset.mem_image.mpr ⟨r, hr, e⟩

private theorem normalize_eq_of_scope (T : ExplicitTable D) (e : (normalize T).scope = T.scope) :
    normalize T = T := by
  have h (p : Finset V) (hp : p ⊆ T.scope) (he : p = T.scope) : project T p hp = T := by
    subst p
    cases T with
    | mk s r =>
      change ExplicitTable.mk s (r.image (fun a i => a ⟨i.val, _⟩)) = ExplicitTable.mk s r
      exact congrArg (ExplicitTable.mk s) (Finset.image_id (s := r))
  exact h _ _ e

theorem weakening_rank : ExplicitCSPTablesSpec.WeakeningRankStatement.{u,v} := by
  intro V D _ _ _ m f d k T Q hd hD hk hs hQ
  obtain ⟨hQ', hfull⟩ := Finset.mem_filter.mp hQ
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ'
  have hstrict : T.rows ⊂ R := (Finset.mem_filter.mp hR).2
  let U : ExplicitTable D := ⟨T.scope, R⟩
  have hsub : (normalize U).scope ⊆ T.scope := normalize_scope_subset U
  by_cases he : (normalize U).scope = T.scope
  · change rank d k (normalize U) < rank d k T
    rw [normalize_eq_of_scope U he]
    have hs' : U.toTable.Subdirect := by
      apply U.toTable.subdirect_iff.mpr
      intro i a
      obtain ⟨r, hr, er⟩ := (T.toTable.subdirect_iff.mp hs) i a
      exact ⟨r, hstrict.le hr, er⟩
    have e : unarySizeSum U = unarySizeSum T := by
      change (∑ i : T.scope, unarySize U i) = ∑ i : T.scope, unarySize T i
      exact Finset.sum_congr rfl (fun i _ =>
        (unary_size_subdirect U hs' i).trans (unary_size_subdirect T hs i).symm)
    have hc : R.card ≤ d ^ k :=
      (Finset.card_le_univ _).trans (tuple_bound (D := D) d k T.scope hd hD hk)
    have hlt := Finset.card_lt_card hstrict
    change (T.scope.card * (k * d + 1) + unarySizeSum U) * (d ^ k + 1) +
      (d ^ k - R.card) < (T.scope.card * (k * d + 1) + unarySizeSum T) *
        (d ^ k + 1) + (d ^ k - T.rows.card)
    rw [e]
    omega
  · exact rank_of_smaller_scope d k T (normalize U) hD
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, he⟩)) hk

theorem restriction_rank : ExplicitCSPTablesSpec.RestrictionRankStatement.{u,v} := by
  intro V D _ _ _ d k T U hd hD hk
  let C := cap T U
  change rank d k (normalize C) ≤ rank d k T
  by_cases he : (normalize C).scope = T.scope
  · rw [normalize_eq_of_scope C he]
    let vals (i : T.scope) : Finset (D i.val) :=
      (C.rows.image (fun r => r i)).image Subtype.val
    have hmem (r : ScopeTuple (fun x => ↥(U x)) T.scope) :
        r ∈ C.rows ↔ (fun i => (r i).val) ∈ T.rows :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    have hcard (i : T.scope) : (vals i).card = unarySize C i :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hsub (i : T.scope) : vals i ⊆ T.rows.image (fun r => r i) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨(fun j => (r j).val), (hmem r).mp hr, rfl⟩
    have hle (i : T.scope) : unarySize C i ≤ unarySize T i := by
      rw [← hcard]
      exact Finset.card_le_card (hsub i)
    by_cases hall : ∀ i : T.scope, unarySize C i = unarySize T i
    · have hvals (i : T.scope) : vals i = T.rows.image (fun r => r i) :=
        Finset.eq_of_subset_of_card_le (hsub i) ((hcard i).trans (hall i)).ge
      have hcap (r : ScopeTuple D T.scope) (hr : r ∈ T.rows) (i : T.scope) :
          r i ∈ U i.val := by
        have hv : r i ∈ vals i := by
          rw [hvals]
          exact Finset.mem_image_of_mem _ hr
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hv
        exact hy ▸ y.property
      let embed (r : ScopeTuple (fun x => ↥(U x)) T.scope) : ScopeTuple D T.scope :=
        fun i => (r i).val
      have hinj : Function.Injective embed :=
        fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
      have himage : C.rows.image embed = T.rows := by
        ext r
        constructor
        · rintro h
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
          exact (hmem s).mp hs
        · intro hr
          let s : ScopeTuple (fun x => ↥(U x)) T.scope := fun i => ⟨r i, hcap r hr i⟩
          exact Finset.mem_image.mpr ⟨s, (hmem s).mpr hr, rfl⟩
      have hr : C.rows.card = T.rows.card :=
        (Finset.card_image_of_injective C.rows hinj).symm.trans (congrArg Finset.card himage)
      have hs : unarySizeSum C = unarySizeSum T := Finset.sum_congr rfl (fun i _ => hall i)
      change (T.scope.card * (k * d + 1) + unarySizeSum C) * (d ^ k + 1) +
          (d ^ k - C.rows.card) ≤ rank d k T
      rw [hs, hr]
      rfl
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hs : unarySizeSum C < unarySizeSum T :=
        Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩
      let b := d ^ k + 1
      have hmul : (T.scope.card * (k * d + 1) + unarySizeSum C + 1) * b ≤
          (T.scope.card * (k * d + 1) + unarySizeSum T) * b :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      change (T.scope.card * (k * d + 1) + unarySizeSum C) * b + (d ^ k - C.rows.card) ≤
        (T.scope.card * (k * d + 1) + unarySizeSum T) * b + (d ^ k - T.rows.card)
      have hsmall : d ^ k - C.rows.card < b := by dsimp [b]; omega
      omega
  · have hE (x : V) : Fintype.card ↥(U x) ≤ d :=
      (Fintype.card_subtype_le _).trans (hD x)
    exact (rank_of_smaller_scope d k T (normalize C) hE
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨normalize_scope_subset C, he⟩)) hk).le

end Rank

theorem catalogue_correct : ExplicitCSPTablesSpec.CatalogueCorrect.{u} := by
  intro n m E _ _ f k T
  cases T with
  | mk p R =>
    simp only [ExplicitCSPTablesSpec.tableCatalogue, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, S, hS, e⟩
      cases e
      exact ⟨((scope_bound n k).1 p).mp hq, (compatible_rows_correct f p R).mp hS⟩
    · rintro ⟨hp, hR⟩
      exact ⟨p, ((scope_bound n k).1 p).mpr hp, R, (compatible_rows_correct f p R).mpr hR, rfl⟩

theorem catalogue_bound : ExplicitCSPTablesSpec.CatalogueBound.{u} := by
  intro n m E _ _ f d k hd hD
  unfold ExplicitCSPTablesSpec.tableCatalogue
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ boundedScopes n k, 2 ^ (d ^ k) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.card_image_le.trans
        (enumeration_bounds f d k (⟨p, ∅⟩ : ExplicitTable E) hd hD
          (((scope_bound n k).1 p).mp hp)).2.1
    _ = (boundedScopes n k).card * 2 ^ (d ^ k) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (scope_bound n k).2

end TopicsUA.CSP.ExplicitCSPTables
