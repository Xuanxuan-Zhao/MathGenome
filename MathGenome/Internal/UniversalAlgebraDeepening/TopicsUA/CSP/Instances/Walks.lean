import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w

namespace Table

abbrev holds := @Table.holdsSpec
abbrev restrictTuple := @Table.restrictTupleSpec
abbrev project := @Table.projectSpec
abbrev cylinder := @Table.cylinderSpec
abbrev unary := @Table.unarySpec
abbrev binary := @Table.binarySpec
abbrev Subdirect := @Table.SubdirectSpec
abbrev cap := @Table.capSpec
abbrev restrictionHom := @Table.restrictionHomSpec
abbrev Compatible := @Table.CompatibleSpec
abbrev StrictWeakening := @Table.StrictWeakeningSpec
abbrev weakeningRows := @Table.weakeningRowsSpec
abbrev Critical := @Table.CriticalSpec
abbrev row := @Table.rowSpec
abbrev sameColumn := @Table.sameColumnSpec
abbrev RectangularAt := @Table.RectangularAtSpec
abbrev Supports := @Table.SupportsSpec
noncomputable abbrev Dummy := @Table.DummySpec
noncomputable abbrev normalize := @Table.normalizeSpec
noncomputable abbrev weakeningTables := @Table.weakeningTablesSpec

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
variable (T : Table D)

theorem cap_compatible (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x))
    (hU : ∀ x, IsSubuniverse (A x) (U x)) (hT : T.Compatible A) :
    (T.cap U).Compatible (fun x => (hU x).algebra) := by
  intro σ a ha
  exact hT σ (fun j i => (a j i).val) ha

/-- Finite-domain tables admit the explicit row-list encoding. -/
theorem exists_explicit [∀ x, Finite (D x)] : ∃ E : ExplicitTable D, E.toTable = T := by
  let (i : T.scope) := Fintype.ofFinite (D i.val)
  classical
  let rows := T.rows.toFinset
  refine ⟨⟨T.scope, rows⟩, ?_⟩
  change Table.mk T.scope (↑rows) = T
  cases T with
  | mk scope rel =>
    exact congrArg (Table.mk scope) (Set.coe_toFinset rel)

theorem subdirect_iff :
    T.Subdirect ↔ ∀ (i : T.scope) (a : D i.val), ∃ r ∈ T.rows, r i = a := by
  change T.SubdirectSpec ↔ _
  simp only [SubdirectSpec, Set.eq_univ_iff_forall, unarySpec, Set.mem_ofPred_eq]

theorem binary_self (i : T.scope) (a b : D i.val) (h : T.Subdirect) :
    T.binary i i a b ↔ a = b := by
  constructor
  · rintro ⟨r, _, ha, hb⟩
    exact ha.symm.trans hb
  · rintro rfl
    obtain ⟨r, hr, ha⟩ := T.subdirect_iff.mp h i a
    exact ⟨r, hr, ha, ha⟩

/-- The binary table projection is subdirect in the sense of DB02. -/
theorem binary_subdirect (i j : T.scope) (h : T.Subdirect) :
    IsSubdirect {ab : D i.val × D j.val | T.binary i j ab.1 ab.2} := by
  rw [isSubdirect_iff]
  constructor
  · intro a
    obtain ⟨r, hr, ha⟩ := T.subdirect_iff.mp h i a
    exact ⟨r j, r, hr, ha, rfl⟩
  · intro b
    obtain ⟨r, hr, hb⟩ := T.subdirect_iff.mp h j b
    exact ⟨r i, r, hr, rfl, hb⟩

theorem binary_compatible (A : ∀ x, Algebra S (D x)) (hT : T.Compatible A)
    (i j : T.scope) :
    IsCompatibleRelation (A i.val) (A j.val)
      {ab : D i.val × D j.val | T.binary i j ab.1 ab.2} := by
  classical
  intro σ a ha
  change ∀ k, ∃ r ∈ T.rows, r i = (a k).1 ∧ r j = (a k).2 at ha
  choose r hr hi hj using ha
  exact ⟨_, hT σ r hr, congrArg ((A i.val).op σ) (funext hi),
    congrArg ((A j.val).op σ) (funext hj)⟩

theorem project_project {p q : Finset V} (hp : p ⊆ q) (hq : q ⊆ T.scope) :
    (T.project q hq).project p hp = T.project p (fun _ h => hq (hp h)) := by
  change Table.mk p {r | ∃ b ∈ (T.project q hq).rows, restrictTuple hp b = r} =
    Table.mk p {r | ∃ a ∈ T.rows, restrictTuple (fun _ h => hq (hp h)) a = r}
  congr 1
  ext r
  change (∃ b, (∃ a ∈ T.rows, restrictTuple hq a = b) ∧ restrictTuple hp b = r) ↔
    ∃ a ∈ T.rows, restrictTuple (fun _ h => hq (hp h)) a = r
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, e⟩
    exact ⟨a, ha, e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨restrictTuple hq a, ⟨a, ha, rfl⟩, e⟩

theorem project_compatible (A : ∀ x, Algebra S (D x)) (hT : T.Compatible A)
    {p : Finset V} (h : p ⊆ T.scope) : (T.project p h).Compatible A := by
  classical
  intro σ a ha
  change ∀ j, ∃ r ∈ T.rows, restrictTuple h r = a j at ha
  choose r hr he using ha
  refine ⟨_, hT σ r hr, ?_⟩
  funext i
  change (A i.val).op σ (fun j => r j ⟨i.val, h i.property⟩) =
    (A i.val).op σ (fun j => a j i)
  exact congrArg ((A i.val).op σ) (funext fun j => congrFun (he j) i)

theorem cylinder_compatible (A : ∀ x, Algebra S (D x)) (hT : T.Compatible A)
    {q : Finset V} (h : T.scope ⊆ q) : (T.cylinder q h).Compatible A := by
  intro σ a ha
  exact hT σ (fun j => restrictTuple h (a j)) ha

/-- A consequence on a smaller scope gives a strict weakening precisely when
its cylinder is strictly larger, provided it is compatible. -/
theorem strictWeakening_cylinder_iff (A : ∀ x, Algebra S (D x))
    (Q : Table D) (h : Q.scope ⊆ T.scope) (hQ : Q.Compatible A) :
    T.StrictWeakening A (Q.cylinder T.scope h).rows ↔ T.rows ⊂ (Q.cylinder T.scope h).rows :=
  ⟨And.left, fun hs => ⟨hs, Q.cylinder_compatible A hQ h⟩⟩

theorem supports_iff_of_subset {p : Finset V} (h : p ⊆ T.scope) :
    T.Supports p ↔ ∀ r, restrictTuple h r ∈ (T.project p h).rows ↔ r ∈ T.rows := by
  constructor
  · rintro ⟨_, e⟩ r
    exact Set.ext_iff.mp e r
  · intro he
    exact ⟨h, Set.ext he⟩

theorem supports_trans {p q : Finset V} (hq : q ⊆ T.scope) (hT : T.Supports q)
    (hp : (T.project q hq).Supports p) : T.Supports p := by
  let hp' : p ⊆ q := hp.choose
  let hpt : p ⊆ T.scope := fun _ h => hq (hp' h)
  refine (T.supports_iff_of_subset hpt).mpr fun r => ?_
  refine Iff.trans ?_ ((((T.project q hq).supports_iff_of_subset hp').mp hp
    (restrictTuple hq r)).trans ((T.supports_iff_of_subset hq).mp hT r))
  change (∃ a ∈ T.rows, restrictTuple hpt a = restrictTuple hpt r) ↔
    ∃ b ∈ (T.project q hq).rows, restrictTuple hp' b = restrictTuple hp' (restrictTuple hq r)
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨restrictTuple hq a, ⟨a, ha, rfl⟩, e⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, e⟩
    exact ⟨a, ha, e⟩

theorem supports_mono {p q : Finset V} (hpq : p ⊆ q) (hq : q ⊆ T.scope)
    (hp : T.Supports p) : T.Supports q := by
  refine (T.supports_iff_of_subset hq).mpr fun r => ?_
  constructor
  · rintro ⟨t, ht, e⟩
    apply ((T.supports_iff_of_subset hp.choose).mp hp r).mp
    refine ⟨t, ht, ?_⟩
    funext i
    exact congrFun e ⟨i.val, hpq i.property⟩
  · exact fun hr => ⟨r, hr, rfl⟩

theorem supports_inter {p q : Finset V} (hp : T.Supports p) (hq : T.Supports q) :
    haveI := Classical.decEq V
    T.Supports (p ∩ q) := by
  classical
  let hpq : p ∩ q ⊆ T.scope := fun _ h => hp.choose (Finset.mem_inter.mp h).1
  refine (T.supports_iff_of_subset hpq).mpr fun r => ?_
  constructor
  · rintro ⟨t, ht, e⟩
    let mid : ScopeTuple D T.scope := fun i => if i.val ∈ p then r i else t i
    have hmid : mid ∈ T.rows := by
      apply ((T.supports_iff_of_subset hq.choose).mp hq mid).mp
      refine ⟨t, ht, ?_⟩
      funext i
      change t ⟨i.val, hq.choose i.property⟩ =
        if i.val ∈ p then r ⟨i.val, hq.choose i.property⟩ else t ⟨i.val, hq.choose i.property⟩
      by_cases hi : i.val ∈ p
      · rw [ite_eq_left hi]
        exact congrFun e ⟨i.val, Finset.mem_inter.mpr ⟨hi, i.property⟩⟩
      · rw [ite_eq_right hi]
    apply ((T.supports_iff_of_subset hp.choose).mp hp r).mp
    exact ⟨mid, hmid, funext fun i => ite_eq_left i.property⟩
  · exact fun hr => ⟨r, hr, rfl⟩

theorem normalize_scope_iff (i : T.scope) : i.val ∈ T.normalize.scope ↔ ¬ T.Dummy i := by
  classical
  let p := T.exists_min_support.choose
  have hp : T.Supports p := T.exists_min_support.choose_spec.1
  constructor
  · intro hi hd
    have hsupport : T.Supports (p ∩ T.scope.erase i.val) := T.supports_inter hp hd
    have hmin := T.exists_min_support.choose_spec.2 _ hsupport
    have heq : p ∩ T.scope.erase i.val = p :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hmin
    change i.val ∈ p at hi
    exact (Finset.notMem_erase i.val T.scope) (Finset.mem_inter.mp (heq.symm ▸ hi)).2
  · intro hn
    by_contra hi
    apply hn
    exact T.supports_mono (fun x hx => Finset.mem_erase.mpr
      ⟨fun e => hi (e ▸ hx), hp.choose hx⟩) (Finset.erase_subset _ _) hp

theorem normalize_holds_iff (a : ∀ x, D x) : T.normalize.holds a ↔ T.holds a := by
  let p := T.exists_min_support.choose
  have hp : T.Supports p := T.exists_min_support.choose_spec.1
  exact (T.supports_iff_of_subset hp.choose).mp hp (fun i => a i.val)

theorem normalize_no_dummy (i : T.normalize.scope) : ¬ T.normalize.Dummy i := by
  classical
  intro hi
  let p := T.exists_min_support.choose
  have hp : T.Supports p := T.exists_min_support.choose_spec.1
  have hs : T.Supports (p.erase i.val) := T.supports_trans hp.choose hp hi
  exact (Nat.not_lt_of_ge (T.exists_min_support.choose_spec.2 _ hs))
    (Finset.card_erase_lt_of_mem i.property)

theorem normalize_compatible (A : ∀ x, Algebra S (D x)) (h : T.Compatible A) :
    T.normalize.Compatible A :=
  T.project_compatible A h T.exists_min_support.choose_spec.1.choose

theorem critical_iff_no_intersection (A : ∀ x, Algebra S (D x)) :
    T.Critical A ↔ T.Compatible A ∧ T.rows ≠ Set.univ ∧
      ¬ ∃ F : Set (Set (ScopeTuple D T.scope)),
        (∀ R ∈ F, T.StrictWeakening A R) ∧ T.rows = ⋂₀ F := by
  simp only [Critical]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h ⟨F, hF, e⟩
    apply h
    apply Set.Subset.antisymm
    · exact fun r hr R hR => hR.1.1 hr
    · intro r hr
      rw [e, Set.mem_sInter]
      exact fun R hR => hr R (hF R hR)
  · intro h e
    exact h ⟨{R | T.StrictWeakening A R}, fun _ hR => hR, e.trans (by
      ext r
      exact Set.mem_sInter.symm)⟩

private theorem sameColumn_equivalence (i : T.scope) (hT : T.Subdirect)
    (hi : T.RectangularAt i) : Equivalence (T.sameColumn i) := by
  constructor
  · intro a
    obtain ⟨r, hr, ha⟩ := T.subdirect_iff.mp hT i a
    exact ⟨fun j => r j.val, ⟨r, hr, ha, fun _ => rfl⟩, ⟨r, hr, ha, fun _ => rfl⟩⟩
  · rintro a b ⟨c, ha, hb⟩
    exact ⟨c, hb, ha⟩
  · rintro a b d hab ⟨c, hb, hd⟩
    exact ⟨c, (hi hab).symm ▸ hb, hd⟩

private theorem sameColumn_compatible (A : ∀ x, Algebra S (D x))
    (hT : T.Compatible A) (i : T.scope) :
    UniversalAlgebra.Compatible (A i.val) (T.sameColumn i) := by
  classical
  intro σ a b h
  change ∀ k, ∃ c : (∀ j : {j : T.scope // j ≠ i}, D j.val.val), (∃ r ∈ T.rows, r i = a k ∧ ∀ j, r j.val = c j) ∧
    (∃ t ∈ T.rows, t i = b k ∧ ∀ j, t j.val = c j) at h
  choose c h using h
  choose r hr hra hrc using fun k => (h k).1
  choose t ht htb htc using fun k => (h k).2
  refine ⟨fun j => (A j.val.val).op σ (fun k => c k j), ⟨_, hT σ r hr, ?_, ?_⟩,
    ⟨_, hT σ t ht, ?_, ?_⟩⟩
  · exact congrArg ((A i.val).op σ) (funext hra)
  · intro j
    exact congrArg ((A j.val.val).op σ) (funext fun k => hrc k j)
  · exact congrArg ((A i.val).op σ) (funext htb)
  · intro j
    exact congrArg ((A j.val.val).op σ) (funext fun k => htc k j)

/-- The row congruence, whose relation is exactly sharing a column. -/
def rowCongruence (A : ∀ x, Algebra S (D x)) (i : T.scope)
    (hT : T.Compatible A) (hs : T.Subdirect) (hi : T.RectangularAt i) :
    Congruence (A i.val) where
  r := T.sameColumn i
  iseqv := T.sameColumn_equivalence i hs hi
  compatible := T.sameColumn_compatible A hT i

@[simp] theorem rowCongruence_rel (A : ∀ x, Algebra S (D x)) (i : T.scope)
    (hT : T.Compatible A) (hs : T.Subdirect) (hi : T.RectangularAt i) (a b : D i.val) :
    T.rowCongruence A i hT hs hi a b ↔ T.sameColumn i a b := Iff.rfl

theorem exists_rowCongruence (A : ∀ x, Algebra S (D x)) (i : T.scope)
    (hT : T.Compatible A) (hs : T.Subdirect) (hi : T.RectangularAt i) :
    ∃ θ : Congruence (A i.val), ∀ a b, θ a b ↔ T.sameColumn i a b :=
  ⟨T.rowCongruence A i hT hs hi, T.rowCongruence_rel A i hT hs hi⟩

theorem holds_all_weakeningTables [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x))
    (a : ∀ x, D x) :
    (∀ Q ∈ T.weakeningTables A, Q.holds a) ↔
      (fun i : T.scope => a i.val) ∈ T.weakeningRows A := by
  classical
  unfold weakeningTables weakeningTablesSpec
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, weakeningRows, weakeningRowsSpec, Set.mem_ofPred_eq]
  constructor
  · intro h R hR
    exact ((Table.mk T.scope R).normalize_holds_iff a).mp (h _ ⟨R, hR, rfl⟩)
  · rintro h _ ⟨R, hR, rfl⟩
    exact ((Table.mk T.scope R).normalize_holds_iff a).mpr (h R hR)

theorem weakeningTable_properties [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x))
    {Q : Table D} (hQ : Q ∈ T.weakeningTables A) :
    Q.Compatible A ∧ ∀ i : Q.scope, ¬ Q.Dummy i := by
  classical
  unfold weakeningTables weakeningTablesSpec at hQ
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hQ
  have hs := (Finset.mem_filter.mp (Finset.mem_toList.mp hR)).2
  exact ⟨(Table.mk T.scope R).normalize_compatible A hs.2, (Table.mk T.scope R).normalize_no_dummy⟩

end Table

namespace TableInstance

abbrev solutions := @TableInstance.solutionsSpec
abbrev Solvable := @TableInstance.SolvableSpec
abbrev SubdirectSolutions := @TableInstance.SubdirectSolutionsSpec
abbrev solutionTable := @TableInstance.solutionTableSpec
abbrev solutionUnary := @TableInstance.solutionUnarySpec
abbrev solutionBinary := @TableInstance.solutionBinarySpec
abbrev cap := @TableInstance.capSpec
abbrev ArcConsistent := @TableInstance.ArcConsistentSpec
abbrev ArcConsistentCap := @TableInstance.ArcConsistentCapSpec
abbrev CycleConsistent := @TableInstance.CycleConsistentSpec
abbrev Linked := @TableInstance.LinkedSpec
abbrev Used := @TableInstance.UsedSpec
abbrev LinkedOnUsed := @TableInstance.LinkedOnUsedSpec
abbrev scopeGraph := @TableInstance.scopeGraphSpec
abbrev valueGraph := @TableInstance.valueGraphSpec
abbrev usedScopeGraph := @TableInstance.usedScopeGraphSpec
abbrev usedValueGraph := @TableInstance.usedValueGraphSpec
abbrev componentValueGraph := @TableInstance.componentValueGraphSpec
abbrev ArcConsistentOnComponent := @TableInstance.arcConsistentOnComponentSpec
abbrev ScopeConnected := @TableInstance.ScopeConnectedSpec
abbrev Irreducible := @TableInstance.IrreducibleSpec
abbrev Compatible := @TableInstance.CompatibleSpec
noncomputable abbrev replaceByWeakenings := @TableInstance.replaceByWeakeningsSpec

namespace Step
abbrev rel := @TableInstance.Step.relSpec
abbrev reverse := @TableInstance.Step.reverseSpec
end Step

namespace Walk
abbrev rel := @TableInstance.Walk.relSpec
abbrev length := @TableInstance.Walk.lengthSpec
abbrev append := @TableInstance.Walk.appendSpec
abbrev reverse := @TableInstance.Walk.reverseSpec
end Walk

namespace ProjectionInstance
abbrev toInstance := @TableInstance.ProjectionInstance.toInstanceSpec
abbrev AllUsed := @TableInstance.ProjectionInstance.AllUsedSpec
end ProjectionInstance

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
variable (I : TableInstance D)

theorem exists_explicit [∀ x, Finite (D x)] :
    ∃ tables : List (ExplicitTable D), explicitTableInstance tables = I := by
  cases I with
  | mk constraints =>
    suffices ∃ tables : List (ExplicitTable D), tables.map ExplicitTable.toTable = constraints by
      obtain ⟨tables, h⟩ := this
      exact ⟨tables, congrArg TableInstance.mk h⟩
    induction constraints with
    | nil => exact ⟨[], rfl⟩
    | cons T tail ih =>
      obtain ⟨E, hE⟩ := T.exists_explicit
      obtain ⟨tables, ht⟩ := ih
      exact ⟨E :: tables, congrArg₂ List.cons hE ht⟩

theorem mem_solutions_iff (a : I.Assignment) :
    a ∈ I.solutions ↔ ∀ T ∈ I.constraints, T.holds a := by
  constructor
  · intro h T hT
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact h i
  · intro h i
    exact h _ (List.mem_iff_get.mpr ⟨i, rfl⟩)

theorem cap_solutions_iff (U : ∀ x, Set (D x)) (a : (I.cap U).Assignment) :
    a ∈ (I.cap U).solutions ↔ (fun x => (a x).val) ∈ I.solutions := by
  rw [(I.cap U).mem_solutions_iff, I.mem_solutions_iff]
  change (∀ T ∈ I.constraints.map (fun T => T.cap U), T.holds a) ↔ _
  simp only [List.mem_map]
  exact ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, fun h _ ⟨T, hT, e⟩ => e ▸ h T hT⟩

theorem cap_solvable_iff (U : ∀ x, Set (D x)) :
    (I.cap U).Solvable ↔ ∃ a ∈ I.solutions, ∀ x, a x ∈ U x := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (I.cap_solutions_iff U a).mp ha, fun x => (a x).property⟩
  · rintro ⟨a, ha, hU⟩
    exact ⟨fun x => ⟨a x, hU x⟩, (I.cap_solutions_iff U _).mpr ha⟩

theorem subdirectSolutions_iff : I.SubdirectSolutions ↔ ∀ x, I.solutionUnary x = Set.univ := by
  change I.SubdirectSolutionsSpec ↔ ∀ x, I.solutionUnarySpec x = Set.univ
  simp only [SubdirectSolutionsSpec, Set.eq_univ_iff_forall, solutionUnarySpec, Set.mem_ofPred_eq]

theorem solutionTable_unary (p : Finset V) (i : p) :
    (I.solutionTable p).unary i = I.solutionUnary i.val := by
  ext a
  change (∃ r, (∃ t ∈ I.solutions, (fun j : p => t j.val) = r) ∧ r i = a) ↔ _
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ => ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ => ⟨_, ⟨t, ht, rfl⟩, h⟩⟩

theorem solutionTable_binary (p : Finset V) (i j : p) (a : D i.val) (b : D j.val) :
    (I.solutionTable p).binary i j a b ↔ I.solutionBinary i.val j.val a b := by
  change (∃ r, (∃ t ∈ I.solutions, (fun k : p => t k.val) = r) ∧ r i = a ∧ r j = b) ↔ _
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hi, hj⟩ => ⟨t, ht, hi, hj⟩,
    fun ⟨t, ht, hi, hj⟩ => ⟨_, ⟨t, ht, rfl⟩, hi, hj⟩⟩

theorem solutionTable_project {p q : Finset V} (h : p ⊆ q) :
    (I.solutionTable q).project p h = I.solutionTable p := by
  change Table.mk p {r | ∃ b ∈ (I.solutionTable q).rows, Table.restrictTuple h b = r} =
    Table.mk p {r | ∃ t ∈ I.solutions, (fun j : p => t j.val) = r}
  congr 1
  ext r
  change (∃ b, (∃ t ∈ I.solutions, (fun j : q => t j.val) = b) ∧
    Table.restrictTuple h b = r) ↔ ∃ t ∈ I.solutions, (fun j : p => t j.val) = r
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, e⟩ => ⟨t, ht, e⟩, fun ⟨t, ht, e⟩ => ⟨_, ⟨t, ht, rfl⟩, e⟩⟩

theorem ProjectionInstance.all_used_iff {I : TableInstance D} (J : I.ProjectionInstance) :
    J.AllUsed ↔ ∀ x : J.retained, J.toInstance.Used x := by
  constructor
  · intro h x
    obtain ⟨c, hc, hx⟩ := h x
    have ht : c.table ∈ J.toInstance.constraints := List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ht
    refine ⟨k, ?_⟩
    change x ∈ (J.toInstance.constraints.get k).scope
    rw [hk]
    exact hx
  · intro h x
    obtain ⟨k, hk⟩ := h x
    have ht : (J.toInstance.table k) ∈ J.occurrences.map ProjectedOccurrence.table :=
      List.mem_iff_get.mpr ⟨k, rfl⟩
    obtain ⟨c, hc, htable⟩ := List.mem_map.mp ht
    refine ⟨c, hc, ?_⟩
    change x ∈ c.table.scope
    rw [htable]
    exact hk

theorem ProjectionInstance.restrict_solution {I : TableInstance D}
    (J : I.ProjectionInstance) {a : I.Assignment} (ha : a ∈ I.solutions) :
    (fun x : J.retained => a x.val) ∈ J.toInstance.solutions := by
  rw [J.toInstance.mem_solutions_iff]
  intro T hT
  change T ∈ J.occurrences.map ProjectedOccurrence.table at hT
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hT
  exact ⟨fun i => a i.val, ha c.parent, fun _ => rfl⟩

theorem Step.rel_self {I : TableInstance D} {x : V} (e : I.Step x x)
    (h : (I.table e.index).Subdirect) (a b : D x) : e.rel a b ↔ a = b :=
  (I.table e.index).binary_self ⟨x, e.left⟩ a b h

@[simp] theorem Walk.rel_nil {I : TableInstance D} {x : V} (a b : D x) :
    (Walk.nil : I.Walk x x).rel a b ↔ a = b := Iff.rfl

@[simp] theorem Walk.rel_cons {I : TableInstance D} {x y z : V} (e : I.Step x y)
    (p : I.Walk y z) (a : D x) (c : D z) :
    (Walk.cons e p).rel a c ↔ ∃ b, e.rel a b ∧ p.rel b c := Iff.rfl

theorem Walk.rel_append {I : TableInstance D} {x y z : V} (p : I.Walk x y) (q : I.Walk y z)
    (a : D x) (c : D z) :
    (p.append q).rel a c ↔ ∃ b, p.rel a b ∧ q.rel b c := by
  induction p with
  | nil =>
    change q.rel a c ↔ ∃ b, a = b ∧ q.rel b c
    simp
  | cons e p ih =>
    change (∃ m, e.rel a m ∧ (p.append q).rel m c) ↔
      ∃ b, (∃ m, e.rel a m ∧ p.rel m b) ∧ q.rel b c
    constructor
    · rintro ⟨m, hm, ht⟩
      obtain ⟨b, hp, hq⟩ := (ih q m).mp ht
      exact ⟨b, ⟨m, hm, hp⟩, hq⟩
    · rintro ⟨b, ⟨m, hm, hp⟩, hq⟩
      exact ⟨m, hm, (ih q m).mpr ⟨b, hp, hq⟩⟩

theorem Walk.rel_reverse {I : TableInstance D} {x y : V} (p : I.Walk x y) (a : D x) (b : D y) :
    p.reverse.rel b a ↔ p.rel a b := by
  induction p with
  | nil => exact eq_comm
  | cons e p ih =>
    change (p.reverse.append (.cons e.reverse .nil)).rel b a ↔ _
    rw [Walk.rel_append]
    simp only [Walk.rel_cons, Walk.rel_nil, exists_eq_right]
    constructor
    · rintro ⟨m, hp, r, hr, hm, ha⟩
      exact ⟨m, ⟨r, hr, ha, hm⟩, (ih m b).mp hp⟩
    · rintro ⟨m, ⟨r, hr, ha, hm⟩, hp⟩
      exact ⟨m, (ih m b).mpr hp, r, hr, hm, ha⟩

private theorem Walk.reachable {I : TableInstance D} {x y : V}
    (p : I.Walk x y) (a : D x) (b : D y) (h : p.rel a b) :
    I.valueGraph.Reachable ⟨x, a⟩ ⟨y, b⟩ := by
  induction p with
  | nil =>
    change a = b at h
    subst b
    exact SimpleGraph.Reachable.rfl
  | @cons x y z e p ih =>
    obtain ⟨c, hc, hp⟩ := h
    have htail := ih c b hp
    by_cases he : x = y
    · subst y
      obtain ⟨r, _, ha, hc'⟩ := hc
      have hac : a = c := ha.symm.trans hc'
      simpa only [hac] using htail
    · exact (SimpleGraph.Adj.reachable (G := I.valueGraph)
        (u := ⟨x, a⟩) (v := ⟨y, c⟩) ⟨he, e, hc⟩).trans htail

private theorem walk_of_valueGraph_walk {a b : Σ x, D x} (p : I.valueGraph.Walk a b) :
    ∃ q : I.Walk a.1 b.1, q.rel a.2 b.2 := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | cons h _ ih =>
    obtain ⟨_, e, he⟩ := h
    obtain ⟨q, hq⟩ := ih
    exact ⟨Walk.cons e q, _, he, hq⟩

/-- Walk relations recover graph reachability, also across different variables. -/
theorem value_reachable_iff (x y : V) (a : D x) (b : D y) :
    I.valueGraph.Reachable ⟨x, a⟩ ⟨y, b⟩ ↔ ∃ p : I.Walk x y, p.rel a b :=
  ⟨fun ⟨p⟩ => I.walk_of_valueGraph_walk p, fun ⟨p, hp⟩ => p.reachable a b hp⟩

theorem linked_iff_value_reachable :
    I.Linked ↔ ∀ x (a b : D x), I.valueGraph.Reachable ⟨x, a⟩ ⟨x, b⟩ :=
  forall₂_congr fun x a => forall_congr' fun b => (I.value_reachable_iff x x a b).symm

private theorem value_propagates_walk {z x y : V} (p : I.scopeGraph.Walk x y)
    (h : I.ArcConsistentOnComponent z) (hx : I.scopeGraph.Reachable z x) (a : D x) :
    ∃ b : D y, I.valueGraph.Reachable ⟨x, a⟩ ⟨y, b⟩ := by
  induction p with
  | nil => exact ⟨a, SimpleGraph.Reachable.rfl⟩
  | @cons x y _ hadj _ ih =>
    have hy := hx.trans hadj.reachable
    obtain ⟨hne, ⟨e⟩⟩ := hadj
    have hs := h e.index ⟨x, e.left, hx⟩
    obtain ⟨r, hr, ha⟩ := (I.table e.index).subdirect_iff.mp hs ⟨x, e.left⟩ a
    obtain ⟨b, hb⟩ := ih hy (r ⟨y, e.right⟩)
    exact ⟨b, (SimpleGraph.Adj.reachable (G := I.valueGraph)
      (u := ⟨x, a⟩) (v := ⟨y, r ⟨y, e.right⟩⟩) ⟨hne, e, r, hr, ha, rfl⟩).trans hb⟩

theorem value_propagates {x y : V} (p : I.scopeGraph.Reachable x y)
    (h : I.ArcConsistent) (a : D x) : ∃ b : D y, I.valueGraph.Reachable ⟨x, a⟩ ⟨y, b⟩ :=
  p.elim fun q => I.value_propagates_walk q (z := x) (fun k _ => h k) SimpleGraph.Reachable.rfl a

theorem linked_on_component_iff (h : I.ArcConsistent) (z : V) :
    (∀ x, I.scopeGraph.Reachable z x → ∀ a b : D x, I.valueGraph.Reachable ⟨x, a⟩ ⟨x, b⟩) ↔
      ∀ x, I.scopeGraph.Reachable z x → ∀ y, I.scopeGraph.Reachable z y →
        ∀ (a : D x) (b : D y), I.valueGraph.Reachable ⟨x, a⟩ ⟨y, b⟩ := by
  constructor
  · intro hl x hx y hy a b
    obtain ⟨c, hc⟩ := I.value_propagates (hx.symm.trans hy) h a
    exact hc.trans (hl y hy c b)
  · intro hc x hx a b
    exact hc x hx x hx a b

/-- On a nonempty connected scope graph, subdirectness lets any value travel
along a scope path. Linkedness then gives exactly one component on values. -/
theorem linked_iff_valueGraph_connected [∀ x, Nonempty (D x)]
    (h : I.ArcConsistent) (hs : I.ScopeConnected) :
    I.Linked ↔ I.valueGraph.Connected := by
  change I.scopeGraph.Connected at hs
  rw [I.linked_iff_value_reachable]
  constructor
  · intro hl
    refine { preconnected := ?_, nonempty := ?_ }
    · rintro ⟨x, a⟩ ⟨y, b⟩
      obtain ⟨c, hc⟩ := I.value_propagates (hs x y) h a
      exact hc.trans (hl y c b)
    · obtain ⟨x⟩ := hs.nonempty
      obtain ⟨a⟩ := (inferInstance : Nonempty (D x))
      exact ⟨⟨x, a⟩⟩
  · intro hv x a b
    exact hv ⟨x, a⟩ ⟨x, b⟩

private theorem induced_reachable_iff {X : Type w} {G : SimpleGraph X} {P : Set X}
    (closed : ∀ ⦃x y⦄, G.Adj x y → x ∈ P → y ∈ P) (a b : P) :
    (G.induce P).Reachable a b ↔ G.Reachable a.val b.val := by
  constructor
  · exact fun h => h.map (SimpleGraph.Embedding.induce P).toHom
  · have lift : ∀ {x y}, G.Walk x y → ∀ (hx : x ∈ P) (hy : y ∈ P),
        (G.induce P).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y p
      induction p with
      | nil => exact fun _ _ => SimpleGraph.Reachable.rfl
      | @cons x y z he _ ih =>
        intro hx hz
        have hy := closed he hx
        exact (SimpleGraph.Adj.reachable (G := G.induce P)
          (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) he).trans (ih hy hz)
    exact fun ⟨p⟩ => lift p a.property b.property

/-- Linkedness on a scope component is equivalent to connectivity of its value graph
when the tables incident with that component are subdirect. -/
theorem linked_on_component_iff_connected_of_subdirect (z : V) [Nonempty (D z)]
    (h : I.ArcConsistentOnComponent z) :
    (∀ x, I.scopeGraph.Reachable z x → ∀ a b : D x, ∃ p : I.Walk x x, p.rel a b) ↔
      (I.componentValueGraph z).Connected := by
  have induced (a b : {a : Σ x, D x // I.scopeGraph.Reachable z a.1}) :
      (I.componentValueGraph z).Reachable a b ↔ I.valueGraph.Reachable a.val b.val := by
    apply induced_reachable_iff (G := I.valueGraph)
      (P := {a | I.scopeGraph.Reachable z a.1}) _ a b
    intro x y hxy hx
    obtain ⟨hne, e, _⟩ := hxy
    exact hx.trans (SimpleGraph.Adj.reachable (G := I.scopeGraph)
      (u := x.1) (v := y.1) ⟨hne, ⟨e⟩⟩)
  constructor
  · intro hl
    refine { preconnected := ?_, nonempty := ?_ }
    · rintro ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩
      obtain ⟨p⟩ := hx.symm.trans hy
      obtain ⟨c, hc⟩ := I.value_propagates_walk p h hx a
      exact (induced _ _).mpr <| hc.trans ((I.value_reachable_iff y y c b).mpr (hl y hy c b))
    · obtain ⟨a⟩ := (inferInstance : Nonempty (D z))
      exact ⟨⟨⟨z, a⟩, SimpleGraph.Reachable.rfl⟩⟩
  · intro hc x hx a b
    exact (I.value_reachable_iff x x a b).mp <|
      (induced _ _).mp (hc ⟨⟨x, a⟩, hx⟩ ⟨⟨x, b⟩, hx⟩)

theorem linked_on_component_iff_connected [∀ x, Nonempty (D x)]
    (h : I.ArcConsistent) (z : V) :
    (∀ x, I.scopeGraph.Reachable z x → ∀ a b : D x, ∃ p : I.Walk x x, p.rel a b) ↔
      (I.componentValueGraph z).Connected :=
  I.linked_on_component_iff_connected_of_subdirect z (fun k _ => h k)

theorem usedValue_reachable_iff (a b : {a : Σ x, D x // I.Used a.1}) :
    I.usedValueGraph.Reachable a b ↔ I.valueGraph.Reachable a.val b.val :=
  induced_reachable_iff (G := I.valueGraph) (P := {a | I.Used a.1})
    (fun {_ _} h _ => h.2.elim fun e _ => ⟨e.index, e.right⟩) a b

/-- On the used variables, connectedness of their scope graph and subdirectness
make linkedness equivalent to connectedness of their value graph. -/
theorem linkedOnUsed_iff_usedValueGraph_connected [∀ x, Nonempty (D x)]
    (h : I.ArcConsistent) (hs : I.usedScopeGraph.Connected) :
    I.LinkedOnUsed ↔ I.usedValueGraph.Connected := by
  constructor
  · intro hl
    refine { preconnected := ?_, nonempty := ?_ }
    · rintro ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩
      have hxy := (hs ⟨x, hx⟩ ⟨y, hy⟩).map
        (SimpleGraph.Embedding.induce {x | I.Used x}).toHom
      obtain ⟨c, hc⟩ := I.value_propagates hxy h a
      exact (I.usedValue_reachable_iff _ _).mpr <|
        hc.trans ((I.value_reachable_iff y y c b).mpr (hl y hy c b))
    · obtain ⟨⟨x, hx⟩⟩ := hs.nonempty
      obtain ⟨a⟩ := (inferInstance : Nonempty (D x))
      exact ⟨⟨⟨x, a⟩, hx⟩⟩
  · intro hv x hx a b
    exact (I.value_reachable_iff x x a b).mp <|
      (I.usedValue_reachable_iff _ _).mp (hv ⟨⟨x, a⟩, hx⟩ ⟨⟨x, b⟩, hx⟩)

theorem replaceByWeakenings_solutions_iff [∀ x, Finite (D x)]
    (A : ∀ x, Algebra S (D x)) (k : I.Index) (a : I.Assignment) :
    a ∈ (I.replaceByWeakenings A k).solutions ↔
      (∀ j : I.Index, j ≠ k → (I.table j).holds a) ∧
        (fun i : (I.table k).scope => a i.val) ∈ (I.table k).weakeningRows A := by
  rw [(I.replaceByWeakenings A k).mem_solutions_iff]
  change (∀ T ∈ I.constraints.eraseIdx k.val ++ (I.table k).weakeningTables A, T.holds a) ↔ _
  simp only [List.mem_append, or_imp, forall_and]
  rw [(I.table k).holds_all_weakeningTables A a]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h j hj
    apply h
    apply List.mem_eraseIdx_iff_getElem.mpr
    exact ⟨j.val, j.isLt, fun e => hj (Fin.ext e), rfl⟩
  · intro h T hT
    obtain ⟨j, hj, hne, e⟩ := List.mem_eraseIdx_iff_getElem.mp hT
    rw [← e]
    exact h ⟨j, hj⟩ (fun he => hne (congrArg Fin.val he))

/-- Failure before replacement and restoration afterwards force the selected
table to be critical. The admissible assignments can impose caps or other conditions. -/
theorem critical_of_failure_restoration [∀ x, Finite (D x)]
    (A : ∀ x, Algebra S (D x)) (k : I.Index) (P : Set I.Assignment)
    (hC : (I.table k).Compatible A)
    (h₀ : ¬ ∃ a ∈ P, a ∈ I.solutions)
    (h₁ : ∃ a ∈ P, a ∈ (I.replaceByWeakenings A k).solutions) :
    (I.table k).Critical A := by
  obtain ⟨a, ha, hsol⟩ := h₁
  obtain ⟨hother, hweak⟩ := (I.replaceByWeakenings_solutions_iff A k a).mp hsol
  have hn : (fun i : (I.table k).scope => a i.val) ∉ (I.table k).rows := by
    intro hk
    apply h₀
    refine ⟨a, ha, ?_⟩
    intro j
    by_cases he : j = k
    · subst j
      exact hk
    · exact hother j he
  refine ⟨hC, fun e => hn (e.symm ▸ Set.mem_univ _), fun e => hn (e.symm ▸ hweak)⟩

end TableInstance

namespace Instance

variable {L : Signature.{w}} (I : Instance L) (D : Template.{w, u} L)

/-- Convert the instance to distinct-variable tables using the diagonal pullback. -/
def toTableInstance : TableInstance (fun _ : Fin I.numVars => D.Carrier) :=
  WalksSpec.fixedTemplateInstance I D

def toAmbientTableInstance :
    AmbientTableInstance (fun _ : Fin I.numVars => D.Carrier) where
  toTableInstance := I.toTableInstance D
  finiteVariables := inferInstance
  finiteDomain := fun _ => inferInstance
  nonemptyDomain := fun _ => inferInstance

theorem toTableInstance_solutions_iff (a : I.Assignment D) :
    a ∈ (I.toTableInstance D).solutions ↔ I.Satisfies D a := by
  rw [(I.toTableInstance D).mem_solutions_iff]
  change (∀ T ∈ I.constraints.map (WalksSpec.fixedTemplateTable D), T.holds a) ↔ _
  simp only [List.mem_map]
  exact ⟨fun h c hc => h _ ⟨c, hc, rfl⟩, fun h _ ⟨c, hc, e⟩ => e ▸ h c hc⟩

end Instance

abbrev domainAlgebras {V : Type v} {D : V → Type u} {n : Nat}
    (f : DomainOperations D n) : ∀ x, Algebra (oneOperationSignature n) (D x) :=
  fun x => oneOperationAlgebra (f x)

abbrev SpecialWNUFamily {V : Type v} {D : V → Type u} {n : Nat}
    (f : DomainOperations D n) : Prop :=
  2 ≤ n ∧ ∀ x, IsSpecialWNU (f x)

end TopicsUA.CSP
