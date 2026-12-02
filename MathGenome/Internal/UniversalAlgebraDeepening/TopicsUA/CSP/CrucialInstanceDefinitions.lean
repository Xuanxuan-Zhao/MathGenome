import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover

/-! Restrictions and walks use `TableInstance.cap`, `solutionBinary`,
`ArcConsistentCap`, `CycleConsistent` and `Linked` from DB04. Tree covers
use the original BL04 graph with every listed copy as a vertex. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w

abbrev StrongCaps : CrucialInstanceSpec.strongCapsType.{s, u, v} :=
  @CrucialInstanceSpec.strongCaps.{s, u, v}
abbrev FixesOldLabels : CrucialInstanceSpec.fixesOldLabelsType.{v, w} :=
  @CrucialInstanceSpec.fixesOldLabels.{v, w}
abbrev IsLabelledExpandedCover : CrucialInstanceSpec.labelledExpandedCoverType.{s, u, v, w} :=
  @CrucialInstanceSpec.labelledExpandedCover.{s, u, v, w}

theorem IsLabelledExpandedCover.isAlgebraExpandedCover
    {V : Type v} {D : V → Type u} {W : Type w} {S : UniversalAlgebra.Signature.{s}}
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    {oldLabel : W → Option V} {A : ∀ x, Algebra S (D x)}
    {B : ∀ x, Algebra S (D (parent x))}
    (h : IsLabelledExpandedCover I parent J oldLabel A B) :
    IsAlgebraExpandedCover I parent J A B := by
  refine ⟨h.1, fun k => ?_⟩
  exact (h.2.2 k).imp And.right id

namespace Table

abbrev RectangularAcross : CrucialInstanceSpec.rectangularAcrossType.{u, v} :=
  @CrucialInstanceSpec.rectangularAcross.{u, v}
abbrev Rectangular : CrucialInstanceSpec.rectangularType.{u, v} :=
  @CrucialInstanceSpec.rectangular.{u, v}
abbrev IsRowCongruence : CrucialInstanceSpec.isRowCongruenceType.{s, u, v} :=
  @CrucialInstanceSpec.isRowCongruence.{s, u, v}
abbrev LinearType : CrucialInstanceSpec.tableLinearTypeType.{s, u, v} :=
  @CrucialInstanceSpec.tableLinearType.{s, u, v}

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}

theorem Rectangular.rectangularAt {T : Table D} (hT : T.Rectangular) (i : T.scope) :
    T.RectangularAt i := by
  classical
  intro a b hab
  obtain ⟨c, ⟨r, hr, hra, hrc⟩, ⟨t, ht, htb, htc⟩⟩ := hab
  have transport {a b : D i.val} {r t : ScopeTuple D T.scope}
      (hr : r ∈ T.rows) (ht : t ∈ T.rows) (hra : r i = a) (htb : t i = b)
      (hcol : ∀ j : {j : T.scope // j ≠ i}, r j.val = t j.val) :
      T.row i a ⊆ T.row i b := by
    intro c' hc'
    obtain ⟨p, hp, hpa, hpc⟩ := hc'
    let q : ScopeTuple D T.scope := fun j => if j = i then t j else p j
    refine ⟨q, ?_, by simp [q, htb], fun j => by simpa [q, j.property] using hpc j⟩
    apply hT {i.val} (Finset.singleton_subset_iff.mpr i.property) r p t q hr hp ht
    · intro j hj
      have e : j = i := Subtype.ext (Finset.mem_singleton.mp hj)
      subst j
      exact ⟨hra.trans hpa.symm, by simp [q]⟩
    · intro j hj
      have hji : j ≠ i := fun e => hj (by simp [e])
      exact ⟨hcol ⟨j, hji⟩, by simp [q, hji]⟩
  exact Set.Subset.antisymm
    (transport hr ht hra htb (fun j => (hrc j).trans (htc j).symm))
    (transport ht hr htb hra (fun j => (htc j).trans (hrc j).symm))

theorem isRowCongruence_rowCongruence {T : Table D} (A : ∀ x, Algebra S (D x))
    (i : T.scope) (hc : T.Compatible A) (hs : T.Subdirect) (hr : T.RectangularAt i) :
    T.IsRowCongruence A i (T.rowCongruence A i hc hs hr) :=
  T.rowCongruence_rel A i hc hs hr

theorem existsUnique_rowCongruence (T : Table D) (A : ∀ x, Algebra S (D x))
    (i : T.scope) (hc : T.Compatible A) (hs : T.Subdirect) (hr : T.RectangularAt i) :
    ∃ θ, ∀ σ : Congruence (A i.val), T.IsRowCongruence A i σ ↔ σ = θ := by
  refine ⟨T.rowCongruence A i hc hs hr, fun σ => ⟨?_, ?_⟩⟩
  · intro h
    exact Congruence.ext fun a b => (h a b).trans (T.rowCongruence_rel A i hc hs hr a b).symm
  · rintro rfl
    exact isRowCongruence_rowCongruence A i hc hs hr

end Table

namespace TableInstance

abbrev scopeIncidenceGraph : CrucialInstanceSpec.scopeIncidenceType.{u, v} :=
  @CrucialInstanceSpec.scopeIncidence.{u, v}
abbrev IncidenceConnected : CrucialInstanceSpec.incidenceConnectedType.{u, v} :=
  @CrucialInstanceSpec.incidenceConnected.{u, v}
abbrev IncidenceIrreducible : CrucialInstanceSpec.incidenceIrreducibleType.{u, v} :=
  @CrucialInstanceSpec.incidenceIrreducible.{u, v}
abbrev SupportedIncidenceIrreducible :
    CrucialInstanceSpec.supportedIncidenceIrreducibleType.{u, v} :=
  @CrucialInstanceSpec.supportedIncidenceIrreducible.{u, v}
abbrev CrucialTable : CrucialInstanceSpec.crucialTableType.{s, u, v} :=
  @CrucialInstanceSpec.crucialTable.{s, u, v}
abbrev Crucial : CrucialInstanceSpec.crucialType.{s, u, v} :=
  @CrucialInstanceSpec.crucial.{s, u, v}
abbrev ReflexiveBridgeAt : CrucialInstanceSpec.reflexiveBridgeAtType.{s, u, v} :=
  @CrucialInstanceSpec.reflexiveBridgeAt.{s, u, v}
abbrev bridgeGraph : CrucialInstanceSpec.bridgeGraphType.{s, u, v} :=
  @CrucialInstanceSpec.bridgeGraph.{s, u, v}
abbrev BridgeConnected : CrucialInstanceSpec.bridgeConnectedType.{s, u, v} :=
  @CrucialInstanceSpec.bridgeConnected.{s, u, v}
abbrev LinearType : CrucialInstanceSpec.linearTypeType.{s, u, v} :=
  @CrucialInstanceSpec.linearType.{s, u, v}
abbrev omitNullary : CrucialInstanceSpec.omitNullaryType.{u, v} :=
  @CrucialInstanceSpec.omitNullary.{u, v}

variable {V : Type v} {D : V → Type u}
variable (I : TableInstance D)

private theorem map_reachable {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (f : X → Y) (hf : ∀ x y, G.Adj x y → H.Reachable (f x) (f y))
    {x y : X} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons e _ ih => exact (hf _ _ e).trans ih

private theorem table_adj {x y : V} (e : I.Step x y) (hne : x ≠ y) :
    I.scopeGraph.Adj x y := ⟨hne, ⟨e⟩⟩

private theorem incidence_left_right (x : {x // I.Used x}) (k : I.Index)
    (hx : x.val ∈ (I.table k).scope) :
    I.scopeIncidenceGraph.Reachable (.inl x) (.inr k) :=
  SimpleGraph.Adj.reachable (G := I.scopeIncidenceGraph) (u := .inl x) (v := .inr k) hx

theorem incidenceConnected_iff_usedScopeGraph_connected
    (hsc : ∀ k : I.Index, (I.table k).scope.Nonempty) :
    I.IncidenceConnected ↔ I.usedScopeGraph.Connected := by
  classical
  let root (k : I.Index) : {x // I.Used x} :=
    ⟨(hsc k).choose, k, (hsc k).choose_spec⟩
  let vertex : {x // I.Used x} ⊕ I.Index → {x // I.Used x} := Sum.elim id root
  have incident (x : {x // I.Used x}) (k : I.Index)
      (hx : x.val ∈ (I.table k).scope) : I.usedScopeGraph.Reachable x (root k) := by
    by_cases he : x.val = (root k).val
    · rw [Subtype.ext he]
    · apply SimpleGraph.Adj.reachable
      exact I.table_adj ⟨k, hx, (hsc k).choose_spec⟩ he
  have chooseVertex {a b} (h : I.scopeIncidenceGraph.Adj a b) :
      I.usedScopeGraph.Reachable (vertex a) (vertex b) := by
    cases a with
    | inl x =>
      cases b with
      | inl y => exact False.elim h
      | inr k => exact incident x k h
    | inr k =>
      cases b with
      | inl x => exact (incident x k h).symm
      | inr l => exact False.elim h
  constructor
  · intro h
    change I.scopeIncidenceGraph.Connected at h
    exact { preconnected := fun x y => map_reachable vertex (fun _ _ he => chooseVertex he) (h (.inl x) (.inl y))
            nonempty := h.nonempty.map vertex }
  · intro h
    have lift {x y : {x // I.Used x}} (he : I.usedScopeGraph.Adj x y) :
        I.scopeIncidenceGraph.Reachable (.inl x) (.inl y) := by
      obtain ⟨_, ⟨e⟩⟩ := (show I.scopeGraph.Adj x.val y.val from he)
      exact (I.incidence_left_right x e.index e.left).trans
        (I.incidence_left_right y e.index e.right).symm
    have near (a : {x // I.Used x} ⊕ I.Index) :
        I.scopeIncidenceGraph.Reachable (.inl (vertex a)) a := by
      cases a with
      | inl x => exact SimpleGraph.Reachable.rfl
      | inr k => exact I.incidence_left_right (root k) k (hsc k).choose_spec
    change I.scopeIncidenceGraph.Connected
    exact { preconnected := fun a b => (near a).symm.trans
              ((map_reachable Sum.inl (fun _ _ he => lift he) (h (vertex a) (vertex b))).trans (near b))
            nonempty := h.nonempty.map Sum.inl }

theorem nonempty_scope_of_incidenceConnected (h : I.IncidenceConnected) (hu : ∃ x, I.Used x)
    (k : I.Index) : (I.table k).scope.Nonempty := by
  obtain ⟨x, hx⟩ := hu
  change I.scopeIncidenceGraph.Connected at h
  by_contra hn
  have empty : (I.table k).scope = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hzero : I.scopeIncidenceGraph.neighborSet (.inr k) = ∅ := by
    ext a
    cases a <;> simp [scopeIncidenceGraph, CrucialInstanceSpec.scopeIncidence, empty,
      SimpleGraph.neighborSet]
  exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty
    (show (Sum.inr k : {x // I.Used x} ⊕ I.Index) ≠ Sum.inl ⟨x, hx⟩ from Sum.inr_ne_inl) hzero (h (.inr k) (.inl ⟨x, hx⟩))

private theorem table_mem (k : I.Index) : I.table k ∈ I.constraints :=
  List.mem_iff_get.mpr ⟨k, rfl⟩

private theorem table_index {T : Table D} (ht : T ∈ I.constraints) :
    ∃ k : I.Index, I.table k = T :=
  List.mem_iff_get.mp ht

private theorem holds_of_nullary {T : Table D} (hs : T.scope = ∅) (h : T.rows.Nonempty)
    (a : I.Assignment) : T.holds a := by
  obtain ⟨r, hr⟩ := h
  change (fun i : T.scope => a i.val) ∈ T.rows
  have he : (fun i : T.scope => a i.val) = r := by
    funext i
    exact (by simpa [hs] using i.property : False).elim
  rwa [he]

private theorem mem_omitNullary {T : Table D} :
    T ∈ I.omitNullary.constraints ↔ T ∈ I.constraints ∧ T.scope.Nonempty := by
  change T ∈ I.constraints.filter (fun T => decide T.scope.Nonempty) ↔ _
  simp

theorem omitNullary_solutions
    (h : ∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty) :
    I.omitNullary.solutions = I.solutions := by
  ext a
  simp only [mem_solutions_iff, mem_omitNullary]
  constructor
  · intro hsol T ht
    by_cases hs : T.scope.Nonempty
    · exact hsol T ⟨ht, hs⟩
    · obtain ⟨k, rfl⟩ := I.table_index ht
      have he := Finset.not_nonempty_iff_eq_empty.mp hs
      exact I.holds_of_nullary he (h k he) a
  · exact fun hsol T ht => hsol T ht.1

private theorem step_of_table_eq {J : TableInstance D} {x y : V}
    (e : I.Step x y) {l : J.Index} (h : J.table l = I.table e.index) :
    ∃ f : J.Step x y, ∀ a b, f.rel a b ↔ e.rel a b := by
  let f : J.Step x y := ⟨l, h ▸ e.left, h ▸ e.right⟩
  refine ⟨f, fun a b => ?_⟩
  have transport {T Q : Table D} (h : T = Q) (hx : x ∈ Q.scope) (hy : y ∈ Q.scope) :
      T.binary ⟨x, h ▸ hx⟩ ⟨y, h ▸ hy⟩ a b ↔ Q.binary ⟨x, hx⟩ ⟨y, hy⟩ a b := by
    cases h
    rfl
  exact transport h e.left e.right

private theorem step_omitNullary {x y : V} (e : I.Step x y) :
    ∃ f : I.omitNullary.Step x y, ∀ a b, f.rel a b ↔ e.rel a b := by
  have ht := (I.mem_omitNullary).mpr ⟨I.table_mem e.index, x, e.left⟩
  obtain ⟨l, hl⟩ := I.omitNullary.table_index ht
  exact I.step_of_table_eq e hl

private theorem step_of_omitNullary {x y : V} (e : I.omitNullary.Step x y) :
    ∃ f : I.Step x y, ∀ a b, f.rel a b ↔ e.rel a b := by
  obtain ⟨l, hl⟩ := I.table_index ((I.mem_omitNullary).mp (I.omitNullary.table_mem e.index)).1
  exact I.omitNullary.step_of_table_eq e hl

theorem omitNullary_scopeGraph : I.omitNullary.scopeGraph = I.scopeGraph := by
  ext x y
  constructor
  · rintro ⟨hne, ⟨e⟩⟩
    obtain ⟨f, _⟩ := I.step_of_omitNullary e
    exact ⟨hne, ⟨f⟩⟩
  · rintro ⟨hne, ⟨e⟩⟩
    obtain ⟨f, _⟩ := I.step_omitNullary e
    exact ⟨hne, ⟨f⟩⟩

theorem omitNullary_valueGraph : I.omitNullary.valueGraph = I.valueGraph := by
  ext a b
  constructor
  · rintro ⟨hne, e, hab⟩
    obtain ⟨f, hf⟩ := I.step_of_omitNullary e
    exact ⟨hne, f, (hf _ _).mpr hab⟩
  · rintro ⟨hne, e, hab⟩
    obtain ⟨f, hf⟩ := I.step_omitNullary e
    exact ⟨hne, f, (hf _ _).mpr hab⟩

theorem omitNullary_graphs : I.omitNullary.scopeGraph = I.scopeGraph ∧
    I.omitNullary.valueGraph = I.valueGraph :=
  ⟨I.omitNullary_scopeGraph, I.omitNullary_valueGraph⟩

private theorem omitNullary_used (x : V) : I.omitNullary.Used x ↔ I.Used x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := I.table_index ((I.mem_omitNullary).mp (I.omitNullary.table_mem k)).1
    exact ⟨l, hl.symm ▸ hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := I.omitNullary.table_index
      ((I.mem_omitNullary).mpr ⟨I.table_mem k, x, hk⟩)
    exact ⟨l, hl.symm ▸ hk⟩

theorem subdirectSolutions_iff_on_used (hu : ∃ x, I.Used x) (hne : ∀ x, Nonempty (D x)) :
    I.SubdirectSolutions ↔ ∀ x, I.Used x → ∀ b : D x, ∃ a ∈ I.solutions, a x = b := by
  classical
  constructor
  · exact fun h x _ b => h x b
  · intro h x b
    by_cases hx : I.Used x
    · exact h x hx b
    · obtain ⟨y, hy⟩ := hu
      obtain ⟨a, ha, _⟩ := h y hy (hne y).some
      refine ⟨Function.update a x b, ?_, Function.update_self x b a⟩
      intro k
      have he : (fun i : (I.table k).scope => Function.update a x b i.val) =
          (fun i : (I.table k).scope => a i.val) := by
        funext i
        exact Function.update_of_ne (fun (e : i.val = x) => hx ⟨k, e ▸ i.property⟩) b a
      change (fun i : (I.table k).scope => Function.update a x b i.val) ∈ (I.table k).rows
      rw [he]
      exact ha k

theorem ProjectionInstance.allUsed_iff_retained_support {I : TableInstance D}
    (P : I.ProjectionInstance) :
    P.AllUsed ↔ ∀ x, x ∈ P.retained ↔ ∃ c ∈ P.occurrences, ∃ i : c.scope, i.val.val = x := by
  have contains (x : V) :
      (∃ c ∈ P.occurrences, ∃ i : c.scope, i.val.val = x) → x ∈ P.retained := by
    rintro ⟨c, _, i, rfl⟩
    exact i.val.property
  constructor
  · intro h x
    refine ⟨fun hx => ?_, contains x⟩
    obtain ⟨c, hc, hi⟩ := h ⟨x, hx⟩
    exact ⟨c, hc, ⟨⟨x, hx⟩, hi⟩, rfl⟩
  · intro h x
    obtain ⟨c, hc, i, hi⟩ := (h x.val).mp x.property
    exact ⟨c, hc, Subtype.ext hi ▸ i.property⟩

theorem subdirectSolutions_of_no_used (hne : ∀ x, Nonempty (D x)) (hu : ∀ x, ¬ I.Used x)
    (hn : ∀ k : I.Index, (I.table k).rows.Nonempty) : I.SubdirectSolutions := by
  classical
  intro x b
  let a : I.Assignment := Function.update (fun y : V => (hne y).some) x b
  refine ⟨a, ?_, by simp [a]⟩
  intro k
  have hs : (I.table k).scope = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun ⟨y, hy⟩ => hu y ⟨k, hy⟩)
  exact I.holds_of_nullary hs (hn k) a

theorem rows_nonempty_of_arcConsistent (hne : ∀ x, Nonempty (D x)) (hc : I.ArcConsistent)
    (hnull : ∀ k : I.Index, (I.table k).scope = ∅ → (I.table k).rows.Nonempty)
    (k : I.Index) : (I.table k).rows.Nonempty := by
  by_cases hs : (I.table k).scope.Nonempty
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨r, hr, _⟩ := (I.table k).subdirect_iff.mp (hc k) ⟨x, hx⟩ (hne x).some
    exact ⟨r, hr⟩
  · exact hnull k (Finset.not_nonempty_iff_eq_empty.mp hs)

private theorem scopeConnected_iff_used (ha : ∀ x, I.Used x) :
    I.ScopeConnected ↔ I.usedScopeGraph.Connected := by
  have lift {x y : V} (h : I.scopeGraph.Adj x y) :
      I.usedScopeGraph.Adj ⟨x, ha x⟩ ⟨y, ha y⟩ := h
  change I.scopeGraph.Connected ↔ I.usedScopeGraph.Connected
  constructor
  · intro h
    exact { preconnected := fun x y => map_reachable (H := I.usedScopeGraph) (fun z : V => ⟨z, ha z⟩)
              (fun _ _ he => (lift he).reachable) (h x.val y.val)
            nonempty := h.nonempty.map (fun z => ⟨z, ha z⟩) }
  · intro h
    exact { preconnected := fun x y => (h ⟨x, ha x⟩ ⟨y, ha y⟩).map
              (SimpleGraph.Embedding.induce {z | I.Used z}).toHom
            nonempty := h.nonempty.map Subtype.val }

private theorem all_used_of_scopeConnected (h : I.ScopeConnected) (hu : ∃ x, I.Used x) :
    ∀ x, I.Used x := by
  classical
  change I.scopeGraph.Connected at h
  obtain ⟨y, hy⟩ := hu
  intro x
  by_contra hx
  have e : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hzero : I.scopeGraph.neighborSet x = ∅ := by
    ext z
    constructor
    · rintro ⟨_, ⟨p⟩⟩
      exact False.elim (hx ⟨p.index, p.left⟩)
    · simp
  exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty e hzero (h x y)

private def nonNullaryProjection (P : I.ProjectionInstance) : I.ProjectionInstance :=
  ⟨P.retained, P.occurrences.filter (fun c => decide c.scope.Nonempty)⟩

private theorem nonNullaryProjection_toInstance (P : I.ProjectionInstance) :
    (I.nonNullaryProjection P).toInstance = P.toInstance.omitNullary := by
  change TableInstance.mk ((P.occurrences.filter _).map ProjectedOccurrence.table) =
    TableInstance.mk ((P.occurrences.map ProjectedOccurrence.table).filter _)
  rw [List.filter_map]
  rfl

private theorem projection_rows_nonempty (P : I.ProjectionInstance)
    (hn : ∀ k : I.Index, (I.table k).rows.Nonempty) :
    ∀ k : P.toInstance.Index, (P.toInstance.table k).rows.Nonempty := by
  intro k
  have ht := P.toInstance.table_mem k
  change P.toInstance.table k ∈ P.occurrences.map ProjectedOccurrence.table at ht
  obtain ⟨c, _, he⟩ := List.mem_map.mp ht
  obtain ⟨r, hr⟩ := hn c.parent
  rw [← he]
  exact ⟨fun i => r ⟨i.val.val, c.included i⟩, r, hr, fun _ => rfl⟩

theorem IncidenceIrreducible.supported {I : TableInstance D} (h : I.IncidenceIrreducible) :
    I.SupportedIncidenceIrreducible := by
  intro P hall hconn hlink
  exact h P hconn (fun hl => hlink (fun x _ => hl x))

theorem supportedIncidenceIrreducible_iff_irreducible (hne : ∀ x, Nonempty (D x))
    (hn : ∀ k : I.Index, (I.table k).rows.Nonempty) :
    I.SupportedIncidenceIrreducible ↔ I.Irreducible := by
  classical
  constructor
  · intro hi P hconn hlink
    let Q := P.toInstance
    have hrows := I.projection_rows_nonempty P hn
    by_cases hu : ∃ x, Q.Used x
    · have hall := Q.all_used_of_scopeConnected hconn hu
      have hall' : ∀ x, Q.omitNullary.Used x := fun x => (Q.omitNullary_used x).mpr (hall x)
      have hns : ∀ k : Q.omitNullary.Index, (Q.omitNullary.table k).scope.Nonempty :=
        fun k => (Q.mem_omitNullary.mp (Q.omitNullary.table_mem k)).2
      have hconn' : Q.omitNullary.ScopeConnected := by
        change Q.omitNullary.scopeGraph.Connected
        rw [Q.omitNullary_scopeGraph]
        exact hconn
      have hinc : Q.omitNullary.IncidenceConnected :=
        (Q.omitNullary.incidenceConnected_iff_usedScopeGraph_connected hns).mpr
          ((Q.omitNullary.scopeConnected_iff_used hall').mp hconn')
      have hnot : ¬ Q.omitNullary.LinkedOnUsed := by
        intro h
        apply hlink
        apply (Q.linked_iff_value_reachable).mpr
        have hv := (Q.omitNullary.linked_iff_value_reachable).mp (fun x => h x (hall' x))
        simpa only [Q.omitNullary_valueGraph] using hv
      have he := I.nonNullaryProjection_toInstance P
      have hp : (I.nonNullaryProjection P).AllUsed :=
        ((I.nonNullaryProjection P).all_used_iff).mpr (he.symm ▸ hall')
      have hsd : Q.omitNullary.SubdirectSolutions := by
        change P.toInstance.omitNullary.SubdirectSolutions
        rw [← he]
        apply hi (I.nonNullaryProjection P) hp
        · change (I.nonNullaryProjection P).toInstance.IncidenceConnected
          rwa [he]
        · change ¬ (I.nonNullaryProjection P).toInstance.LinkedOnUsed
          rwa [he]
      change ∀ x b, ∃ a ∈ Q.solutions, a x = b
      rw [← Q.omitNullary_solutions (fun k _ => hrows k)]
      exact hsd
    · exact Q.subdirectSolutions_of_no_used (fun x => hne x.val) (fun x hx => hu ⟨x, hx⟩) hrows
  · intro hi P hall hinc hlink
    let Q := P.toInstance
    have hall' := P.all_used_iff.mp hall
    have hu : ∃ x, Q.Used x := by
      by_contra h
      exact hlink (fun x hx => False.elim (h ⟨x, hx⟩))
    have hns := Q.nonempty_scope_of_incidenceConnected hinc hu
    refine hi P ((Q.scopeConnected_iff_used hall').mpr
      ((Q.incidenceConnected_iff_usedScopeGraph_connected hns).mp hinc)) ?_
    exact fun hl => hlink (fun x _ => hl x)

theorem expandedCover_preserves_supported_incidence_consistency {W : Type w}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x)))
    (h : IsExpandedCover I.toTableInstance parent J.toTableInstance)
    (hc : I.toTableInstance.CycleConsistent) (hi : I.toTableInstance.SupportedIncidenceIrreducible)
    (hn : ∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) :
    J.toTableInstance.CycleConsistent ∧ J.toTableInstance.SupportedIncidenceIrreducible := by
  classical
  have hJ : ∀ k : J.toTableInstance.Index, (J.toTableInstance.table k).rows.Nonempty := by
    intro k
    rcases h k with ⟨_, l, hp, hrows⟩ | ⟨_, hdiag⟩
    · obtain ⟨r, hr⟩ := hn l
      exact ⟨_, hrows r hr⟩
    · let a (x : V) := (I.nonemptyDomain x).some
      exact ⟨_, hdiag a⟩
  obtain ⟨hc', hi'⟩ := expandedCover_preserves_consistency I parent J h hc
    ((I.toTableInstance.supportedIncidenceIrreducible_iff_irreducible I.nonemptyDomain hn).mp hi)
  exact ⟨hc', (J.toTableInstance.supportedIncidenceIrreducible_iff_irreducible
    J.nonemptyDomain hJ).mpr hi'⟩

theorem labelledExpandedCover_preserves_supported_incidence_consistency {W : Type w}
    {S : UniversalAlgebra.Signature.{s}}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x))) (oldLabel : W → Option V)
    (A : ∀ x, Algebra S (D x)) (B : ∀ x, Algebra S (D (parent x)))
    (h : IsLabelledExpandedCover I.toTableInstance parent J.toTableInstance oldLabel A B)
    (hc : I.toTableInstance.CycleConsistent) (hi : I.toTableInstance.SupportedIncidenceIrreducible)
    (hn : ∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) :
    J.toTableInstance.CycleConsistent ∧ J.toTableInstance.SupportedIncidenceIrreducible :=
  expandedCover_preserves_supported_incidence_consistency I parent J
    h.isAlgebraExpandedCover.2 hc hi hn

theorem treeCover_preserves_supported_incidence_consistency {W : Type w}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x)))
    (h : IsTreeCover I.toTableInstance parent J.toTableInstance)
    (hc : I.toTableInstance.CycleConsistent) (hi : I.toTableInstance.SupportedIncidenceIrreducible)
    (hn : ∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) :
    J.toTableInstance.CycleConsistent ∧ J.toTableInstance.SupportedIncidenceIrreducible :=
  expandedCover_preserves_supported_incidence_consistency I parent J
    (treeCover_isExpandedCover h) hc hi hn

theorem weakening_preserves_supported_incidence_consistency (I J : AmbientTableInstance D)
    (h : ∀ k : J.toTableInstance.Index, ∃ l : I.toTableInstance.Index,
      ∃ h : (J.toTableInstance.table k).scope ⊆ (I.toTableInstance.table l).scope,
        ∀ r ∈ (I.toTableInstance.table l).rows,
          Table.restrictTuple h r ∈ (J.toTableInstance.table k).rows)
    (hc : I.toTableInstance.CycleConsistent) (hi : I.toTableInstance.SupportedIncidenceIrreducible)
    (hn : ∀ k : I.toTableInstance.Index, (I.toTableInstance.table k).rows.Nonempty) :
    J.toTableInstance.CycleConsistent ∧ J.toTableInstance.SupportedIncidenceIrreducible := by
  apply expandedCover_preserves_supported_incidence_consistency I id J _ hc hi hn
  intro k
  obtain ⟨l, hs, hr⟩ := h k
  exact Or.inl ⟨Subtype.val_injective, l, fun i => hs i.property, hr⟩

end TableInstance
end TopicsUA.CSP
