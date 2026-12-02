import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityClassMachine
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityScopeMachine
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityElimination

namespace TopicsUA.CSP.EqualityElimination

open Relation
open EqualityEliminationSpec (labels representatives)

universe u v

abbrev classOf := @EqualityEliminationSpec.classOf
abbrev eliminate := @EqualityEliminationSpec.eliminate
abbrev encode := @EqualityEliminationSpec.encode

private theorem labels_eq_iff {n : Nat} (es : List (Fin n × Fin n)) (x y : Fin n) :
    labels es x = labels es y ↔ EqvGen (fun a b => (a, b) ∈ es) x y := by
  induction es using List.reverseRecOn generalizing x y with
  | nil =>
    change x = y ↔ EqvGen (fun a b : Fin n => (a, b) ∈ ([] : List (Fin n × Fin n))) x y
    exact ⟨fun h => h ▸ .refl _, fun h => by
      induction h with
      | rel _ _ h => simp at h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂⟩
  | append_singleton es p ih =>
    let f := labels es
    let g : Fin n → Fin n := fun i => if f i = f p.2 then f p.1 else f i
    simp only [labels, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change g x = g y ↔ EqvGen (fun a b => (a, b) ∈ es ++ [p]) x y
    have old (a b) (h : f a = f b) :
        EqvGen (fun a b => (a, b) ∈ es ++ [p]) a b :=
      EqvGen.mono (fun _ _ h => List.mem_append_left _ h) _ _ ((ih _ _).mp h)
    have edge : EqvGen (fun a b => (a, b) ∈ es ++ [p]) p.1 p.2 :=
      .rel _ _ (List.mem_append_right _ (by simp))
    have merged (a b) (ha : f a = f p.2) (hb : f b = f p.1) :
        EqvGen (fun a b => (a, b) ∈ es ++ [p]) a b :=
      (old _ _ ha).trans _ _ _ (edge.symm _ _ |>.trans _ _ _ (old _ _ hb.symm))
    constructor
    · intro h
      by_cases hx : f x = f p.2 <;> by_cases hy : f y = f p.2
      · exact old _ _ (hx.trans hy.symm)
      · exact merged _ _ hx (by simpa only [g, ite_eq_left hx, ite_eq_right hy] using h.symm)
      · exact (merged _ _ hy (by simpa only [g, ite_eq_left hy, ite_eq_right hx] using h)).symm _ _
      · exact old _ _ (by simpa only [g, ite_eq_right hx, ite_eq_right hy] using h)
    · intro h
      induction h with
      | rel a b h =>
        rcases List.mem_append.mp h with h | h
        · have hab : f a = f b := (ih a b).2 (.rel _ _ h)
          simp only [g, hab]
        · have h : (a, b) = p := List.mem_singleton.mp h
          have ha : a = p.1 := congrArg Prod.fst h
          have hb : b = p.2 := congrArg Prod.snd h
          simp only [ha, hb, g, ite_eq_left rfl, ite_self]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem classOf_surjective : EqualityEliminationSpec.ClassOfSurjective.{u} := by
  intro L I j
  let l := representatives I
  have h : l[j.val] ∈ l := List.getElem_mem _
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_dedup.mp h)
  refine ⟨i, Fin.ext ?_⟩
  change l.idxOf (labels I.equalities i) = j.val
  rw [hi]
  exact (List.nodup_dedup _).idxOf_getElem j.val j.isLt

theorem classOf_eq_iff : EqualityEliminationSpec.ClassOfEqIff.{u} := by
  intro L I x y
  rw [← labels_eq_iff]
  exact Fin.val_inj.symm.trans <| List.idxOf_inj <|
    List.mem_dedup.mpr <| List.mem_ofFn.mpr ⟨x, rfl⟩

theorem satisfies_pullback : EqualityEliminationSpec.SatisfiesPullback.{u, v} := by
  intro L I D a
  constructor
  · intro h c hc
    exact h _ (List.mem_map_of_mem hc)
  · intro h c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact h c' hc'

theorem solution_descends_uniquely :
    EqualityEliminationSpec.SolutionDescendsUniquely.{u, v} := by
  intro L I D a ha he
  classical
  have hs := classOf_surjective I
  let repr (j : Fin (eliminate I).numVars) := Classical.choose (hs j)
  have hr (j : Fin (eliminate I).numVars) : classOf I (repr j) = j :=
    Classical.choose_spec (hs j)
  have hconstant {i j : Fin I.base.numVars} (h : classOf I i = classOf I j) : a i = a j := by
    have hgen := (classOf_eq_iff I i j).mp h
    clear h
    induction hgen with
    | rel i j h => exact he (i, j) h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let b := a ∘ repr
  have hb : b ∘ classOf I = a := funext (fun i => hconstant (hr (classOf I i)))
  refine ⟨b, ⟨(satisfies_pullback I D b).mpr (hb.symm ▸ ha), hb⟩, ?_⟩
  intro b' hb'
  funext j
  obtain ⟨i, rfl⟩ := hs j
  exact (congrFun hb'.2 i).trans (congrFun hb i).symm

theorem satisfiable_iff : EqualityEliminationSpec.SatisfiableIff.{u, v} := by
  intro L I D
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b ∘ classOf I, (satisfies_pullback I D b).mp hb, ?_⟩
    intro p hp
    exact congrArg b ((classOf_eq_iff I p.1 p.2).mpr (.rel _ _ (by simpa using hp)))
  · rintro ⟨a, ha, he⟩
    obtain ⟨b, hb, _⟩ := solution_descends_uniquely I D a ha he
    exact ⟨b, hb.1⟩

theorem output_size : EqualityEliminationSpec.OutputSize.{u} := by
  intro L e I
  have hVars : (eliminate I).numVars ≤ I.base.numVars := by
    exact (List.dedup_sublist _).length_le.trans_eq List.length_ofFn
  have hConstraints : (eliminate I).constraints.length = I.base.constraints.length :=
    List.length_map _
  have hInput : (TimeModelSpec.encodeInstance e I.base).length ≤ (encode e I).length := by
    simp only [encode, EqualityEliminationSpec.encode, List.length_append]
    omega
  have hLower := (encodeInstance_size e I.base).1
  have hUpper := (encodeInstance_size e (eliminate I)).2.1
  have hScopes := (encodeInstance_size e (eliminate I)).2.2
  let N := (encode e I).length
  have hn : (eliminate I).numVars ≤ N := by omega
  have hm : (eliminate I).constraints.length ≤ N := by omega
  calc
    _ ≤ 3 + (eliminate I).numVars + (Fintype.card L.Symbol + 1) *
        (eliminate I).constraints.length + (eliminate I).numVars *
        scopeEntries (eliminate I) := hUpper
    _ ≤ 3 + N + (Fintype.card L.Symbol + 1) * N + N * (maxArity L * N) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hn 3) (Nat.mul_le_mul_left _ hm))
        (Nat.mul_le_mul hn (hScopes.trans (Nat.mul_le_mul_left _ hm)))
    _ = 3 + N * (2 + Fintype.card L.Symbol + maxArity L * N) := by
      rw [Nat.mul_comm (Fintype.card L.Symbol + 1) N]
      simp only [Nat.mul_add, Nat.mul_succ, Nat.mul_zero]
      omega

open TimeModelSpec (unary)
open EqualityWordSemantics (numberedScope)

private def numberedEdge {n : Nat} (p : Fin n × Fin n) : EqualityWordSemantics.Edge :=
  (p.1.val, p.2.val)

private theorem table_eq {n : Nat} (es : List (Fin n × Fin n)) :
    (es.map numberedEdge).foldl EqualityWordSemantics.relabel (List.range n) =
      List.ofFn (fun i => (labels es i).val) := by
  induction es using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, labels]
    apply List.ext_getElem
    · simp
    · simp
  | append_singleton es p ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, EqualityWordSemantics.relabel, EqualityWordSemanticsSpec.relabel, numberedEdge, List.getElem?_ofFn, p.1.isLt, p.2.isLt,
      dite_eq_left, Option.getD_some, List.map_ofFn, Function.comp_def, labels]
    congr 1
    funext i
    split <;> rename_i h
    · simp [Fin.val_inj.mp h]
    · have hn : ¬ es.foldl (fun f p i => if f i = f p.2 then f p.1 else f i) id i =
          es.foldl (fun f p i => if f i = f p.2 then f p.1 else f i) id p.2 :=
        fun he => h (congrArg Fin.val he)
      simp [hn]

private theorem dedup_val {n : Nat} (xs : List (Fin n)) :
    (xs.map Fin.val).dedup = xs.dedup.map Fin.val := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm : x.val ∈ xs.map Fin.val ↔ x ∈ xs := by
      simp only [List.mem_map, Fin.val_inj, exists_eq_right]
    simp only [List.map_cons, List.dedup_cons, hm, ih]
    split <;> rfl

private theorem idxOf_val {n : Nat} (xs : List (Fin n)) (i : Fin n) :
    (xs.map Fin.val).idxOf i.val = xs.idxOf i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = i
    · subst x
      simp
    · have hv : x.val ≠ i.val := fun hh => h (Fin.ext hh)
      simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ hv, ih]

private theorem table_val (I : InstanceWithEqualities L) :
    EqualityWordSemantics.labels I.base.numVars (I.equalities.map numberedEdge) =
      (List.ofFn (labels I.equalities)).map Fin.val :=
  (table_eq I.equalities).trans List.map_ofFn.symm

private theorem representatives_val (I : InstanceWithEqualities L) :
    EqualityWordSemantics.representatives
        (EqualityWordSemantics.labels I.base.numVars (I.equalities.map numberedEdge)) =
      (representatives I).map Fin.val := by
  change (EqualityWordSemantics.labels I.base.numVars (I.equalities.map numberedEdge)).dedup = _
  rw [table_val, dedup_val]
  rfl

private theorem remap_scope (e : SymbolEnumeration L) (I : InstanceWithEqualities L)
    (c : Constraint L I.base.numVars) :
    let table := EqualityWordSemantics.labels I.base.numVars (I.equalities.map numberedEdge)
    EqualityWordSemantics.remap table (EqualityWordSemantics.representatives table)
        (numberedScope e c) =
      numberedScope e ⟨c.1, classOf I ∘ c.2⟩ := by
  dsimp only
  rw [representatives_val, table_val]
  simp only [EqualityWordSemantics.remap, EqualityWordSemanticsSpec.remap, numberedScope,
    EqualityWordSemanticsSpec.numberedScope, List.map_ofFn, Function.comp_def,
    List.getElem?_ofFn, (c.2 _).isLt, dite_eq_left, Option.getD_some, idxOf_val]
  rfl

/-- The two machine stages compute the numerical transformation in the
standard input and output stacks, with a polynomial bound on every bit word. -/
private theorem transform_polyTime (arities : List Nat) :
    PolyTime id id (EqualityWordSemantics.transform arities) := by
  obtain ⟨scopeBound, runScopes⟩ := EqualityScopeMachine.executes arities
  refine StackProgram.polyTime_of_execution
    (.seq EqualityClassMachine.classStage (EqualityScopeMachine.program arities))
    (EqualityWordSemantics.transform arities)
    (EqualityClassMachineSpec.timeBound + scopeBound) ?_
  intro w
  let p := EqualityWordSemantics.readPrefix w
  let table := EqualityWordSemantics.labels p.numVars p.edges
  let repr := EqualityWordSemantics.representatives table
  obtain ⟨hrest, hcount, htable, hwidth, hrepr, hmem, _, _⟩ :=
    EqualityClassMachine.classStage_sizes w
  have hsize (x : Nat) (hx : x ∈ table) : x ≤ w.length :=
    (hwidth x hx).le.trans (hcount ▸ htable)
  have first : StackProgram.ExecutesWithin EqualityClassMachine.classStage
      (StackProgram.input w) (EqualityScopeMachine.initialMemory p.rest table repr)
      (EqualityClassMachineSpec.timeBound.eval w.length) :=
    EqualityClassMachine.classStage_exec w
  have second := runScopes w.length p.rest table repr hrest htable (hrepr.trans htable)
    hsize (fun x hx => hsize x (hmem x hx))
  rw [Polynomial.eval_add]
  exact first.seq second

private theorem transform_encode {L : Signature.{u}} (e : SymbolEnumeration L)
    (I : InstanceWithEqualities L) :
    EqualityWordSemantics.transform (EqualityWordSemantics.arityTable e) (encode e I) =
      encodeInstance e (eliminate I) := by
  let es := I.equalities.map numberedEdge
  have hinput : encode e I =
      unary es.length ++ es.flatMap EqualityWordSemantics.edgeWord ++ encodeInstance e I.base := by
    simp only [es, EqualityEliminationSpec.encode, List.length_map, List.flatMap_map,
      EqualityWordSemantics.edgeWord, EqualityWordSemanticsSpec.edgeWord, numberedEdge]
  rw [hinput]
  change EqualityWordSemanticsSpec.transform (EqualityWordSemanticsSpec.arityTable e)
      (unary es.length ++ es.flatMap EqualityWordSemanticsSpec.edgeWord ++
        TimeModelSpec.encodeInstance e I.base) = TimeModelSpec.encodeInstance e (eliminate I)
  rw [EqualityWordSemantics.transform_encode_instance e I.base es]
  let table := EqualityWordSemantics.labels I.base.numVars es
  let repr := EqualityWordSemantics.representatives table
  have hcount : repr.length = (eliminate I).numVars := by
    change (EqualityWordSemantics.representatives
      (EqualityWordSemantics.labels I.base.numVars (I.equalities.map numberedEdge))).length = _
    rw [representatives_val]
    exact List.length_map _
  change EqualityWordSemantics.outputWord table repr (I.base.constraints.map (numberedScope e)) = _
  simp only [EqualityWordSemantics.outputWord, EqualityWordSemanticsSpec.outputWord,
    EqualityWordSemanticsSpec.scopesWord, List.length_map, List.map_map, Function.comp_def,
    List.flatMap_map, table, repr, es, remap_scope, EqualityWordSemantics.scopeWord_numbered]
  rw [hcount]
  simp only [TimeModelSpec.encodeInstance, eliminate, EqualityEliminationSpec.eliminate, List.length_map,
    List.flatMap_map, Function.comp_def, List.cons_append, List.nil_append, List.append_assoc]

theorem polynomialTime : EqualityEliminationSpec.PolynomialTime.{u} := by
  intro L e
  exact ⟨EqualityWordSemantics.transform (EqualityWordSemantics.arityTable e),
    transform_polyTime (EqualityWordSemantics.arityTable e), transform_encode e⟩

end TopicsUA.CSP.EqualityElimination
