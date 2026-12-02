import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LearnEquationsFromDeficiency
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ExplicitCSPTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OneEquationForLinkedDeficiency
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Affine

open UniversalAlgebra WalksSpec BasicSpec LiftingQueriesSpec LearningSpec

open private queryCaps_true_iff domainCard_le_max codimension_pos
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.AffineLiftingQueries
open private mem_deduplicate deduplicate_solutions step_properties weakeningPath_properties
  exists_terminal_of_wellFounded from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private mem_retained mem_normalized_constraints retainedTable_holds nullary_holds
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents
open private compatible_copyRows support_of_invariant from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening

universe u v

section Weakening

variable {V : Type v} {D : V → Type u} {m : ℕ}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
  [Fintype V] [∀ x, Fintype (D x)]

private theorem bounded_lifting_iff (F : ParameterFamily A) (I : TableInstance D)
    (oracle : (∀ x, Finset (D x)) → Bool) (bound : ℕ)
    (hOracle : ∀ U, (∀ x, (U x).Nonempty) → maxDomain U < bound →
      (oracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec))
    (b : F.space.Point) (hCap : maxDomain (fibers F b) < bound) :
    liftQuery F oracle b = true ↔ b ∈ liftingSet F I := by
  classical
  let fullOracle (U : ∀ x, Finset (D x)) :=
    if maxDomain U < bound then oracle U
    else decide ((I.capSpec fun x => (U x : Set (D x))).SolvableSpec)
  have hfull : ∀ U, (∀ x, (U x).Nonempty) →
      (fullOracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec) := by
    intro U hU
    by_cases h : maxDomain U < bound
    · simpa only [fullOracle, if_pos h] using hOracle U hU h
    · simp [fullOracle, h]
  rw [← LiftingQueries.liftingCorrect F I fullOracle hfull b]
  simp only [LiftingQueriesSpec.liftQuery, LiftingQueriesSpec.queryCaps]
  simp [fullOracle, hCap]

private theorem seedsFull_iff (F : ParameterFamily A) (oracle : CapOracle D) (I : TableInstance D)
    (hQuery : ∀ b, liftQuery F (oracle I) b = true ↔ b ∈ liftingSet F I)
    (hc : I.CompatibleSpec A) :
    seedsFull F oracle I = true ↔ liftingSet F I = Set.univ := by
  rw [seedsFull, List.all_eq_true, (LiftingQueries.liftingAffine F I hc).2]
  constructor
  · intro h
    exact ⟨(hQuery _).mp (h _ (by simp [MembershipQuerySpec.seeds])),
      fun c => (hQuery _).mp (h _ (by
        apply List.mem_cons_of_mem
        exact List.mem_map_of_mem (by
          obtain ⟨p, i⟩ := c
          exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map_of_mem (by simp)⟩)))⟩
  · rintro ⟨h₀, hu⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hQuery _).mpr h₀
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact (hQuery _).mpr (hu c)

private theorem missingSeed (F : ParameterFamily A) (oracle : CapOracle D) (I : TableInstance D)
    (hQuery : ∀ b, liftQuery F (oracle I) b = true ↔ b ∈ liftingSet F I)
    (h : seedsFull F oracle I = false) :
    ∃ b ∈ MembershipQuerySpec.seeds F.space.toPrimeSpace, b ∉ liftingSet F I := by
  classical
  by_contra h'
  have ht : seedsFull F oracle I = true := by
    apply List.all_eq_true.mpr
    exact fun b hb => (hQuery b).mpr (by
      by_contra hm
      exact h' ⟨b, hb, hm⟩)
  simp [ht] at h

private theorem nextWeakening_some [∀ x, Finite (D x)]
    (F : ParameterFamily A) (oracle : CapOracle D) (I J : TableInstance D)
    (h : learningStep F oracle I J) :
    ∃ k : I.Index, J = CrucialWeakeningSpec.deduplicate (I.replaceByWeakeningsSpec A k) ∧
      seedsFull F oracle J = false := by
  unfold learningStep nextWeakening at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨k, rfl, by simpa using List.find?_some hk⟩

private theorem nextWeakening_none [∀ x, Finite (D x)]
    (F : ParameterFamily A) (oracle : CapOracle D) (I : TableInstance D)
    (h : nextWeakening F oracle I = none) (k : I.Index) :
    seedsFull F oracle (CrucialWeakeningSpec.deduplicate (I.replaceByWeakeningsSpec A k)) = true := by
  unfold nextWeakening at h
  have hn := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h)
  simpa using hn k (by simp)

private theorem descendant_lifting_mono (F : ParameterFamily A) {I J : TableInstance D}
    (h : CrucialWeakeningSpec.descendant I J) : liftingSet F I ⊆ liftingSet F J := by
  rintro b ⟨a, ha, hb⟩
  refine ⟨a, (J.mem_solutions_iff a).mpr ?_, hb⟩
  intro Q hQ
  obtain ⟨T, hT, hs, hw⟩ := h Q hQ
  exact hw _ ((I.mem_solutions_iff a).mp ha T hT)

private theorem loopProof : LearningSpec.weakeningLoopCorrect.{u, v} := by
  intro X D _ _ n I f F oracle hnt hquot hOracle hc hn
  letI := I.finiteDomain
  let A := domainAlgebras f
  let B : Set (∀ x, D x) := ∅
  have hstep {K J : TableInstance D} (h : learningStep F oracle K J) :
      K.WeakeningStep A (fun _ => True) B J := by
    obtain ⟨k, rfl, _⟩ := nextWeakening_some F oracle K J h
    exact ⟨k, trivial, rfl, fun ⟨_, he, _⟩ => he⟩
  letI := I.finiteVariables
  have hwf := (TableInstance.wellFounded_weakeningStep I.nonemptyDomain A (fun _ => True) B).mono
    (fun {_ _} h => hstep h)
  refine ⟨hwf, fun hf => ?_⟩
  obtain ⟨J, hpath, hterm⟩ := exists_terminal_of_wellFounded hwf I.toTableInstance
  have hnxt : nextWeakening F oracle J = none := by
    cases h : nextWeakening F oracle J with
    | none => rfl
    | some K => exact False.elim (hterm K h)
  have hpath' : Relation.ReflTransGen (TableInstance.WeakeningStep A (fun _ => True) B)
      I.toTableInstance J := by
        clear hterm hnxt
        induction hpath with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail (hstep h)
  have hdesc := TableInstance.descendant_of_weakeningPath hpath'
  obtain ⟨hJn, hJc, _⟩ := weakeningPath_properties hpath' hn hc (fun ⟨_, he, _⟩ => he)
  have hJf : seedsFull F oracle J = false := by
    cases hpath with
    | refl => exact hf
    | tail _ h => exact (nextWeakening_some F oracle _ _ h).choose_spec.2
  have hQuery (K : TableInstance D) (b : F.space.Point) :=
    bounded_lifting_iff F K (oracle K) _ (hOracle K) b (LiftingQueries.fibersSmaller F hnt hquot b)
  refine ⟨J, hpath, hnxt, hdesc, hJn, hJc, descendant_lifting_mono F hdesc,
    missingSeed F oracle J (hQuery J) hJf, fun k => ?_⟩
  let K := J.replaceByWeakeningsSpec A k
  have he : K.deduplicate.solutionsSpec = K.solutionsSpec := deduplicate_solutions K
  have he' : liftingSet F K.deduplicate = liftingSet F K := by
    simp only [liftingSet, he]
  change liftingSet F K = Set.univ
  rw [← he']
  apply (seedsFull_iff F oracle K.deduplicate (hQuery K.deduplicate) _).mp
    (nextWeakening_none F oracle J hnxt k)
  intro i
  have hi : K.deduplicate.table i ∈ K.deduplicate.constraints := List.get_mem ..
  rcases List.mem_append.mp (mem_deduplicate.mp hi) with ho | hw
  · obtain ⟨l, hl⟩ := List.mem_iff_get.mp ((List.eraseIdx_sublist ..).subset ho)
    rw [← hl]
    exact hJc l
  · exact ((J.table k).weakeningTable_properties A hw).1

end Weakening

theorem weakeningLoopCorrect : LearningSpec.weakeningLoopCorrect.{u, v} :=
  loopProof

section Components

variable {V : Type v} {D : V → Type u} [DecidableEq V]
  {m : ℕ} {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

open LinkedComponentsSpec

private theorem mem_componentPart (J : TableInstance D) (root : V) (T : Table D) :
    T ∈ (componentPart J root).constraints ↔
      T ∈ J.constraints ∧ T.scope.Nonempty ∧
        ∀ x ∈ T.scope, J.scopeGraphSpec.Reachable root x := by
  classical
  simp [componentPart]

private theorem scope_reachable (J : TableInstance D) {x y : V} (T : Table D)
    (hT : T ∈ J.constraints) (hx : x ∈ T.scope) (hy : y ∈ T.scope) :
    J.scopeGraphSpec.Reachable x y := by
  by_cases he : x = y
  · subst y
    exact SimpleGraph.Reachable.refl _
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
    exact SimpleGraph.Adj.reachable (G := J.scopeGraphSpec) ⟨he, ⟨⟨k, hx, hy⟩⟩⟩

private theorem table_used_of_reachable (J : TableInstance D) (root : V) (T : Table D)
    (hT : T ∈ J.constraints) {x : V} (hx : x ∈ T.scope)
    (hr : J.scopeGraphSpec.Reachable root x) : T ∈ (componentPart J root).constraints :=
  (mem_componentPart J root T).mpr
    ⟨hT, ⟨x, hx⟩, fun _ hy => hr.trans (scope_reachable J T hT hx hy)⟩

private theorem componentSupport_iff (J : TableInstance D) (root x : V) :
    x ∈ componentSupport J root ↔ J.UsedSpec x ∧ J.scopeGraphSpec.Reachable root x := by
  let K := componentPart J root
  change x ∈ retained K ↔ _
  rw [mem_retained]
  constructor
  · rintro ⟨k, hx⟩
    have hk := (mem_componentPart J root (K.table k)).mp (List.get_mem ..)
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp hk.1
    exact ⟨⟨l, by simpa only [TableInstance.table, hl] using hx⟩, hk.2.2 x hx⟩
  · rintro ⟨⟨k, hx⟩, hr⟩
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp
      (table_used_of_reachable J root (J.table k) (List.get_mem ..) hx hr)
    refine ⟨l, ?_⟩
    change K.table l = J.table k at hl
    rwa [hl]

private theorem component_scope_connected (J : TableInstance D) (root : V) (hu : J.UsedSpec root) :
    (scopeComponent J root).ScopeConnectedSpec := by
  let K := componentPart J root
  let s := componentSupport J root
  let C := scopeComponent J root
  let r : s := ⟨root, (componentSupport_iff J root root).mpr
    ⟨hu, SimpleGraph.Reachable.refl _⟩⟩
  have hpath (x : V) (hr : J.scopeGraphSpec.Reachable root x) :
      ∀ (hx : x ∈ s), C.scopeGraphSpec.Reachable r ⟨x, hx⟩ := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => intro hx; exact SimpleGraph.Reachable.refl _
    | @tail x y _ he ih =>
      obtain ⟨hne, ⟨e⟩⟩ := he
      have hT : J.table e.index ∈ K.constraints :=
        table_used_of_reachable J root _ (List.get_mem ..) e.left
          (SimpleGraph.reachable_iff_reflTransGen .. |>.mpr ‹_›)
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hT
      have hxk : x ∈ (K.table k).scope := by simpa only [TableInstance.table, hk] using e.left
      have hyk : y ∈ (K.table k).scope := by simpa only [TableInstance.table, hk] using e.right
      have hx : x ∈ s := (mem_retained K x).mpr ⟨k, hxk⟩
      intro hy
      have hmem := (mem_normalized_constraints K (retainedTable K k)).mpr
        ⟨k, ⟨x, hxk⟩, rfl⟩
      have hxy : C.scopeGraphSpec.Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
        scope_reachable C _ hmem (Finset.mem_subtype.mpr hxk) (Finset.mem_subtype.mpr hyk)
      exact (ih hx).trans hxy
  letI : Nonempty s := ⟨r⟩
  refine ⟨fun x y => ?_⟩
  have hx := hpath x.val ((componentSupport_iff J root x.val).mp x.property).2 x.property
  have hy := hpath y.val ((componentSupport_iff J root y.val).mp y.property).2 y.property
  exact hx.symm.trans hy

private theorem part_not_rejected (J : TableInstance D) (root : V)
    (hne : ∀ x, Nonempty (D x)) (hrows : ∀ k : J.Index, (J.table k).rows.Nonempty) :
    ¬ Rejected (componentPart J root) := by
  rintro (⟨x, h⟩ | ⟨k, h⟩)
  · exact hne x |>.elim h.false
  · have ht := (mem_componentPart J root _).mp
      (List.get_mem ((componentPart J root).constraints) k)
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp ht.1
    change J.table l = (componentPart J root).table k at hl
    exact (hrows l).ne_empty (by rwa [hl])

private theorem restrict_lifting_component (J : TableInstance D) (root : V)
    (F : ParameterFamily A) (hne : ∀ x, Nonempty (D x))
    (hrows : ∀ k : J.Index, (J.table k).rows.Nonempty) :
    liftingSet F J ⊆ liftingSet (restrictFamily F (fun x : componentSupport J root => x.val))
      (scopeComponent J root) := by
  rintro b ⟨a, ha, hq⟩
  refine ⟨fun x => a x.val, ?_, fun x => hq x.val⟩
  apply (LinkedComponents.normalizationSolutions (componentPart J root)
    (part_not_rejected J root hne hrows)).1 a |>.mpr
  apply ((componentPart J root).mem_solutions_iff a).mpr
  exact fun T hT => (J.mem_solutions_iff a).mp ha T ((mem_componentPart J root T).mp hT).1

private theorem deficient_component (J : TableInstance D) (F : ParameterFamily A)
    (hne : ∀ x, Nonempty (D x)) (hrows : ∀ k : J.Index, (J.table k).rows.Nonempty)
    (b : F.space.Point) (hb : b ∉ liftingSet F J) :
    ∃ root : V, J.UsedSpec root ∧
      b ∉ liftingSet (restrictFamily F (fun x : componentSupport J root => x.val))
        (scopeComponent J root) := by
  classical
  by_contra! h
  let fiberDefault (x : V) : D x :=
    ((F.quotients x).map_surjective (F.parametrization b x)).choose
  let G := J.scopeGraphSpec
  let usedClass (c : G.ConnectedComponent) :=
    ∃ x, J.UsedSpec x ∧ G.connectedComponentMk x = c
  let root (c : G.ConnectedComponent) (hc : usedClass c) := hc.choose
  let value (c : G.ConnectedComponent) (hc : usedClass c) :=
    (h (root c hc) hc.choose_spec.1).choose
  let inPart (c : G.ConnectedComponent) (hc : usedClass c) (x : V)
      (hx : J.UsedSpec x) (he : G.connectedComponentMk x = c) : x ∈ componentSupport J (root c hc) :=
    (componentSupport_iff J _ x).mpr
      ⟨hx, SimpleGraph.ConnectedComponent.exact (hc.choose_spec.2.trans he.symm)⟩
  let a (x : V) : D x :=
    if hx : J.UsedSpec x then
      let c := G.connectedComponentMk x
      let hc : usedClass c := ⟨x, hx, rfl⟩
      value c hc ⟨x, inPart c hc x hx rfl⟩
    else fiberDefault x
  have hagree (c : G.ConnectedComponent) (hc : usedClass c)
      (x : V) (hx : J.UsedSpec x) (he : G.connectedComponentMk x = c) :
      a x = value c hc ⟨x, inPart c hc x hx he⟩ := by
    subst c
    simp only [a, dite_eq_left hx]
  apply hb
  refine ⟨a, ?_, fun x => ?_⟩
  · intro k
    by_cases ht : (J.table k).scope.Nonempty
    swap
    · exact nullary_holds J (by
        rintro (⟨x, he⟩ | ⟨l, he⟩)
        · exact (hne x).elim he.false
        · exact (hrows l).ne_empty he) k ht a
    obtain ⟨x, hx⟩ := ht
    let c := G.connectedComponentMk x
    have hc : usedClass c := ⟨x, ⟨k, hx⟩, rfl⟩
    let r := root c hc
    let K := componentPart J r
    have hxR : G.Reachable r x := SimpleGraph.ConnectedComponent.exact hc.choose_spec.2
    have hT : J.table k ∈ K.constraints :=
      table_used_of_reachable J r _ (List.get_mem ..) hx hxR
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp hT
    change K.table l = J.table k at hl
    have hmem := (mem_normalized_constraints K (retainedTable K l)).mpr ⟨l, by rw [hl]; exact ⟨x, hx⟩, rfl⟩
    have hs := ((scopeComponent J r).mem_solutions_iff (value c hc)).mp
      (h r hc.choose_spec.1).choose_spec.1 _ hmem
    have hval (y : componentSupport J r) : a y.val = value c hc y := by
      obtain ⟨hy, hreach⟩ := (componentSupport_iff J r y.val).mp y.property
      exact hagree c hc y.val hy ((SimpleGraph.ConnectedComponent.sound hreach).symm.trans hc.choose_spec.2)
    rw [← hl]
    exact (retainedTable_holds K l a _ hval).mp hs
  · by_cases hx : J.UsedSpec x
    · let c := G.connectedComponentMk x
      have hc : usedClass c := ⟨x, hx, rfl⟩
      rw [hagree c hc x hx rfl]
      exact (h (root c hc) hc.choose_spec.1).choose_spec.2 ⟨x, inPart c hc x hx rfl⟩
    · simp only [a, dite_eq_right hx, fiberDefault]
      exact ((F.quotients x).map_surjective _).choose_spec


private theorem retained_exactCopy (K : TableInstance D) (l : K.Index) :
    (K.table l).ExactCopy (fun x : retained K => x.val) (retainedTable K l) := by
  let Q := retainedTable K l
  let parent := fun x : retained K => x.val
  let included (i : Q.scope) : parent i.val ∈ (K.table l).scope :=
    Finset.mem_subtype.mp i.property
  let lift (i : (K.table l).scope) : Q.scope :=
    ⟨⟨i.val, (mem_retained K i.val).mpr ⟨l, i.property⟩⟩, Finset.mem_subtype.mpr i.property⟩
  refine ⟨included, ⟨fun i j e => Subtype.ext (Subtype.ext (congrArg (fun x : (K.table l).scope => x.val) e)),
    fun i => ⟨lift i, rfl⟩⟩, ?_⟩
  intro r
  rfl

private theorem component_origins (J : TableInstance D) (root : V) (hn : J.Normalized) :
    let C := scopeComponent J root
    ∃ origin : C.Index → J.Index, Function.Injective origin ∧
      ∀ k, (J.table (origin k)).ExactCopy (fun x : componentSupport J root => x.val) (C.table k) := by
  classical
  let K := componentPart J root
  let C := scopeComponent J root
  let L := (List.finRange K.constraints.length).filter
    (fun k => decide (K.table k).scope.Nonempty)
  have hLength : C.constraints.length = L.length := List.length_map ..
  let partIndex (k : C.Index) : K.Index := L.get (Fin.cast hLength k)
  have hPartIndex : Function.Injective partIndex :=
    (List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _)).comp (Fin.cast_injective _)
  have hTable (k : C.Index) : C.table k = retainedTable K (partIndex k) := by
    change (L.map (retainedTable K)).get k = _
    exact List.getElem_map (f := retainedTable K) (l := L) (i := k.val)
  have origin_exists (l : K.Index) : ∃ k : J.Index, J.table k = K.table l :=
    List.mem_iff_get.mp ((mem_componentPart J root _).mp (List.get_mem K.constraints l)).1
  let origin (k : C.Index) := (origin_exists (partIndex k)).choose
  have hOrigin (k : C.Index) : J.table (origin k) = K.table (partIndex k) :=
    (origin_exists (partIndex k)).choose_spec
  refine ⟨origin, ?_, fun k => ?_⟩
  · intro k l he
    apply hPartIndex
    have hK : K.constraints.Nodup := hn.1.filter _
    apply List.nodup_iff_injective_get.mp hK
    change K.table (partIndex k) = K.table (partIndex l)
    rw [← hOrigin k, ← hOrigin l, he]
  · rw [hTable k, hOrigin k]
    exact retained_exactCopy K (partIndex k)

private theorem copyRow_surjective {W : Type v} {p : W → V}
    {T : Table D} {Q : Table (fun x => D (p x))}
    (hne : ∀ x, Nonempty (D x)) (inc : ∀ i : Q.scope, p i.val ∈ T.scope)
    (hi : Function.Injective (fun i : Q.scope => (⟨p i.val, inc i⟩ : T.scope))) :
    Function.Surjective (ExpandedCoverSpec.copyRow p (T := T) (Q := Q) inc) := by
  classical
  let f (i : Q.scope) : T.scope := ⟨p i.val, inc i⟩
  intro q
  let r (j : T.scope) : D j.val :=
    if h : j ∈ Set.range f then cast (congrArg (fun j : T.scope => D j.val) h.choose_spec) (q h.choose)
    else (hne j.val).some
  refine ⟨r, ?_⟩
  funext i
  have h : f i ∈ Set.range f := ⟨i, rfl⟩
  change r (f i) = q i
  simp only [r, dite_eq_left h]
  have he (j : Q.scope) (hj : f j = f i) :
      cast (congrArg (fun j : T.scope => D j.val) hj) (q j) = q i := by
    have := hi hj
    subst j
    rfl
  exact he h.choose h.choose_spec

private theorem exactCopy_compatible {W : Type v} {p : W → V}
    {T : Table D} {Q : Table (fun x => D (p x))}
    (hne : ∀ x, Nonempty (D x)) (hc : T.CompatibleSpec A) (h : T.ExactCopy p Q) :
    Q.CompatibleSpec (fun x => A (p x)) := by
  classical
  obtain ⟨inc, hb, he⟩ := h
  have hs := copyRow_surjective hne inc hb.1
  intro op q hq
  choose r hr using fun i => hs (q i)
  have hT := hc op r (fun i => (he _).mpr (hr i ▸ hq i))
  have hQ := (he _).mp hT
  exact (show ExpandedCoverSpec.copyRow p inc ((Algebra.pi fun i : T.scope => A i.val).op op r) =
    (Algebra.pi fun i : Q.scope => A (p i.val)).op op q from
    funext fun i => congrArg ((A (p i.val)).op op) (funext fun j => congrFun (hr j) i)) ▸ hQ

private theorem exactCopy_no_dummy {W : Type v} [DecidableEq W] {p : W → V}
    {T : Table D} {Q : Table (fun x => D (p x))}
    (hT : ∀ i : T.scope, ¬ T.DummySpec i) (h : T.ExactCopy p Q) :
    ∀ i : Q.scope, ¬ Q.DummySpec i := by
  classical
  obtain ⟨inc, hb, he⟩ := h
  intro i hi
  let j : T.scope := ⟨p i.val, inc i⟩
  apply hT j
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableEq W := Classical.decEq W
  change T.SupportsSpec (T.scope.erase j.val)
  apply support_of_invariant (Finset.erase_subset j.val T.scope)
  intro r t hrt hr
  apply (he t).mpr
  have hEq : Table.restrictTuple (Finset.erase_subset i.val Q.scope)
      (ExpandedCoverSpec.copyRow p inc r) =
    Table.restrictTuple (Finset.erase_subset i.val Q.scope)
      (ExpandedCoverSpec.copyRow p inc t) := by
    funext k
    have hk : p k.val ≠ j.val := by
      intro e
      let k' : Q.scope := ⟨k.val, Finset.mem_of_mem_erase k.property⟩
      have eq : k' = i := hb.1 (Subtype.ext e)
      exact (Finset.ne_of_mem_erase k.property) (congrArg Subtype.val eq)
    exact congrFun hrt ⟨p k.val, Finset.mem_erase.mpr
      ⟨hk, inc ⟨k.val, Finset.mem_of_mem_erase k.property⟩⟩⟩
  apply ((Q.supports_iff_of_subset (Finset.erase_subset i.val Q.scope)).mp hi _).mp
  exact ⟨_, (he r).mp hr, hEq⟩

private theorem weakeningRows_of_copy {W : Type v} {p : W → V}
    {T : Table D} {Q : Table (fun x => D (p x))}
    (hne : ∀ x, Nonempty (D x)) (inc : ∀ i : Q.scope, p i.val ∈ T.scope)
    (hi : Function.Injective (fun i : Q.scope => (⟨p i.val, inc i⟩ : T.scope)))
    (hRows : ∀ r ∈ T.rows, ExpandedCoverSpec.copyRow p inc r ∈ Q.rows)
    {r : ScopeTuple D T.scope} (hr : r ∈ T.weakeningRowsSpec A) :
    ExpandedCoverSpec.copyRow p inc r ∈ Q.weakeningRowsSpec (fun x => A (p x)) := by
  intro R hR
  let S : Set (ScopeTuple D T.scope) := ExpandedCoverSpec.copyRow p inc ⁻¹' R
  have hsub : T.rows ⊆ S := fun s hs => hR.1.1 (hRows s hs)
  have hlt : T.rows ⊂ S := by
    obtain ⟨q, hqR, hqQ⟩ := Set.exists_of_ssubset hR.1
    obtain ⟨s, rfl⟩ := copyRow_surjective hne inc hi q
    exact lt_of_le_of_ne hsub (fun e => hqQ (hRows s (e ▸ hqR)))
  exact hr S ⟨hlt, compatible_copyRows (Q := ⟨Q.scope, R⟩) A inc hR.2⟩

private theorem allWeakened_iff [∀ x, Finite (D x)] (I : TableInstance D)
    (f : DomainOperations D m) (a : ∀ x, D x) :
    a ∈ (LinkedDeficiencyFieldEnlargementSpec.allWeakened I f).solutionsSpec ↔
      ∀ k : I.Index, (fun i : (I.table k).scope => a i.val) ∈
        (I.table k).weakeningRowsSpec (domainAlgebras f) := by
  rw [TableInstance.mem_solutions_iff]
  change (∀ T : Table D, T ∈ I.constraints.flatMap _ → T.holdsSpec a) ↔ _
  constructor
  · intro h k
    apply ((I.table k).holds_all_weakeningTables (domainAlgebras f) a).mp
    exact fun T hT => h T (List.mem_flatMap.mpr ⟨_, List.get_mem .., hT⟩)
  · intro h T hT
    obtain ⟨Q, hQ, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hQ
    exact ((I.table k).holds_all_weakeningTables (domainAlgebras f) a).mpr (h k) T hT

private theorem component_single_restoration [∀ x, Finite (D x)]
    (J : TableInstance D) (root : V) (F : ParameterFamily A)
    (hne : ∀ x, Nonempty (D x)) (hn : J.Normalized)
    (hFull : ∀ k : J.Index, liftingSet F (J.replaceByWeakeningsSpec A k) = Set.univ) :
    let C := scopeComponent J root
    let parent := fun x : componentSupport J root => x.val
    ∀ l : C.Index, liftingSet (restrictFamily F parent)
      (C.replaceByWeakeningsSpec (fun x => A (parent x)) l) = Set.univ := by
  classical
  dsimp only
  let C := scopeComponent J root
  let parent := fun x : componentSupport J root => x.val
  obtain ⟨origin, hOrigin, hCopy⟩ := component_origins J root hn
  intro l
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨a, ha, hq⟩ : b ∈ liftingSet F (J.replaceByWeakeningsSpec A (origin l)) :=
    hFull (origin l) ▸ Set.mem_univ b
  obtain ⟨haOther, haWeak⟩ := (J.replaceByWeakenings_solutions_iff A (origin l) a).mp ha
  refine ⟨fun x => a (parent x), ?_, fun x => hq (parent x)⟩
  apply (C.replaceByWeakenings_solutions_iff _ l _).mpr
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨inc, _, he⟩ := hCopy k
    exact (he _).mp (haOther (origin k) (fun e => hk (hOrigin e)))
  · obtain ⟨inc, hi, he⟩ := hCopy l
    exact weakeningRows_of_copy hne inc hi.1 (fun r hr => (he r).mp hr) haWeak

private theorem component_ambient_certificates (I : AmbientTableInstance D)
    (f : DomainOperations D m)
    (J : TableInstance D) (root : V) (hn : J.Normalized)
    (hdesc : I.Descendant J) (hc : I.toTableInstance.CycleConsistentSpec)
    (hi : I.toTableInstance.IrreducibleSpec)
    (hrows : ∀ k : I.toTableInstance.Index, (I.table k).rows.Nonempty)
    (hSD : letI := I.finiteDomain
      (LinkedDeficiencyFieldEnlargementSpec.allWeakened I.toTableInstance f).SubdirectSolutionsSpec) :
    let C := scopeComponent J root
    let s := componentSupport J root
    let g : DomainOperations (fun x : s => D x.val) m := fun x => f x.val
    letI (x : s) := I.finiteDomain x.val
    C.CycleConsistentSpec ∧ CrucialInstanceSpec.supportedIncidenceIrreducible C ∧
      (LinkedDeficiencyFieldEnlargementSpec.allWeakened C g).SubdirectSolutionsSpec := by
  classical
  dsimp only
  let K := scopeComponent J root
  let s := componentSupport J root
  let p := fun x : s => x.val
  let C : AmbientTableInstance (fun x : s => D x.val) :=
    ⟨K, inferInstance, fun x => I.finiteDomain x.val, fun x => I.nonemptyDomain x.val⟩
  obtain ⟨origin, _, hcopy⟩ := component_origins J root hn
  have ancestry (k : K.Index) :
      ∃ l : I.toTableInstance.Index, ∃ inc : ∀ i : (K.table k).scope,
        p i.val ∈ (I.table l).scope,
        ∀ r ∈ (I.table l).rows, ExpandedCoverSpec.copyRow p inc r ∈ (K.table k).rows := by
    obtain ⟨Q, hQ, inc, hr⟩ := hdesc _ (List.get_mem J.constraints (origin k))
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hQ
    obtain ⟨inc', _, hiff⟩ := hcopy k
    refine ⟨l, fun i => inc (inc' i), fun r h => ?_⟩
    exact (hiff _).mp (hr r h)
  have hinj (k : K.Index) : Function.Injective (fun i : (K.table k).scope => p i.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hcov : IsExpandedCover I.toTableInstance p C.toTableInstance :=
    fun k => Or.inl ⟨hinj k, ancestry k⟩
  have hi' := (I.toTableInstance.supportedIncidenceIrreducible_iff_irreducible I.nonemptyDomain hrows).mpr hi
  obtain ⟨hcc, hci⟩ := TableInstance.expandedCover_preserves_supported_incidence_consistency I p C hcov hc hi' hrows
  refine ⟨hcc, hci, fun x a => ?_⟩
  letI := I.finiteDomain
  obtain ⟨t, ht, htx⟩ := hSD x.val a
  refine ⟨fun y => t y.val, ?_, htx⟩
  apply (allWeakened_iff K (fun y => f y.val) _).mpr
  intro k
  obtain ⟨l, inc, hR⟩ := ancestry k
  exact weakeningRows_of_copy (A := domainAlgebras f) I.nonemptyDomain inc
    (fun i j e => hinj k (congrArg (fun j : (I.table l).scope => j.val) e)) hR
    ((allWeakened_iff I.toTableInstance f t).mp ht l)

end Components

section ExplicitReplacement

open ExplicitCSPTablesSpec (explicitTableDecidableEq)
open private tableRank rank_lt_of_strictlyWeakens multiset_eq_or_decreases_of_le
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private toTable_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ExplicitCSPTables

variable {V : Type v} {D : V → Type u} [Fintype V] [LinearOrder V]
  [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}

private def instanceIndex (ts : List (ExplicitTable D)) (k : Fin ts.length) :
    (explicitTableInstance ts).Index :=
  ⟨k.val, by simpa [TableInstance.Index, explicitTableInstance] using k.isLt⟩

private theorem table_instanceIndex (ts : List (ExplicitTable D)) (k : Fin ts.length) :
    (explicitTableInstance ts).table (instanceIndex ts k) = ts[k].toTable := by
  simp [instanceIndex, TableInstance.table, explicitTableInstance]

private theorem mem_explicit_replacement (f : DomainOperations D m) (order : TableEnumeration D)
    (ts : List (ExplicitTable D)) (k : Fin ts.length) (T : Table D)
    (h : T ∈ (explicitTableInstance (replaceExplicit f order ts k)).constraints) :
    T ∈ ((explicitTableInstance ts).replaceByWeakeningsSpec (domainAlgebras f)
      (instanceIndex ts k)).constraints := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h
  have hQ' := (order.complete _ Q).mp hQ
  rw [ExplicitCSPTablesSpec.replaceOne, Finset.mem_union, List.mem_toFinset] at hQ'
  change _ ∈ (explicitTableInstance ts).constraints.eraseIdx k.val ++ _
  rw [List.mem_append]
  rcases hQ' with hkeep | hnew
  · left
    change _ ∈ (ts.map ExplicitTable.toTable).eraseIdx k.val
    rw [List.eraseIdx_map]
    exact List.mem_map_of_mem hkeep
  · right
    rw [table_instanceIndex]
    obtain ⟨_, R, hR, he⟩ := (ExplicitCSPTables.weakening_membership f ts[k] Q).mp hnew
    unfold Table.weakeningTablesSpec
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨R, hR, he.symm⟩

private theorem explicit_replacement_solutions (f : DomainOperations D m) (order : TableEnumeration D)
    (ts : List (ExplicitTable D)) (k : Fin ts.length) :
    (explicitTableInstance (replaceExplicit f order ts k)).solutionsSpec =
      ((explicitTableInstance ts).replaceByWeakeningsSpec (domainAlgebras f)
        (instanceIndex ts k)).solutionsSpec := by
  ext a
  rw [TableInstance.mem_solutions_iff]
  change (∀ T ∈ (replaceExplicit f order ts k).map ExplicitTable.toTable, T.holdsSpec a) ↔ _
  have he := ExplicitCSPTables.replace_one_correct f ts k a
  change (∀ Q ∈ ExplicitCSPTablesSpec.replaceOne f ts k, Q.toTable.holdsSpec a) ↔
    a ∈ ((explicitTableInstance ts).replaceByWeakeningsSpec (domainAlgebras f)
      (instanceIndex ts k)).solutionsSpec at he
  refine Iff.trans ?_ he
  constructor
  · intro h T hT
    exact h T.toTable (List.mem_map_of_mem ((order.complete _ T).mpr hT))
  · intro h T hT
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hT
    exact h Q ((order.complete _ Q).mp hQ)

private theorem explicit_replacement_normalized (f : DomainOperations D m) (order : TableEnumeration D)
    (ts : List (ExplicitTable D)) (k : Fin ts.length)
    (hn : (explicitTableInstance ts).Normalized) :
    (explicitTableInstance (replaceExplicit f order ts k)).Normalized := by
  classical
  refine ⟨(order.nodup _).map toTable_injective, ?_⟩
  intro Q hQ
  rcases List.mem_append.mp (mem_explicit_replacement f order ts k Q hQ) with h | h
  · exact hn.2 _ ((List.eraseIdx_sublist ..).subset h)
  · exact ((explicitTableInstance ts).table (instanceIndex ts k)).weakeningTable_properties
      (domainAlgebras f) h |>.2

private theorem explicit_replacement_compatible (f : DomainOperations D m) (order : TableEnumeration D)
    (ts : List (ExplicitTable D)) (k : Fin ts.length)
    (hc : (explicitTableInstance ts).CompatibleSpec (domainAlgebras f)) :
    (explicitTableInstance (replaceExplicit f order ts k)).CompatibleSpec (domainAlgebras f) := by
  classical
  intro i
  rcases List.mem_append.mp (mem_explicit_replacement f order ts k _ (List.get_mem ..)) with h | h
  · obtain ⟨l, hl⟩ := List.mem_iff_get.mp ((List.eraseIdx_sublist ..).subset h)
    change (explicitTableInstance ts).table l =
      (explicitTableInstance (replaceExplicit f order ts k)).table i at hl
    rw [← hl]
    exact hc l
  · exact ((explicitTableInstance ts).table (instanceIndex ts k)).weakeningTable_properties
      (domainAlgebras f) h |>.1

private theorem explicit_replacement_descendant (f : DomainOperations D m) (order : TableEnumeration D)
    (ts : List (ExplicitTable D)) (k : Fin ts.length) :
    (explicitTableInstance ts).Descendant (explicitTableInstance (replaceExplicit f order ts k)) := by
  classical
  have hstep : (explicitTableInstance ts).WeakeningStep (domainAlgebras f) (fun _ => True)
      (∅ : Set (∀ x, D x))
      (((explicitTableInstance ts).replaceByWeakeningsSpec (domainAlgebras f) (instanceIndex ts k)).deduplicate) :=
    ⟨instanceIndex ts k, trivial, rfl, fun ⟨_, he, _⟩ => he⟩
  intro Q hQ
  exact (step_properties hstep).1 Q (mem_deduplicate.mpr
    (mem_explicit_replacement f order ts k Q hQ))

private theorem nextExplicit_some (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (ts js : List (ExplicitTable D)) (h : nextExplicit f order F oracle ts = some js) :
    ∃ k : Fin ts.length, js = replaceExplicit f order ts k ∧
      (MembershipQuerySpec.seeds F.space.toPrimeSpace).all (liftQuery F (oracle js)) = false := by
  unfold nextExplicit at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  have hr := List.find?_some hk
  change (!(MembershipQuerySpec.seeds F.space.toPrimeSpace).all
    (liftQuery F (oracle (replaceExplicit f order ts k)))) = true at hr
  exact ⟨k, rfl, by cases hs : ((MembershipQuerySpec.seeds F.space.toPrimeSpace).all
      (liftQuery F (oracle (replaceExplicit f order ts k)))) <;> simp_all⟩

private theorem nextExplicit_none (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (ts : List (ExplicitTable D)) (h : nextExplicit f order F oracle ts = none) (k : Fin ts.length) :
    (MembershipQuerySpec.seeds F.space.toPrimeSpace).all
      (liftQuery F (oracle (replaceExplicit f order ts k))) = true := by
  unfold nextExplicit at h
  have hn := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h)
  have hr := hn k (by simp)
  change ¬ (!((MembershipQuerySpec.seeds F.space.toPrimeSpace).all
    (liftQuery F (oracle (replaceExplicit f order ts k))))) = true at hr
  cases hs : ((MembershipQuerySpec.seeds F.space.toPrimeSpace).all
      (liftQuery F (oracle (replaceExplicit f order ts k)))) <;> simp_all only [Bool.not_false, not_true_eq_false]

theorem explicitWeakeningTerminates : LearningSpec.ExplicitTermination.{u, v} := by
  classical
  intro V D _ _ _ _ m f order F oracle hne
  let rank := tableRank (V := V) (D := D)
  let ranks (ts : List (ExplicitTable D)) : Multiset ℕ :=
    ((ts.map ExplicitTable.toTable).map rank : List ℕ)
  refine ((InvImage.wf ranks Multiset.wellFounded_isDershowitzMannaLT)).mono ?_
  intro js ts h
  obtain ⟨k, rfl, _⟩ := nextExplicit_some f order F oracle ts js h
  let I := explicitTableInstance ts
  let i := instanceIndex ts k
  let raw := I.replaceByWeakeningsSpec (domainAlgebras f) i
  let kept : Multiset ℕ := ((I.constraints.eraseIdx i.val).map rank : List ℕ)
  let added : Multiset ℕ := (((I.table i).weakeningTablesSpec (domainAlgebras f)).map rank : List ℕ)
  have hRaw : (raw.constraints.map rank : Multiset ℕ).IsDershowitzMannaLT (ranks ts) := by
    refine ⟨kept, added, {rank (I.table i)}, by simp, ?_, ?_, ?_⟩
    · change ((I.constraints.eraseIdx i.val ++ (I.table i).weakeningTablesSpec _).map rank :
        Multiset ℕ) = kept + added
      simp only [List.map_append, kept, added, Multiset.coe_add]
    · have hp := (I.constraints.getElem_cons_eraseIdx_perm i.isLt).map rank
      have he := Multiset.coe_eq_coe.mpr hp.symm
      rw [add_comm, Multiset.singleton_add, Multiset.cons_coe]
      exact he
    · intro a ha
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
      exact ⟨rank (I.table i), by simp,
        rank_lt_of_strictlyWeakens hne (Table.strictlyWeakens_of_mem_weakeningTables _ hQ)⟩
  have hSub : ranks (replaceExplicit f order ts k) ≤ (raw.constraints.map rank : Multiset ℕ) := by
    apply Multiset.coe_le.mpr
    have hperm : (explicitTableInstance (replaceExplicit f order ts k)).constraints.Subperm
        raw.constraints := (List.Nodup.map toTable_injective (order.nodup _)).subperm
          (fun Q hQ => mem_explicit_replacement f order ts k Q hQ)
    obtain ⟨ys, hp, hs⟩ := hperm
    exact ⟨ys.map rank, hp.map _, hs.map _⟩
  change (ranks (replaceExplicit f order ts k)).IsDershowitzMannaLT (ranks ts)
  rcases multiset_eq_or_decreases_of_le hSub with e | lt
  · rwa [e]
  · exact lt.trans hRaw

end ExplicitReplacement


section RoundProof

variable {V : Type v} {D : V → Type u} [Fintype V] [LinearOrder V]
  [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

private theorem hasLift_of_quotientImage (F : ParameterFamily A) (I : TableInstance D)
    (h : quotientImage F.quotients I ⊆ Set.range (fun b => F.parametrization b))
    (hs : I.SolvableSpec) : (liftingSet F I).Nonempty := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := h (Set.mem_image_of_mem _ ha)
  exact ⟨b, a, ha, fun x => (congrFun hb x).symm⟩

private theorem point_subsingleton (P : PrimeSpace) (h : IsEmpty P.Coordinate) :
    Subsingleton P.Point :=
  ⟨fun a b => funext fun p => funext fun i => (h.false ⟨p, i⟩).elim⟩

private theorem nonlinearFree_sFree {W : Type v} {E : W → Type u}
    [∀ x, Finite (E x)] (f : DomainOperations E m) (x : W)
    (hf : NonlinearFree (f x))
    (h : IsSubuniverse (domainAlgebras f x) (Set.univ : Set (E x))) :
    Strong.StepsSpec.sFree () h := by
  intro G hG hsim
  let g : Hom (domainAlgebras f x) h.algebra := ⟨fun a => ⟨a, Set.mem_univ a⟩,
    fun _ _ => rfl⟩
  have hg : Function.Surjective g := fun a => ⟨a.val, Subtype.ext rfl⟩
  obtain ⟨hc, hn, t, ht⟩ := hsim.1.2
  have pre := binaryAbsorption_preimage_of_surjective g hg hc hn ht
  exact hG.ne (hf.1 G ⟨pre.1, pre.2.1, t, pre.2.2⟩)

private theorem caps_bounded_on_support (bound : ℕ)
    (hbound : ∀ x : V, Fintype.card (D x) ≤ bound) (hb : 1 < bound)
    {s : Finset V} (G : ParameterFamily (fun x : s => A x.val))
    (hq : ∀ x : s, Nontrivial (D x.val) → Nontrivial (G.quotients x).space.Point)
    (b : G.space.Point) : maxDomain (fibers G b) < bound := by
  apply (Finset.sup_lt_iff (show (⊥ : ℕ) < bound from Nat.zero_lt_of_lt hb)).mpr
  intro x _
  by_cases hn : Nontrivial (D x.val)
  · letI := hq x hn
    obtain ⟨q, hq⟩ := exists_ne (G.parametrization b x)
    obtain ⟨a, ha⟩ := (G.quotients x).map_surjective q
    have hnot : a ∉ fibers G b x := by
      simp [fibers, show quotientMap (G.quotients x) a = q from ha, hq]
    have hlt : fibers G b x ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun e => hnot (e ▸ Finset.mem_univ a)⟩
    exact (Finset.card_lt_card hlt).trans_le (by simpa using hbound x.val)
  · have hsub : Subsingleton (D x.val) := not_nontrivial_iff_subsingleton.mp hn
    exact ((fibers G b x).card_le_univ.trans
      (Fintype.card_le_one_iff_subsingleton.mpr hsub)).trans_lt hb


private theorem cut_decreases {P : PrimeLinearSpace m} {E : Set P.Point}
    (hproper : E ≠ Set.univ) (haff : E = ∅ ∨ isAffine E) :
    E = ∅ ∨ ∃ W : AffineSubset P.toPrimeSpace, affinePoints W = E ∧ 0 < codimension W := by
  rcases haff with h | ⟨W, hW⟩
  · exact Or.inl h
  · exact Or.inr ⟨W, hW, codimension_pos W (hW ▸ hproper)⟩

private theorem linked_recovery {W : Type v} {E : W → Type u}
    (C : AmbientTableInstance E) (g : DomainOperations E m)
    (G : ParameterFamily (domainAlgebras g)) (query : G.space.Point → Bool)
    (hQuery : ∀ b, query b = true ↔ b ∈ liftingSet G C.toTableInstance)
    (hWNU : specialWNUFamily g)
    (hc : C.toTableInstance.CompatibleSpec (domainAlgebras g))
    (hl : C.toTableInstance.LinkedSpec)
    (hcycle : C.toTableInstance.CycleConsistentSpec)
    (hirr : CrucialInstanceSpec.supportedIncidenceIrreducible C.toTableInstance)
    (hfree : letI := C.finiteDomain; ∀ x, NonlinearFree (g x))
    (hdummy : ∀ k : C.toTableInstance.Index, ∀ i : (C.table k).scope, ¬ (C.table k).DummySpec i)
    (hquot : letI := C.finiteDomain; ∀ x, (G.quotients x).congruence =
      LeastLinearQuotientSpec.leastLinearCongruence (g x))
    (hSD : letI := C.finiteDomain
      (LinkedDeficiencyFieldEnlargementSpec.allWeakened C.toTableInstance g).SubdirectSolutionsSpec)
    (hrestore : letI := C.finiteDomain; ∀ k : C.toTableInstance.Index,
      liftingSet G (C.toTableInstance.replaceByWeakeningsSpec (domainAlgebras g) k) = Set.univ)
    (hproper : liftingSet G C.toTableInstance ≠ Set.univ) :
    let R := ((MembershipQuerySpec.recoveryProgram G.space.toPrimeSpace).run query).1
    linkedCut R = liftingSet G C.toTableInstance ∧
    (∀ row, R = some row → isAffineOfCodimension row.points 1) := by
  letI := C.finiteDomain
  have hShape := oneEquationForLinkedDeficiencySupported C g G hWNU hc hl hcycle hirr
    (fun x h => nonlinearFree_sFree g x (hfree x) h) hdummy hquot hSD hrestore
  have hE : liftingSet G C.toTableInstance = ∅ ∨
      isAffineOfCodimension (liftingSet G C.toTableInstance) 1 :=
    hShape.resolve_left hproper
  have hR := MembershipQuery.recover_correct _ hE query hQuery
  change MembershipQuerySpec.Correct (liftingSet G C.toTableInstance)
    (((MembershipQuerySpec.recoveryProgram G.space.toPrimeSpace).run query).1) at hR
  dsimp only
  cases h : ((MembershipQuerySpec.recoveryProgram G.space.toPrimeSpace).run query).1 with
  | none =>
      rw [h] at hR
      exact ⟨hR.symm, fun _ e => by cases e⟩
  | some row =>
      rw [h] at hR
      have hrow := hR.1
      refine ⟨hrow, fun row' eq => ?_⟩
      cases eq
      rw [hrow]
      rcases hE with he | he
      · obtain ⟨i, hi⟩ := (show row.points = liftingSet G C.toTableInstance ∧
          ∃ i, row.coefficient i ≠ 0 from hR).2
        have hne : row.points.Nonempty := by
          -- Change just one coordinate of the anchor with nonzero coefficient.
          let r : G.space.toPrimeSpace.Point :=
            Function.update 0 row.prime (Function.update row.anchor i (row.anchor i + (row.coefficient i)⁻¹))
          refine ⟨r, ?_⟩
          classical
          simp only [MembershipQuerySpec.RecoveredEquation.points, Set.mem_setOf_eq, r,
            Function.update_self]
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hj
            simp [Function.update_of_ne hj]
          · simp
        exact False.elim (Set.not_nonempty_empty (he ▸ hrow ▸ hne))
      · exact he

private theorem nonlinked_recovery {W : Type v} {E : W → Type u}
    [DecidableEq W] [Fintype W] [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (E x)}
    (G : ParameterFamily B) (P : ProductPresentation fun x => (G.quotients x).space)
    (ts : List (ExplicitTable E)) (oracle : (∀ x, Finset (E x)) → Bool) (bound : ℕ)
    (hc : (explicitTableInstance ts).CompatibleSpec B)
    (hcon : (explicitTableInstance ts).ScopeConnectedSpec)
    (hcycle : (explicitTableInstance ts).CycleConsistentSpec)
    (hlink : ¬ (explicitTableInstance ts).LinkedSpec)
    (hbound : maxDomain (D := E) (fun _ => Finset.univ) ≤ bound)
    (hOracle : ∀ U, (∀ x, (U x).Nonempty) → maxDomain U < bound →
      (oracle U = true ↔ ((explicitTableInstance ts).capSpec fun x => (U x : Set (E x))).SolvableSpec)) :
    nonlinkedCut G P (reconstruct (fun s b => componentQuery ts oracle (scalarCaps G.quotients P s b))) =
      liftingSet G (explicitTableInstance ts) := by
  classical
  let C := explicitTableInstance ts
  let fullOracle (U : ∀ x, Finset (E x)) :=
    if maxDomain U < bound then oracle U
    else decide ((C.capSpec fun x => (U x : Set (E x))).SolvableSpec)
  have hf : ∀ U, (∀ x, (U x).Nonempty) →
      (fullOracle U = true ↔ (C.capSpec fun x => (U x : Set (E x))).SolvableSpec) := by
    intro U hU
    by_cases h : maxDomain U < bound
    · simpa only [fullOracle, if_pos h] using hOracle U hU h
    · simp [fullOracle, h]
  have he (U : ∀ x, Finset (E x)) :
      componentQuery ts oracle U = componentQuery ts fullOracle U := by
    unfold componentQuery
    congr 1
    apply propext
    apply exists_congr
    intro root
    have hlt := (LiftingQueries.componentCapsSmaller ts hcycle hcon hlink U root).trans_le hbound
    simp [queryCaps, fullOracle, hlt]
  have hR := LiftingQueries.componentReconstruction G.quotients P ts hc hcon fullOracle hf
  have hQ : (fun s b => componentQuery ts fullOracle (scalarCaps G.quotients P s b)) =
      fun s b => componentQuery ts oracle (scalarCaps G.quotients P s b) :=
    funext fun s => funext fun b => (he _).symm
  dsimp only at hR
  rw [hQ] at hR
  cases h : reconstruct (fun s b => componentQuery ts oracle (scalarCaps G.quotients P s b)) with
  | none =>
      have hEmpty : P.coordinateIso '' quotientImage G.quotients C = ∅ := by simpa [h] using hR
      refine Set.empty_subset _ |>.antisymm ?_
      rintro b ⟨a, ha, _⟩
      have hx : P.coordinateIso (fun x => quotientMap (G.quotients x) (a x)) ∈
          P.coordinateIso '' quotientImage G.quotients C :=
        ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact False.elim (show False from (hEmpty ▸ hx : _ ∈ (∅ : Set P.space.Point)))
  | some rows =>
      rw [h] at hR
      have hRows : projectedSystemPoints rows = P.coordinateIso '' quotientImage G.quotients C := hR.2.1
      ext b
      change P.coordinateIso (G.parametrization b) ∈ projectedSystemPoints rows ↔ _
      rw [hRows]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hEq⟩
        exact ⟨a, ha, fun x => congrFun (P.coordinateIso.toEquiv.injective hEq) x⟩
      · rintro ⟨a, ha, hq⟩
        exact ⟨_, Set.mem_image_of_mem _ ha, congrArg P.coordinateIso (funext hq)⟩

end RoundProof


section SemanticRound

open LinkedDeficiencyFieldEnlargementSpec (allWeakened)

variable {V : Type v} {D : V → Type u} [Fintype V] [LinearOrder V]
  [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}

private theorem descendant_rows {I J : TableInstance D} (hd : I.Descendant J)
    (hrows : ∀ k : I.Index, (I.table k).rows.Nonempty) :
    ∀ l : J.Index, (J.table l).rows.Nonempty := by
  intro l
  obtain ⟨T, hT, inc, hr⟩ := hd _ (List.get_mem J.constraints l)
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
  obtain ⟨r, h⟩ := hrows k
  exact ⟨_, hr r h⟩

private theorem component_copies (I : TableInstance D) (root : V)
    (f : DomainOperations D m) (hn : I.Normalized) (hDom : ∀ x, Nonempty (D x))
    (hc : I.CompatibleSpec (domainAlgebras f)) :
    let C := scopeComponent I root
    C.CompatibleSpec (fun x => domainAlgebras f x.val) ∧
      ∀ k : C.Index, ∀ i : (C.table k).scope, ¬ (C.table k).DummySpec i := by
  dsimp only
  obtain ⟨origin, _, hcopy⟩ := component_origins I root hn
  refine ⟨fun k => exactCopy_compatible hDom (hc (origin k)) (hcopy k), fun k => ?_⟩
  exact exactCopy_no_dummy (hn.2 _ (List.get_mem ..)) (hcopy k)

private theorem explicitTables_roundtrip {W : Type v} {E : W → Type u} [∀ x, Fintype (E x)]
    (I : TableInstance E) : explicitTableInstance (explicitTables I) = I := by
  cases I with
  | mk tables =>
    change TableInstance.mk ((tables.map _).map ExplicitTable.toTable) = TableInstance.mk tables
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id tables]
    apply List.map_congr_left
    intro T _
    cases T with
    | mk scope rows => change Table.mk scope _ = Table.mk scope rows
                       rw [Set.coe_toFinset]

private theorem ambient_bound_support (s : Finset V) :
    maxDomain (D := fun x : s => D x.val) (fun _ => Finset.univ) ≤
      maxDomain (D := D) (fun _ => Finset.univ) := by
  apply Finset.sup_le
  intro x _
  exact domainCard_le_max x.val

private theorem semantic_nonlinked_recovery {W : Type v} {E : W → Type u}
    [DecidableEq W] [Fintype W] [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (E x)}
    (G : ParameterFamily B) (P : ProductPresentation fun x => (G.quotients x).space)
    (C : TableInstance E) (oracle : CapOracle E) (bound : ℕ)
    (hc : C.CompatibleSpec B) (hcon : C.ScopeConnectedSpec)
    (hcycle : C.CycleConsistentSpec) (hlink : ¬ C.LinkedSpec)
    (hbound : maxDomain (D := E) (fun _ => Finset.univ) ≤ bound)
    (hOracle : answersBelow bound oracle) :
    nonlinkedCut G P (learnNonlinked G P oracle C) = liftingSet G C := by
  classical
  let ts := explicitTables C
  have ht : explicitTableInstance ts = C := explicitTables_roundtrip C
  have hRes := nonlinked_recovery G P ts (oracle C) bound
    (ht.symm ▸ hc) (ht.symm ▸ hcon) (ht.symm ▸ hcycle) (ht.symm ▸ hlink)
    hbound (fun U hU hlt => ht.symm ▸ hOracle C U hU hlt)
  rw [ht] at hRes
  unfold learnNonlinked
  exact hRes

set_option maxHeartbeats 650000 in
theorem learningRoundCorrect : LearningSpec.learningRoundCorrect.{u, v} := by
  classical
  intro V D _ _ _ _ m I f F oracle componentOracle
  dsimp only
  intro hf hc hcy hirr hn hrows hfree hleast hq hnt hcontains hSD ho hco
  letI := I.finiteDomain
  let K := I.toTableInstance
  let bound := maxDomain (D := D) fun _ => Finset.univ
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  have hx : 1 < bound := by
    obtain ⟨x, hx⟩ := hnt
    exact (Fintype.one_lt_card_iff_nontrivial.mpr hx).trans_le (domainCard_le_max x)
  have hQuery (b : F.space.Point) : liftQuery F (oracle K) b = true ↔ b ∈ liftingSet F K :=
    bounded_lifting_iff F K (oracle K) bound (ho K) b (LiftingQueries.fibersSmaller F hnt hq b)
  split
  · rename_i h
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp h
    obtain ⟨a, ha, _⟩ := (hQuery b).mp hb
    exact ⟨a, ha⟩
  · rename_i hAny
    have hfail (b : F.space.Point) (hb : b ∈ seeds) : liftQuery F (oracle K) b ≠ true :=
      fun h => hAny (List.any_eq_true.mpr ⟨b, hb, h⟩)
    split
    · rename_i hEmpty
      intro hs
      obtain ⟨b, hb⟩ := hasLift_of_quotientImage F K hcontains hs
      have e := (point_subsingleton F.space.toPrimeSpace hEmpty).elim b 0
      exact hfail 0 (by simp [seeds, MembershipQuerySpec.seeds]) ((hQuery 0).mpr (e ▸ hb))
    · have hfAll : seedsFull F oracle K = false := by
        cases e : seedsFull F oracle K
        · rfl
        · exact False.elim (hfail 0 (by simp [seeds, MembershipQuerySpec.seeds])
            (List.all_eq_true.mp e 0 (by simp [MembershipQuerySpec.seeds])))
      obtain ⟨J, hpath, hterm, hd, hJn, hJc, hLift, ⟨b, hb, hmiss⟩, hrestore⟩ :=
        (weakeningLoopCorrect I f F oracle hnt hq ho hc hn).2 hfAll
      have hJrows := descendant_rows hd hrows
      obtain ⟨root, hu, hdef⟩ := deficient_component J F I.nonemptyDomain hJrows b hmiss
      let s := componentSupport J root
      let C := scopeComponent J root
      let G := restrictFamily F (fun x : s => x.val)
      let g : DomainOperations (fun x : s => D x.val) m := fun x => f x.val
      let AC : AmbientTableInstance (fun x : s => D x.val) :=
        ⟨C, inferInstance, fun x => I.finiteDomain x.val, fun x => I.nonemptyDomain x.val⟩
      have hcon := component_scope_connected J root hu
      have ⟨hCyc, hIrr, hAll⟩ := component_ambient_certificates I f J root hJn hd hcy hirr hrows hSD
      have hRestore := component_single_restoration J root F I.nonemptyDomain hJn hrestore
      have ⟨hComp, hDummy⟩ := component_copies J root f hJn I.nonemptyDomain hJc
      have hSub := hLift.trans (restrict_lifting_component J root F I.nonemptyDomain hJrows)
      have hp : liftingSet G C ≠ Set.univ := fun h => hdef (h ▸ Set.mem_univ b)
      refine ⟨J, hpath, hterm, root, b, hu, hb, hcon, hCyc, hIrr, hAll, hRestore, hdef, ?_⟩
      let cut : Set G.space.Point :=
          if C.LinkedSpec then linkedCut (P := G.space.toPrimeSpace) (learnLinked G (componentOracle s) C)
            else nonlinkedCut G (groupQuotients (fun x => (G.quotients x).space)
              F.space.validArity.1)
              (learnNonlinked G (groupQuotients (fun x => (G.quotients x).space)
                F.space.validArity.1) (componentOracle s) C)
      change cut = liftingSet G C ∧ liftingSet F K ⊆ cut ∧
        (cut = ∅ ∨ ∃ E : AffineSubset F.space.toPrimeSpace, affinePoints E = cut ∧ 0 < codimension E)
      have hCut : cut = liftingSet G C := by
        by_cases hLinked : C.LinkedSpec
        · have hgQuery (t : G.space.Point) :=
            bounded_lifting_iff G C (componentOracle s C) bound (hco s C) t
              (caps_bounded_on_support bound domainCard_le_max hx G (fun x => hq x.val) t)
          have hR := (linked_recovery AC g G _ hgQuery ⟨hf.1, fun x => hf.2 x.val⟩ hComp
            hLinked hCyc hIrr (fun x => hfree x.val) hDummy (fun x => hleast x.val)
            hAll hRestore hp).1
          exact (if_pos hLinked).trans hR
        · let P := groupQuotients (fun x : s => (F.quotients x.val).space) F.space.validArity.1
          have hR := semantic_nonlinked_recovery (W := ↥s) (E := fun x => D x.val)
            (B := domainAlgebras g) G P C (componentOracle s) bound
            hComp hcon hCyc hLinked (ambient_bound_support s) (hco s)
          exact (if_neg hLinked).trans hR
      have hDec := cut_decreases hp (LiftingQueries.liftingAffine G C hComp).1
      refine ⟨hCut, ?_, ?_⟩
      · exact hCut.symm ▸ hSub
      · exact hCut.symm ▸ hDec

end SemanticRound


section ExplicitRound

open ExplicitCSPTablesSpec (explicitTableDecidableEq)
open LinkedDeficiencyFieldEnlargementSpec (allWeakened)
open private mem_reachRounds_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents

variable {V : Type v} {D : V → Type u} [Fintype V] [LinearOrder V]
  [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}

private theorem runWeakening_eq (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (termination : WellFounded (explicitWeakening order F oracle))
    (ts : List (ExplicitTable D)) :
    runWeakening order F oracle termination ts =
      match nextExplicit f order F oracle ts with
      | none => ts
      | some js => runWeakening order F oracle termination js := by
  unfold runWeakening
  rw [WellFounded.fix_eq]
  split
  · rename_i h
    rw [h]
  · rename_i js h
    conv_rhs => rw [h]

private theorem runWeakening_invariants (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (termination : WellFounded (explicitWeakening order F oracle)) (ts : List (ExplicitTable D))
    (hn : (explicitTableInstance ts).Normalized)
    (hc : (explicitTableInstance ts).CompatibleSpec (domainAlgebras f))
    (hf : (MembershipQuerySpec.seeds F.space.toPrimeSpace).all (liftQuery F (oracle ts)) = false) :
    let js := runWeakening order F oracle termination ts
    nextExplicit f order F oracle js = none ∧
      (explicitTableInstance ts).Descendant (explicitTableInstance js) ∧
      (explicitTableInstance js).Normalized ∧
      (explicitTableInstance js).CompatibleSpec (domainAlgebras f) ∧
      (MembershipQuerySpec.seeds F.space.toPrimeSpace).all (liftQuery F (oracle js)) = false := by
  dsimp only
  induction ts using termination.induction with
  | h ts ih =>
    rw [runWeakening_eq f order F oracle termination]
    cases h : nextExplicit f order F oracle ts with
    | none =>
      exact ⟨h, fun T hT => ⟨T, hT, Finset.Subset.rfl, fun _ hr => hr⟩, hn, hc, hf⟩
    | some ks =>
      obtain ⟨k, rfl, hk⟩ := nextExplicit_some f order F oracle _ _ h
      obtain ⟨hStop, hDesc, hNorm, hComp, hFail⟩ := ih _ h
        (explicit_replacement_normalized f order ts k hn)
        (explicit_replacement_compatible f order ts k hc) hk
      have hd : (explicitTableInstance ts).Descendant
          (explicitTableInstance (runWeakening order F oracle termination
            (replaceExplicit f order ts k))) := by
        intro Q hQ
        obtain ⟨T, hT, hWeak⟩ := hDesc Q hQ
        obtain ⟨R, hR, hWeak'⟩ := explicit_replacement_descendant f order ts k T hT
        exact ⟨R, hR, Table.weakens_trans hWeak' hWeak⟩
      exact ⟨hStop, hd, hNorm, hComp, hFail⟩

private theorem terminal_full_restoration (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (ts : List (ExplicitTable D))
    (hQuery : ∀ ks b, liftQuery F (oracle ks) b = true ↔ b ∈ liftingSet F (explicitTableInstance ks))
    (hc : (explicitTableInstance ts).CompatibleSpec (domainAlgebras f))
    (hTerminal : nextExplicit f order F oracle ts = none) :
    ∀ k : (explicitTableInstance ts).Index,
      liftingSet F ((explicitTableInstance ts).replaceByWeakeningsSpec (domainAlgebras f) k) =
        Set.univ := by
  intro k
  let i : Fin ts.length := ⟨k.val, by simpa [explicitTableInstance] using k.isLt⟩
  let ks := replaceExplicit f order ts i
  have hi : instanceIndex ts i = k := Fin.ext rfl
  have hFull := (seedsFull_iff F (fun _ => oracle ks) (explicitTableInstance ks)
    (hQuery ks) (explicit_replacement_compatible f order ts i hc)).mp
    (nextExplicit_none f order F oracle ts hTerminal i)
  have he := explicit_replacement_solutions f order ts i
  rw [hi] at he
  change (explicitTableInstance ks).solutionsSpec = _ at he
  simpa only [liftingSet, he] using hFull

private theorem uses_iff (ts : List (ExplicitTable D)) (x : V) :
    uses ts x = true ↔ (explicitTableInstance ts).UsedSpec x := by
  unfold uses
  rw [List.any_eq_true]
  constructor
  · rintro ⟨T, hT, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hT
    refine ⟨instanceIndex ts i, ?_⟩
    rw [table_instanceIndex]
    change ts[i] = T at hi
    rw [hi]
    exact of_decide_eq_true hx
  · rintro ⟨i, hi⟩
    let k : Fin ts.length := ⟨i.val, by simpa [explicitTableInstance] using i.isLt⟩
    have e : instanceIndex ts k = i := Fin.ext rfl
    rw [← e, table_instanceIndex] at hi
    exact ⟨ts[k], List.getElem_mem _, decide_eq_true hi⟩

private theorem scopeEdge_iff (ts : List (ExplicitTable D)) (x y : V) :
    scopeEdge ts x y = true ↔ (explicitTableInstance ts).scopeGraphSpec.Adj x y := by
  unfold scopeEdge
  rw [Bool.and_eq_true, List.any_eq_true]
  simp only [bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, T, hT, hx, hy⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hT
    change ts[i] = T at hi
    refine ⟨hne, ⟨instanceIndex ts i, ?_, ?_⟩⟩
    all_goals rw [table_instanceIndex, hi]; assumption
  · rintro ⟨hne, ⟨e⟩⟩
    let i : Fin ts.length := ⟨e.index.val, by simpa [explicitTableInstance] using e.index.isLt⟩
    have hi : instanceIndex ts i = e.index := Fin.ext rfl
    have hx := e.left
    have hy := e.right
    rw [← hi, table_instanceIndex] at hx hy
    exact ⟨hne, ts[i], List.getElem_mem _, hx, hy⟩

private theorem reachedScope_iff (ts : List (ExplicitTable D)) (r x : V) :
    x ∈ reachedScope ts r ↔ (explicitTableInstance ts).scopeGraphSpec.Reachable r x := by
  unfold reachedScope
  rw [mem_reachRounds_iff _ _ (scopeEdge_iff ts)]
  constructor
  · rintro ⟨p, _⟩
    exact p.reachable.symm
  · intro h
    obtain ⟨p, hp⟩ := h.symm.exists_isPath
    exact ⟨p, hp.length_lt.le⟩

private theorem explicitPart_eq (ts : List (ExplicitTable D)) (r : V) :
    explicitTableInstance (explicitPart ts r) = componentPart (explicitTableInstance ts) r := by
  change TableInstance.mk ((ts.filter (inComponent ts r)).map ExplicitTable.toTable) =
    TableInstance.mk ((ts.map ExplicitTable.toTable).filter _)
  congr 1
  rw [List.filter_map]
  apply congrArg (fun p : ExplicitTable D → Bool => (ts.filter p).map ExplicitTable.toTable)
  funext T
  apply decide_eq_decide.mpr
  exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => reachedScope_iff ts r x

private theorem copyExplicit_toTable (ts : List (ExplicitTable D)) (i : Fin ts.length)
    (h : ts[i].scope ⊆ LinkedComponentsSpec.retained (explicitTableInstance ts)) :
    (copyExplicit ts[i] _ h).toTable =
      LinkedComponentsSpec.retainedTable (explicitTableInstance ts) (instanceIndex ts i) := by
  classical
  let I := explicitTableInstance ts
  let k := instanceIndex ts i
  let s := LinkedComponentsSpec.retained I
  let T := ts[i]
  let p := T.scope.subtype (· ∈ s)
  have reindex {Q : Table D} (hQ : Q.scope ⊆ s) :
      ({ scope := Q.scope.subtype (· ∈ s),
         rows := {q | (fun j : Q.scope =>
           q ⟨⟨j.val, hQ j.property⟩, Finset.mem_subtype.mpr j.property⟩) ∈ Q.rows} } :
        Table (fun x : s => D x.val)) =
      { scope := Q.scope.subtype (· ∈ s),
        rows := {q | ∃ r ∈ Q.rows, (fun j : Q.scope.subtype (· ∈ s) =>
          r ⟨j.val.val, Finset.mem_subtype.mp j.property⟩) = q} } := by
    congr 1
    ext q
    constructor
    · intro hq
      exact ⟨_, hq, by funext j; rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have he : (I.table k) = T.toTable := table_instanceIndex ts i
  have hS : (I.table k).scope ⊆ s :=
    fun x hx => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩
  unfold LinkedComponentsSpec.retainedTable
  change _ = Table.mk ((I.table k).scope.subtype (· ∈ s))
    {q : ScopeTuple (fun x : s => D x.val) ((I.table k).scope.subtype (· ∈ s)) |
      (fun j : (I.table k).scope =>
        q ⟨⟨j.val, hS j.property⟩, Finset.mem_subtype.mpr j.property⟩) ∈ (I.table k).rows}
  rw [reindex hS, he]
  let restrictRow : ScopeTuple D T.scope → ScopeTuple (fun x : s => D x.val) p :=
    fun r j => r ⟨j.val.val, Finset.mem_subtype.mp j.property⟩
  change Table.mk p (↑(T.rows.image restrictRow)) = Table.mk p (restrictRow '' T.toTable.rows)
  rw [Finset.coe_image]
  rfl

private theorem relabelExplicit_correct (ts : List (ExplicitTable D))
    (h : ∀ T ∈ ts, T.scope.Nonempty) :
    explicitTableInstance (relabelExplicit ts) =
      LinkedComponentsSpec.normalized (explicitTableInstance ts) := by
  classical
  let I := explicitTableInstance ts
  have hf : (List.finRange I.constraints.length).filter
      (fun k => decide (I.table k).scope.Nonempty) = List.finRange I.constraints.length := by
    apply List.filter_eq_self.mpr
    intro k _
    let i : Fin ts.length := ⟨k.val, by simpa [I, explicitTableInstance] using k.isLt⟩
    have e : instanceIndex ts i = k := Fin.ext rfl
    exact decide_eq_true (e ▸ (table_instanceIndex ts i).symm ▸ h ts[i] (List.getElem_mem _))
  change TableInstance.mk ((relabelExplicit ts).map ExplicitTable.toTable) =
    TableInstance.mk (((List.finRange I.constraints.length).filter _).map _)
  rw [hf]
  congr 1
  apply List.ext_getElem
  · simp only [I, explicitTableInstance, List.length_map, List.length_finRange, relabelExplicit]
    exact List.length_pmap
  · intro n hn hn'
    simp only [relabelExplicit, List.getElem_map, List.getElem_pmap, List.getElem_finRange]
    exact copyExplicit_toTable ts ⟨n, by simpa [relabelExplicit, List.length_pmap] using hn⟩ _

private theorem explicitComponent_correct (ts : List (ExplicitTable D)) (root : V)
    (P : ∀ s : Finset V, TableInstance (fun x : s => D x.val) → Prop) :
    P (usedComponent ts root) (explicitTableInstance (componentRows ts root)) ↔
      P (componentSupport (explicitTableInstance ts) root) (scopeComponent (explicitTableInstance ts) root) := by
  have h : ∀ T ∈ explicitPart ts root, T.scope.Nonempty := by
    intro T hT
    exact (of_decide_eq_true (List.mem_filter.mp hT).2).1
  let E := explicitTableInstance (explicitPart ts root)
  let K := componentPart (explicitTableInstance ts) root
  change P (LinkedComponentsSpec.retained E) (explicitTableInstance (relabelExplicit (explicitPart ts root))) ↔
    P (LinkedComponentsSpec.retained K) (LinkedComponentsSpec.normalized K)
  have he : explicitTableInstance (relabelExplicit (explicitPart ts root)) =
      LinkedComponentsSpec.normalized E := relabelExplicit_correct _ h
  rw [he]
  exact Iff.of_eq (congrArg (fun (L : TableInstance D) =>
    P (LinkedComponentsSpec.retained L) (LinkedComponentsSpec.normalized L)) (explicitPart_eq ts root))

private theorem linkedTest_iff {W : Type v} {E : W → Type u} [DecidableEq W] [Fintype W]
    [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)] (ts : List (ExplicitTable E)) :
    linkedTest ts = true ↔ (explicitTableInstance ts).LinkedSpec := by
  change _ ↔ (explicitTableInstance ts).Linked
  unfold linkedTest
  rw [decide_eq_true_eq, TableInstance.linked_iff_value_reachable]
  apply forall₂_congr
  intro x a
  apply forall_congr'
  intro b
  rw [LinkedComponents.componentBlocksCorrect, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

end ExplicitRound

section FiniteCorrectness

open LinkedDeficiencyFieldEnlargementSpec (allWeakened)

set_option maxHeartbeats 850000 in
theorem finiteRoundCorrect : LearningSpec.finiteRoundCorrect.{u, v} := by
  classical
  intro V D _ _ _ _ m ts f order F oracle componentOracle termination hDom
  dsimp only
  intro hf hc hcy hirr hn hrows hfree hleast hq hnt hcontains hSD ho hco
  let I := explicitTableInstance ts
  let AI : AmbientTableInstance D := ⟨I, inferInstance, fun _ => inferInstance, hDom⟩
  let bound := maxDomain (D := D) fun _ => Finset.univ
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  have hx : 1 < bound := by
    obtain ⟨x, hx⟩ := hnt
    exact (Fintype.one_lt_card_iff_nontrivial.mpr hx).trans_le (domainCard_le_max x)
  have hQuery (ks : List (ExplicitTable D)) (b : F.space.Point) :
      liftQuery F (oracle ks) b = true ↔ b ∈ liftingSet F (explicitTableInstance ks) :=
    bounded_lifting_iff F _ (oracle ks) bound (ho ks) b (LiftingQueries.fibersSmaller F hnt hq b)
  have hReject : liftingSet F I = ∅ → ¬ I.SolvableSpec := by
    intro hE hs
    exact Set.not_nonempty_empty (hE ▸ hasLift_of_quotientImage F I hcontains hs)
  unfold runRound
  dsimp only
  split
  · rename_i h
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp h
    obtain ⟨a, ha, _⟩ := (hQuery ts b).mp hb
    exact ⟨a, ha⟩
  · rename_i hAny
    have hfail (b : F.space.Point) (hb : b ∈ seeds) : liftQuery F (oracle ts) b ≠ true :=
      fun h => hAny (List.any_eq_true.mpr ⟨b, hb, h⟩)
    split
    · rename_i hEmpty
      intro hs
      obtain ⟨b, hb⟩ := hasLift_of_quotientImage F I hcontains hs
      have e := (point_subsingleton F.space.toPrimeSpace (Fintype.card_eq_zero_iff.mp hEmpty)).elim b 0
      exact hfail 0 (by simp [seeds, MembershipQuerySpec.seeds]) ((hQuery ts 0).mpr (e ▸ hb))
    · have hfAll : seeds.all (liftQuery F (oracle ts)) = false := by
        cases e : seeds.all (liftQuery F (oracle ts))
        · rfl
        · exact False.elim (hfail 0 (by simp [seeds, MembershipQuerySpec.seeds])
            (List.all_eq_true.mp e 0 (by simp [seeds, MembershipQuerySpec.seeds])))
      let js := runWeakening order F oracle termination ts
      let J := explicitTableInstance js
      obtain ⟨hStop, hDesc, hNorm, hComp, hFail⟩ :=
        runWeakening_invariants f order F oracle termination ts hn hc hfAll
      have hLift : liftingSet F I ⊆ liftingSet F J := descendant_lifting_mono F hDesc
      have hJrows := descendant_rows hDesc hrows
      have hRestoreJ := terminal_full_restoration f order F oracle js hQuery hComp hStop
      obtain ⟨b₀, hSeed₀, hMiss₀⟩ :=
        missingSeed F (fun _ => oracle js) J (hQuery js) hFail
      split
      · rename_i hnFind
        have ha := List.find?_eq_none.mp hnFind b₀ hSeed₀
        have hn : liftQuery F (oracle js) b₀ = false :=
          Bool.eq_false_iff.mpr (fun h => hMiss₀ ((hQuery js b₀).mp h))
        rw [hn] at ha
        exact ha rfl
      · rename_i b hb
        have hmiss : b ∉ liftingSet F J := by
          intro hm
          have ha := List.find?_some hb
          change (!liftQuery F (oracle js) b) = true at ha
          rw [(hQuery js b).mpr hm] at ha
          exact Bool.false_ne_true ha
        have hCQuery (r : V) (t : F.space.Point) :
            liftQuery (restrictFamily F (fun x : usedComponent js r => x.val))
              (componentOracle _ (componentRows js r)) t = true ↔
            t ∈ liftingSet (restrictFamily F (fun x : usedComponent js r => x.val))
              (explicitTableInstance (componentRows js r)) :=
          by
            let s := usedComponent js r
            let cs := componentRows js r
            let G := restrictFamily F (fun x : s => x.val)
            exact bounded_lifting_iff G (explicitTableInstance cs) (componentOracle s cs) bound
              (hco s cs) t (caps_bounded_on_support bound domainCard_le_max hx G (fun x => hq x.val) t)
        have hRealizes (r : V) :
            b ∈ liftingSet (restrictFamily F (fun x : usedComponent js r => x.val))
              (explicitTableInstance (componentRows js r)) ↔
            b ∈ liftingSet (restrictFamily F (fun x : componentSupport J r => x.val))
              (scopeComponent J r) :=
          explicitComponent_correct js r (fun s C => b ∈ liftingSet
            (restrictFamily F (fun x : s => x.val)) C)
        split
        · rename_i hNone
          obtain ⟨r, hUses, hDef⟩ := deficient_component J F hDom hJrows b hmiss
          unfold findDeficient at hNone
          have ha := List.find?_eq_none.mp hNone r (by simp)
          have hn := Bool.eq_false_iff.mpr (fun h => hDef ((hRealizes r).mp ((hCQuery r b).mp h)))
          apply ha
          rw [(uses_iff js r).mpr hUses, hn]
          rfl
        · rename_i root hRoot
          let s := usedComponent js root
          let cs := componentRows js root
          let C := explicitTableInstance cs
          let G := restrictFamily F (fun x : s => x.val)
          let g : DomainOperations (fun x : s => D x.val) m := fun x => f x.val
          let AC : AmbientTableInstance (fun x : s => D x.val) :=
            ⟨C, inferInstance, fun x => AI.finiteDomain x.val, fun x => hDom x.val⟩
          have hTest := List.find?_some hRoot
          change (uses js root && !liftQuery G (componentOracle s cs) b) = true at hTest
          rw [Bool.and_eq_true] at hTest
          have hUsed := (uses_iff js root).mp hTest.1
          have hDef : b ∉ liftingSet G C := by
            intro hm
            have h := hTest.2
            rw [(hCQuery root b).mpr hm] at h
            exact Bool.false_ne_true h
          have hp : liftingSet G C ≠ Set.univ := fun e => hDef (e ▸ Set.mem_univ b)
          have hSub : liftingSet F I ⊆ liftingSet G C :=
            hLift.trans ((explicitComponent_correct js root (fun s C => liftingSet F J ⊆
              liftingSet (restrictFamily F (fun x : s => x.val)) C)).mpr
              (restrict_lifting_component J root F hDom hJrows))
          have hCon : C.ScopeConnectedSpec :=
            (explicitComponent_correct js root (fun _ C => C.ScopeConnectedSpec)).mpr
              (component_scope_connected J root hUsed)
          have hCopies : C.CompatibleSpec (domainAlgebras g) ∧
              ∀ k : C.Index, ∀ i : (C.table k).scope, ¬ (C.table k).DummySpec i :=
            (explicitComponent_correct js root (fun s C =>
              C.CompatibleSpec (fun x => domainAlgebras f x.val) ∧
                ∀ k : C.Index, ∀ i : (C.table k).scope, ¬ (C.table k).DummySpec i)).mpr
              (component_copies J root f hNorm hDom hComp)
          have hCert : C.CycleConsistentSpec ∧ CrucialInstanceSpec.supportedIncidenceIrreducible C ∧
              (allWeakened C g).SubdirectSolutionsSpec :=
            (explicitComponent_correct js root (fun s C =>
              C.CycleConsistentSpec ∧ CrucialInstanceSpec.supportedIncidenceIrreducible C ∧
                (allWeakened C (fun x : s => f x.val)).SubdirectSolutionsSpec)).mpr
              (component_ambient_certificates AI f J root hNorm hDesc hcy hirr hrows hSD)
          have hRestore : ∀ k : C.Index, liftingSet G (C.replaceByWeakeningsSpec (domainAlgebras g) k) =
              Set.univ :=
            (explicitComponent_correct js root (fun s C =>
              ∀ k : C.Index, liftingSet (restrictFamily F (fun x : s => x.val))
                (C.replaceByWeakeningsSpec (fun x => domainAlgebras f x.val) k) = Set.univ)).mpr
              (component_single_restoration J root F hDom hNorm hRestoreJ)
          have hCutEmpty (h : liftingSet G C = ∅) : ¬ I.SolvableSpec :=
            hReject (Set.eq_empty_iff_forall_notMem.mpr (fun b hb => (h ▸ hSub hb : b ∈ ∅)))
          split
          · rename_i hLinked
            let q := liftQuery G (componentOracle s cs)
            let out := ((MembershipQuerySpec.recoveryProgram F.space.toPrimeSpace).run q).1
            have hR := linked_recovery AC g G q (hCQuery root)
              ⟨hf.1, fun x => hf.2 x.val⟩ hCopies.1 ((linkedTest_iff cs).mp hLinked)
              hCert.1 hCert.2.1 (fun x => hfree x.val) hCopies.2 (fun x => hleast x.val)
              hCert.2.2 hRestore hp
            change linkedCut out = liftingSet G C ∧
              (∀ row, out = some row → isAffineOfCodimension row.points 1) at hR
            change resultCorrect F I (match out with
              | none => .reject
              | some row => .linked row)
            cases e : out with
            | none =>
              have hn := hR.1
              rw [e] at hn
              exact hCutEmpty hn.symm
            | some row =>
              have hr := hR.1
              rw [e] at hr
              change row.points = liftingSet G C at hr
              exact ⟨hr ▸ hSub, hR.2 row e⟩
          · rename_i hNotLinked
            let P := componentProduct F s
            let out := recoverNonlinked F s cs (componentOracle s cs)
            have hLink : ¬ C.LinkedSpec := fun h => hNotLinked ((linkedTest_iff cs).mpr h)
            have hR := nonlinked_recovery (W := ↥s) (E := fun x => D x.val)
              (B := domainAlgebras g) G P cs (componentOracle s cs) bound hCopies.1 hCon
                hCert.1 hLink (ambient_bound_support s) (hco s cs)
            change nonlinkedCut G P out = liftingSet G C at hR
            change resultCorrect F I (nonlinkedResult F s out)
            cases e : out with
            | none =>
              rw [e] at hR
              exact hCutEmpty hR.symm
            | some rows =>
              rw [e] at hR
              change liftingSet F I ⊆ nonlinkedCut G P (some rows) ∧
                (nonlinkedCut G P (some rows) = ∅ ∨ ∃ E : AffineSubset F.space.toPrimeSpace,
                  affinePoints E = nonlinkedCut G P (some rows) ∧ 0 < codimension E)
              rw [hR]
              exact ⟨hSub, cut_decreases hp (LiftingQueries.liftingAffine G C hCopies.1).1⟩

end FiniteCorrectness

end TopicsUA.CSP.Affine
