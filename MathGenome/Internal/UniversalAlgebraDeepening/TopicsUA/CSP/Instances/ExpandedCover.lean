import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.ExpandedCover
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks

namespace TopicsUA.CSP

universe s u v w

open TableInstance

abbrev IsExpandedCover : ExpandedCoverSpec.expandedCoverType.{u, v, w} :=
  fun {_ _ _} I parent J => ExpandedCoverSpec.expandedCover I parent J

abbrev IsAlgebraExpandedCover : ExpandedCoverSpec.algebraExpandedCoverType.{s, u, v, w} :=
  fun {_ _ _ _} I parent J A B => ExpandedCoverSpec.algebraExpandedCover I parent J A B

abbrev coverIncidenceGraph : ExpandedCoverSpec.incidenceGraphType.{u, w} :=
  fun {_ _} J => ExpandedCoverSpec.incidenceGraph J

abbrev IsTreeCover : ExpandedCoverSpec.treeCoverType.{u, v, w} :=
  fun {_ _ _} I parent J => ExpandedCoverSpec.treeCover I parent J

variable {V : Type v} {W : Type w} {D : V → Type u}
variable {I : TableInstance D} {parent : W → V}
variable {J : TableInstance (fun x => D (parent x))}

theorem treeCover_isExpandedCover (h : IsTreeCover I parent J) :
    IsExpandedCover I parent J := by
  intro k
  obtain ⟨l, hi, hinj, hrows⟩ := h.1 k
  exact Or.inl ⟨fun _ _ he => hinj.1 (Subtype.ext he), l, hi, fun r hr => (hrows r).mp hr⟩

theorem expandedCover_lift_solution (h : IsExpandedCover I parent J)
    (a : I.Assignment) (ha : a ∈ I.solutions) :
    (fun x => a (parent x)) ∈ J.solutions := by
  intro k
  rcases h k with ⟨_, l, hs, hrows⟩ | ⟨_, hd⟩
  · exact hrows (fun i => a i.val) (ha l)
  · exact hd a

private theorem exists_assignment (hne : ∀ x, Nonempty (D x)) (x : V) (a : D x) :
    ∃ t : ∀ y, D y, t x = a := by
  classical
  exact ⟨Function.update (fun y => (hne y).some) x a, Function.update_self x a _⟩

private theorem expandedCover_arcConsistent (hne : ∀ x, Nonempty (D x))
    (h : IsExpandedCover I parent J) (hi : I.ArcConsistent) : J.ArcConsistent := by
  intro k
  apply (J.table k).subdirect_iff.mpr
  intro i a
  rcases h k with ⟨_, l, hs, hrows⟩ | ⟨_, hd⟩
  · obtain ⟨r, hr, he⟩ := (I.table l).subdirect_iff.mp (hi l) ⟨parent i.val, hs i⟩ a
    exact ⟨ExpandedCoverSpec.copyRow parent hs r, hrows r hr, he⟩
  · obtain ⟨t, ht⟩ := exists_assignment hne (parent i.val) a
    exact ⟨fun j => t (parent j.val), hd t, ht⟩

private theorem rel_cast_start {x y z : V} (h : x = y) (p : I.Walk y z) (a : D x) (b : D z) :
    (cast (congrArg (fun t => I.Walk t z) h.symm) p).rel a b ↔ p.rel (h ▸ a) b := by
  subst y
  rfl

private theorem rel_cast_end {x y z : V} (h : y = z) (p : I.Walk x y) (a : D x) (b : D y) :
    (cast (congrArg (I.Walk x) h) p).rel a (h ▸ b) ↔ p.rel a b := by
  subst z
  rfl

private theorem transport_back {x y : V} (h : x = y) (a : D x) :
    (h.symm ▸ (h ▸ a : D y) : D x) = a := by
  subst y
  rfl

private theorem assignment_at_eq (a : ∀ x, D x) {x y : V} (h : x = y) :
    a y = (h ▸ a x) := by
  subst y
  rfl

private theorem exists_parent_walk (hne : ∀ x, Nonempty (D x))
    (h : IsExpandedCover I parent J) {x y : W} (p : J.Walk x y) :
    ∃ q : I.Walk (parent x) (parent y), ∀ a b, q.rel a b → p.rel a b := by
  induction p with
  | nil => exact ⟨.nil, fun _ _ h => h⟩
  | @cons x y z e p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases h e.index with ⟨_, l, hs, hrows⟩ | ⟨he, hd⟩
    · let f : I.Step (parent x) (parent y) := ⟨l, hs ⟨x, e.left⟩, hs ⟨y, e.right⟩⟩
      refine ⟨.cons f q, ?_⟩
      rintro a c ⟨b, ⟨r, hr, ha, hb⟩, htail⟩
      exact ⟨b, ⟨ExpandedCoverSpec.copyRow parent hs r, hrows r hr, ha, hb⟩, hq b c htail⟩
    · have hxy := he ⟨x, e.left⟩ ⟨y, e.right⟩
      refine ⟨cast (congrArg (fun t => I.Walk t (parent z)) hxy.symm) q, ?_⟩
      intro a c hac
      obtain ⟨t, ht⟩ := exists_assignment hne (parent x) a
      have ht' : t (parent y) = (hxy ▸ a) := by rw [assignment_at_eq t hxy, ht]
      exact ⟨(hxy ▸ a : D (parent y)), ⟨fun j => t (parent j.val), hd t, ht, ht'⟩,
        hq _ c ((rel_cast_start hxy q a c).mp hac)⟩

theorem expandedCover_sameParent_walk (hne : ∀ x, Nonempty (D x))
    (h : IsExpandedCover I parent J) (hi : I.CycleConsistent)
    {x y : W} (p : J.Walk x y) (he : parent x = parent y) (a : D (parent x)) :
    p.rel a (he ▸ a) := by
  obtain ⟨q, hq⟩ := exists_parent_walk hne h p
  have hdiag := hi.2 (parent x) (cast (congrArg (I.Walk (parent x)) he.symm) q) a
  apply hq a _ ((rel_cast_end he.symm q a (he ▸ a)).mp ?_)
  rw [transport_back he a]
  exact hdiag

theorem expandedCover_cycleConsistent (hne : ∀ x, Nonempty (D x))
    (h : IsExpandedCover I parent J) (hi : I.CycleConsistent) : J.CycleConsistent :=
  ⟨expandedCover_arcConsistent hne h hi.1, fun _ p a =>
    expandedCover_sameParent_walk hne h hi p rfl a⟩

private theorem projection_table_origin {X : Type*} {E : X → Type u}
    {K : TableInstance E} (P : K.ProjectionInstance) (k : P.toInstance.Index) :
    ∃ c ∈ P.occurrences, c.table = P.toInstance.table k :=
  List.mem_map.mp (List.get_mem (l := P.occurrences.map ProjectedOccurrence.table) k)

private theorem projection_table_index {X : Type*} {E : X → Type u}
    {K : TableInstance E} (P : K.ProjectionInstance)
    {c : K.ProjectedOccurrence P.retained} (hc : c ∈ P.occurrences) :
    ∃ k : P.toInstance.Index, P.toInstance.table k = c.table :=
  List.mem_iff_get.mp (List.mem_map.mpr ⟨c, hc, rfl⟩)

private theorem expandedCover_project (h : IsExpandedCover I parent J)
    (P : J.ProjectionInstance) :
    IsExpandedCover I (fun x : P.retained => parent x.val) P.toInstance := by
  intro k
  obtain ⟨c, _, hc⟩ := projection_table_origin P k
  rw [← hc]
  rcases h c.parent with ⟨hi, l, hs, hrows⟩ | ⟨he, hd⟩
  · let embed (i : c.scope) : (J.table c.parent).scope := ⟨i.val.val, c.included i⟩
    refine Or.inl ⟨fun i j hij => ?_, l, fun i => hs (embed i), fun r hr => ?_⟩
    · have h' : embed i = embed j := hi hij
      have he : i.val.val = j.val.val :=
        congrArg (fun x : (J.table c.parent).scope => x.val) h'
      exact Subtype.ext (Subtype.ext he)
    · exact ⟨ExpandedCoverSpec.copyRow parent hs r, hrows r hr, fun _ => rfl⟩
  · exact Or.inr ⟨fun i j => he ⟨i.val.val, c.included i⟩ ⟨j.val.val, c.included j⟩,
      fun a => ⟨fun i => a (parent i.val), hd a, fun _ => rfl⟩⟩

private theorem walk_of_scope_reachable {X : Type*} {E : X → Type u}
    {K : TableInstance E} {x y : X} (h : K.scopeGraph.Reachable x y) :
    Nonempty (K.Walk x y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨.nil⟩
  | cons e p ih =>
    obtain ⟨q⟩ := ih
    obtain ⟨f⟩ := e.2
    exact ⟨.cons f q⟩

/-- The parent occurrence on the image of the cover scope implies the cover table. -/
private def ParentConsequence (k : J.Index) (l : I.Index) : Prop :=
  ∃ hs : ∀ i : (J.table k).scope, parent i.val ∈ (I.table l).scope,
    ∀ r ∈ (I.table l).rows, ExpandedCoverSpec.copyRow parent hs r ∈ (J.table k).rows

section ParentProjection

variable [Fintype W]

private noncomputable def parentNames (parent : W → V) : Finset V := by
  classical
  exact Finset.univ.image parent

private noncomputable def parentName (parent : W → V) (x : W) : parentNames parent :=
  ⟨parent x, by
    classical
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩

private theorem parentName_surjective : Function.Surjective (parentName parent) := by
  classical
  intro y
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.property
  exact ⟨x, Subtype.ext hx⟩

private noncomputable def parentOccurrence {k : J.Index} {l : I.Index}
    (h : ParentConsequence (J := J) (I := I) (parent := parent) k l) :
    I.ProjectedOccurrence (parentNames parent) := by
  classical
  refine ⟨l, (J.table k).scope.image (parentName parent), ?_⟩
  intro i
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp i.property
  exact congrArg Subtype.val eq ▸ h.choose ⟨x, hx⟩

private theorem mem_parentOccurrence {k : J.Index} {l : I.Index}
    (h : ParentConsequence (J := J) (I := I) (parent := parent) k l)
    (x : (J.table k).scope) : parentName parent x.val ∈ (parentOccurrence h).scope := by
  classical
  exact Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩

private theorem parentOccurrence_preimage {k : J.Index} {l : I.Index}
    (h : ParentConsequence (J := J) (I := I) (parent := parent) k l)
    (y : (parentOccurrence h).scope) :
    ∃ x : (J.table k).scope, parentName parent x.val = y.val := by
  classical
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
  exact ⟨⟨x, hx⟩, he⟩

private theorem parentOccurrence_row {k : J.Index} {l : I.Index}
    (h : ParentConsequence (J := J) (I := I) (parent := parent) k l)
    (r : ScopeTuple (fun x : parentNames parent => D x.val) (parentOccurrence h).scope)
    (hr : r ∈ (parentOccurrence h).table.rows) :
    (fun i : (J.table k).scope => r ⟨parentName parent i.val, mem_parentOccurrence h i⟩) ∈
      (J.table k).rows := by
  obtain ⟨t, ht, eq⟩ := hr
  have he : (fun i : (J.table k).scope =>
      r ⟨parentName parent i.val, mem_parentOccurrence h i⟩) =
      ExpandedCoverSpec.copyRow parent h.choose t := by
    funext i
    exact (eq ⟨parentName parent i.val, mem_parentOccurrence h i⟩).symm
  rw [he]
  exact h.choose_spec t ht

private noncomputable def parentConsequences (I : TableInstance D) (parent : W → V)
    (J : TableInstance (fun x => D (parent x))) :
    Finset {p : J.Index × I.Index // ParentConsequence (parent := parent) p.1 p.2} := by
  classical
  exact Finset.univ

/-- Keep every parent variable represented among the retained copies and include every
parent projection that implies the corresponding cover occurrence. -/
private noncomputable def parentProjection (I : TableInstance D) (parent : W → V)
    (J : TableInstance (fun x => D (parent x))) : I.ProjectionInstance where
  retained := parentNames parent
  occurrences := (parentConsequences I parent J).toList.map
    (fun p => parentOccurrence p.property)

private theorem parentOccurrence_mem {k : J.Index} {l : I.Index}
    (h : ParentConsequence (J := J) (I := I) (parent := parent) k l) :
    parentOccurrence h ∈ (parentProjection I parent J).occurrences := by
  classical
  apply List.mem_map.mpr
  refine ⟨⟨(k, l), h⟩, Finset.mem_toList.mpr ?_, rfl⟩
  exact Finset.mem_univ _

local notation "K" =>
  (TableInstance.ProjectionInstance.toInstance I (parentProjection I parent J))

private theorem parentProjection_connected (h : IsExpandedCover I parent J)
    (hs : J.ScopeConnected) : (K).ScopeConnected := by
  change J.scopeGraph.Connected at hs
  change (K).scopeGraph.Connected
  have pushStep {x y : W} (e : J.Step x y) :
      (K).scopeGraph.Reachable (parentName parent x) (parentName parent y) := by
    by_cases he : parentName parent x = parentName parent y
    · exact he ▸ SimpleGraph.Reachable.rfl
    rcases h e.index with ⟨_, l, hc⟩ | ⟨heq, _⟩
    · obtain ⟨k, hk⟩ := projection_table_index _ (parentOccurrence_mem hc)
      have hx : parentName parent x ∈ ((K).table k).scope := by
        rw [hk]
        exact mem_parentOccurrence hc ⟨x, e.left⟩
      have hy : parentName parent y ∈ ((K).table k).scope := by
        rw [hk]
        exact mem_parentOccurrence hc ⟨y, e.right⟩
      exact SimpleGraph.Adj.reachable (G := (K).scopeGraph) ⟨he, ⟨⟨k, hx, hy⟩⟩⟩
    · exact False.elim (he (Subtype.ext (heq ⟨x, e.left⟩ ⟨y, e.right⟩)))
  have pushWalk {x y : W} (p : J.Walk x y) :
      (K).scopeGraph.Reachable (parentName parent x) (parentName parent y) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons e p ih => exact (pushStep e).trans ih
  refine { preconnected := ?_, nonempty := ?_ }
  · intro x y
    obtain ⟨i, rfl⟩ := parentName_surjective x
    obtain ⟨j, rfl⟩ := parentName_surjective y
    obtain ⟨p⟩ := walk_of_scope_reachable (hs.preconnected i j)
    exact pushWalk p
  · obtain ⟨i⟩ := hs.nonempty
    exact ⟨parentName parent i⟩

private abbrev copyValue {i : W} {x : parentNames parent}
    (h : parentName parent i = x) (a : D x.val) : D (parent i) :=
  cast (congrArg (fun t => D t.val) h.symm) a

private theorem row_at_copy {c : I.ProjectedOccurrence (parentNames parent)}
    (r : ScopeTuple (fun x : parentNames parent => D x.val) c.scope)
    {i : W} {x : parentNames parent} (h : parentName parent i = x)
    (hi : parentName parent i ∈ c.scope) (hx : x ∈ c.scope) :
    r ⟨parentName parent i, hi⟩ = copyValue h (r ⟨x, hx⟩) := by
  subst x
  rfl

private theorem parentProjection_lift_step {x y : parentNames parent} (e : (K).Step x y)
    {a : D x.val} {b : D y.val} (he : e.rel a b) :
    ∃ (i j : W) (hi : parentName parent i = x) (hj : parentName parent j = y)
      (f : J.Step i j), f.rel (copyValue hi a) (copyValue hj b) := by
  obtain ⟨c, hc, htable⟩ := projection_table_origin (parentProjection I parent J) e.index
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
  have hr : ∃ r ∈ ((K).table e.index).rows,
      ∃ (hx : x ∈ ((K).table e.index).scope) (hy : y ∈ ((K).table e.index).scope),
        r ⟨x, hx⟩ = a ∧ r ⟨y, hy⟩ = b := by
    obtain ⟨r, hr, hx, hy⟩ := he
    exact ⟨r, hr, e.left, e.right, hx, hy⟩
  rw [← htable] at hr
  obtain ⟨r, hr, hx, hy, ha, hb⟩ := hr
  obtain ⟨i, hi⟩ := parentOccurrence_preimage p.property ⟨x, hx⟩
  obtain ⟨j, hj⟩ := parentOccurrence_preimage p.property ⟨y, hy⟩
  refine ⟨i.val, j.val, hi, hj, ⟨p.val.1, i.property, j.property⟩, ?_⟩
  refine ⟨_, parentOccurrence_row p.property r hr, ?_, ?_⟩
  · exact (row_at_copy r hi (mem_parentOccurrence p.property i) hx).trans
      (congrArg (copyValue hi) ha)
  · exact (row_at_copy r hj (mem_parentOccurrence p.property j) hy).trans
      (congrArg (copyValue hj) hb)

private theorem copyValue_transport {i j : W} {x : parentNames parent}
    (hi : parentName parent i = x) (hj : parentName parent j = x)
    (a : D x.val) :
    ((show parent i = parent j from congrArg Subtype.val (hi.trans hj.symm)) ▸
        copyValue hi a : D (parent j)) =
      copyValue hj a := by
  rw [eqRec_eq_cast]
  exact cast_cast (congrArg (fun t => D t.val) hi.symm)
    (congrArg D (show parent i = parent j from congrArg Subtype.val (hi.trans hj.symm))) a

private theorem parentProjection_lift_walk (hne : ∀ x, Nonempty (D x))
    (h : IsExpandedCover I parent J) (hi : I.CycleConsistent) (hs : J.ScopeConnected)
    {x y : parentNames parent} (p : (K).Walk x y)
    (a : D x.val) (b : D y.val) (hp : p.rel a b)
    (i j : W) (hx : parentName parent i = x) (hy : parentName parent j = y) :
    ∃ q : J.Walk i j, q.rel (copyValue hx a) (copyValue hy b) := by
  -- Between two lifted steps, move to the next copy while keeping the parent value.
  have fiberWalk {x : parentNames parent} (i j : W)
      (hx : parentName parent i = x) (hy : parentName parent j = x) (a : D x.val) :
      ∃ q : J.Walk i j, q.rel (copyValue hx a) (copyValue hy a) := by
    obtain ⟨q⟩ := walk_of_scope_reachable (hs.preconnected i j)
    refine ⟨q, ?_⟩
    have hq := expandedCover_sameParent_walk hne h hi q
      (show parent i = parent j from congrArg Subtype.val (hx.trans hy.symm)) (copyValue hx a)
    rw [copyValue_transport hx hy a] at hq
    exact hq
  induction p generalizing i with
  | nil =>
    change a = b at hp
    subst b
    exact fiberWalk i j hx hy a
  | cons e p ih =>
    obtain ⟨c, he, ht⟩ := hp
    obtain ⟨i', j', hi', hj', f, hf⟩ := parentProjection_lift_step e he
    obtain ⟨start, hstart⟩ := fiberWalk i i' hx hi' a
    obtain ⟨tail, htail⟩ := ih c b ht j' hj' hy
    exact ⟨start.append (.cons f tail), (Walk.rel_append _ _ _ _).mpr
      ⟨_, hstart, _, hf, htail⟩⟩

end ParentProjection

theorem expandedCover_preserves_consistency (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x)))
    (h : IsExpandedCover I.toTableInstance parent J.toTableInstance)
    (hc : I.toTableInstance.CycleConsistent) (hi : I.toTableInstance.Irreducible) :
    J.toTableInstance.CycleConsistent ∧ J.toTableInstance.Irreducible := by
  classical
  refine ⟨expandedCover_cycleConsistent I.nonemptyDomain h hc, ?_⟩
  intro P hconn hunlinked
  let parent' : P.retained → V := fun x => parent x.val
  have hP : IsExpandedCover I.toTableInstance parent' P.toInstance :=
    expandedCover_project h P
  let Q := parentProjection I.toTableInstance parent' P.toInstance
  have hQconn : Q.toInstance.ScopeConnected := parentProjection_connected hP hconn
  -- The retained parent names also include the images of copies on diagonal tables.
  -- Thus the argument applies to the projection with an empty list of occurrences.
  have hQunlinked : ¬ Q.toInstance.Linked := by
    intro hlinked
    apply hunlinked
    intro x a b
    obtain ⟨p, hp⟩ := hlinked (parentName parent' x) a b
    exact parentProjection_lift_walk I.nonemptyDomain hP hc hconn p a b hp x x rfl rfl
  intro x a
  obtain ⟨t, ht, hta⟩ := hi Q hQconn hQunlinked (parentName parent' x) a
  refine ⟨fun y => t (parentName parent' y), ?_, hta⟩
  intro k
  rcases hP k with ⟨_, l, hkl⟩ | ⟨_, hdiag⟩
  · obtain ⟨j, hj⟩ := projection_table_index Q (parentOccurrence_mem hkl)
    have htj : (Q.toInstance.table j).holds t := ht j
    rw [hj] at htj
    exact parentOccurrence_row hkl _ htj
  · let t' (y : V) : D y :=
      if hy : y ∈ parentNames parent' then t ⟨y, hy⟩ else (I.nonemptyDomain y).some
    have he : (fun y => t' (parent' y)) = (fun y => t (parentName parent' y)) := by
      funext y
      exact dite_eq_left (parentName parent' y).property
    rw [← he]
    exact hdiag t'

end TopicsUA.CSP
