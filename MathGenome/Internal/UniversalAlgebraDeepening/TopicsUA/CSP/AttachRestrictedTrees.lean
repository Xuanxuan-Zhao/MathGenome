import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AttachRestrictedTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover
import Batteries.Tactic.OpenPrivate
import Mathlib.Basic.Finite.Sigma

/-! Attaching independent copies of root witnesses to an expanded cover. -/

namespace TopicsUA.CSP

universe u v w z

open AttachRestrictedTreesSpec

noncomputable abbrev augmentWithTrees : augmentType.{u, v, w} := @augment

namespace AttachRestrictedTrees

open private rootValues_iff arcConsistent_iff_support from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees

variable {V : Type v} {D : V → Type u} {W : Type w} {Z : Type z}
variable {J : TableInstance D} {p : W → V} {q : Z → V}

private theorem cast_apply {X : Type*} (E : X → Type u) {x y : X} (h : x = y)
    (a : ∀ x, E x) : cast (congrArg E h) (a x) = a y := by
  cases h
  rfl

private theorem cast_mem_cap (U : ∀ y, Set (D y)) {x y : V} (h : x = y) (a : D x) :
    cast (congrArg D h) a ∈ U y ↔ a ∈ U x := by
  cases h
  rfl

private theorem cast_back {x y : V} (h : x = y) (a : D y) :
    cast (congrArg D h) (cast (congrArg D h.symm) a) = a := by
  cases h
  rfl

private theorem cover_iff (K : TableInstance (fun x => D (p x))) :
    ExpandedCoverSpec.expandedCover J p K ↔ ∀ Q ∈ K.constraints,
      (Function.Injective (fun i : Q.scope => p i.val) ∧
        ∃ l : J.Index, ∃ h : ∀ i : Q.scope, p i.val ∈ (J.table l).scope,
          ∀ r ∈ (J.table l).rows, ExpandedCoverSpec.copyRow p (Q := Q) h r ∈ Q.rows) ∨
      ((∀ i j : Q.scope, p i.val = p j.val) ∧
        ∀ a : ∀ y, D y, Q.holdsSpec (fun x => a (p x))) := by
  constructor
  · intro h Q hQ
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hQ
    exact h k
  · intro h k
    exact h _ (List.mem_iff_get.mpr ⟨k, rfl⟩)

private theorem relabel_cover (e : W ↪ Z) (h : ∀ x, q (e x) = p x)
    (K : TableInstance (fun x => D (p x))) (hc : ExpandedCoverSpec.expandedCover J p K) :
    ExpandedCoverSpec.expandedCover J q ⟨K.constraints.map (relabelTable e h)⟩ := by
  apply (cover_iff _).mpr
  intro R hR
  change R ∈ K.constraints.map (relabelTable e h) at hR
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
  let i' := Finset.equivMap e Q.scope
  have parent_eq (i : Q.scope) : q (i' i).val = p i.val := h i.val
  rcases (cover_iff K).mp hc Q hQ with ⟨hinj, l, hp, hrows⟩ | ⟨hsame, hdiag⟩
  · left
    have hq (j : (relabelTable e h Q).scope) : q j.val ∈ (J.table l).scope := by
      obtain ⟨i, rfl⟩ := i'.surjective j
      simpa only [parent_eq] using hp i
    refine ⟨?_, l, hq, ?_⟩
    · intro j k hjk
      obtain ⟨i, rfl⟩ := i'.surjective j
      obtain ⟨i₁, rfl⟩ := i'.surjective k
      change q (i' i).val = q (i' i₁).val at hjk
      rw [parent_eq, parent_eq] at hjk
      exact congrArg i' (hinj hjk)
    · intro r hr
      change readRow e h Q.scope (ExpandedCoverSpec.copyRow q hq r) ∈ Q.rows
      have hrow :
          readRow e h Q.scope (ExpandedCoverSpec.copyRow q hq r) =
            ExpandedCoverSpec.copyRow p hp r := by
        funext i
        have he :
            (⟨q (i' i).val, hq (i' i)⟩ : (J.table l).scope) = ⟨p i.val, hp i⟩ :=
          Subtype.ext (parent_eq i)
        exact cast_apply (fun j : (J.table l).scope => D j.val) he r
      rw [hrow]
      exact hrows r hr
  · right
    refine ⟨?_, ?_⟩
    · intro j k
      obtain ⟨i, rfl⟩ := i'.surjective j
      obtain ⟨i₁, rfl⟩ := i'.surjective k
      rw [parent_eq, parent_eq]
      exact hsame i i₁
    · intro a
      change readRow e h Q.scope (fun j => a (q j.val)) ∈ Q.rows
      have hrow :
          readRow e h Q.scope (fun j => a (q j.val)) = fun i : Q.scope => a (p i.val) :=
        funext fun i => cast_apply D (h i.val) a
      rw [hrow]
      exact hdiag a

variable (N : TableInstance (fun x => D (p x)))
variable (trees : ∀ x : W, RootedTree J (p x))

local notation "baseEmbedding" => (Function.Embedding.inl : W ↪ Variables trees)
local notation "baseParent" => (fun _ => rfl)

private theorem mem_augment_constraints_iff [Finite W]
    (Q : Table (fun z => D (parent trees z))) :
    Q ∈ (augment N trees).constraints ↔
      Q ∈ N.constraints.map (relabelTable baseEmbedding baseParent) ∨
      ∃ x, Q ∈ (trees x).tables.constraints.map
        (relabelTable (treeEmbedding trees x) (treeEmbedding_parent trees x)) := by
  classical
  simp only [augment, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]

private theorem augment_cover [Finite W] (hN : ExpandedCoverSpec.expandedCover J p N) :
    ExpandedCoverSpec.expandedCover J (parent trees) (augment N trees) := by
  apply (cover_iff _).mpr
  intro Q hQ
  rcases (mem_augment_constraints_iff N trees Q).mp hQ with hQ | ⟨x, hQ⟩
  · exact (cover_iff _).mp (relabel_cover baseEmbedding baseParent N hN) Q hQ
  · exact (cover_iff _).mp
      (relabel_cover (treeEmbedding trees x) (treeEmbedding_parent trees x) (trees x).tables
        (treeCover_isExpandedCover (trees x).isTreeCover)) Q hQ

private theorem holds_relabel (e : W ↪ Z) (h : ∀ x, q (e x) = p x)
    (Q : Table (fun x => D (p x))) (a : ∀ z, D (q z)) :
    (relabelTable e h Q).holdsSpec a ↔ Q.holdsSpec (readAssignment e h a) := Iff.rfl

private theorem mem_relabel_solutions_iff (e : W ↪ Z) (h : ∀ x, q (e x) = p x)
    (K : TableInstance (fun x => D (p x))) (a : ∀ z, D (q z)) :
    a ∈ (⟨K.constraints.map (relabelTable e h)⟩ : TableInstance (fun z => D (q z))).solutionsSpec ↔
      readAssignment e h a ∈ K.solutionsSpec := by
  simp only [TableInstance.mem_solutions_iff]
  constructor
  · intro hs Q hQ
    exact (holds_relabel e h Q a).mp (hs _ (List.mem_map.mpr ⟨Q, hQ, rfl⟩))
  · intro hs R hR
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
    exact (holds_relabel e h Q a).mpr (hs Q hQ)

private def baseAssignment (a : ∀ z, D (parent trees z)) (x : W) : D (p x) :=
  a (.inl x)

private noncomputable def treeAssignment (a : ∀ z, D (parent trees z)) (x : W) :
    ∀ t, D ((trees x).parent t) :=
  readAssignment (treeEmbedding trees x) (treeEmbedding_parent trees x) a

private theorem augment_solutions_iff [Finite W] (a : ∀ z, D (parent trees z)) :
    a ∈ (augment N trees).solutionsSpec ↔
      baseAssignment trees a ∈ N.solutionsSpec ∧
      ∀ x, treeAssignment trees a x ∈ (trees x).tables.solutionsSpec := by
  rw [TableInstance.mem_solutions_iff]
  simp only [mem_augment_constraints_iff]
  constructor
  · intro hs
    refine ⟨(mem_relabel_solutions_iff baseEmbedding baseParent N a).mp ?_, fun x =>
      (mem_relabel_solutions_iff (treeEmbedding trees x) (treeEmbedding_parent trees x)
        (trees x).tables a).mp ?_⟩
    · exact (TableInstance.mem_solutions_iff _ _).mpr fun Q hQ => hs Q (Or.inl hQ)
    · exact (TableInstance.mem_solutions_iff _ _).mpr fun Q hQ => hs Q (Or.inr ⟨x, hQ⟩)
  · rintro ⟨hs, ht⟩ Q (hQ | ⟨x, hQ⟩)
    · exact (TableInstance.mem_solutions_iff _ _).mp
        ((mem_relabel_solutions_iff baseEmbedding baseParent N a).mpr hs) Q hQ
    · exact (TableInstance.mem_solutions_iff _ _).mp
        ((mem_relabel_solutions_iff (treeEmbedding trees x) (treeEmbedding_parent trees x)
          (trees x).tables a).mpr (ht x)) Q hQ

private theorem readAssignment_of_eq (e : W ↪ Z) (h : ∀ x, q (e x) = p x)
    (a : ∀ z, D (q z)) {x : W} {z : Z} (he : e x = z) (hz : q z = p x) :
    readAssignment e h a x = cast (congrArg D hz) (a z) := by
  subst z
  rfl

private def rootValue (a : ∀ x, D (p x)) (x : W) : D ((trees x).parent (trees x).root) :=
  cast (congrArg D (trees x).root_parent.symm) (a x)

private theorem treeAssignment_root (a : ∀ z, D (parent trees z)) (x : W) :
    treeAssignment trees a x (trees x).root = rootValue trees (baseAssignment trees a) x := by
  classical
  exact readAssignment_of_eq _ _ _ (z := Sum.inl x) (by simp [treeEmbedding])
    (trees x).root_parent.symm

private theorem treeAssignment_nonroot (a : ∀ z, D (parent trees z)) (x : W)
    (t : (trees x).Vars) (ht : t ≠ (trees x).root) :
    treeAssignment trees a x t = a (.inr ⟨x, ⟨t, ht⟩⟩) := by
  classical
  exact readAssignment_of_eq (treeEmbedding trees x) (treeEmbedding_parent trees x) a
    (z := Sum.inr ⟨x, ⟨t, ht⟩⟩)
    (by simp [treeEmbedding, ht]) rfl

private def assemble (a : ∀ x, D (p x)) (b : ∀ x t, D ((trees x).parent t)) :
    ∀ z, D (parent trees z)
  | .inl x => a x
  | .inr ⟨x, t⟩ => b x t.val

private theorem treeAssignment_assemble (a : ∀ x, D (p x)) (b : ∀ x t, D ((trees x).parent t))
    (hb : ∀ x, b x (trees x).root = rootValue trees a x) (x : W) :
    treeAssignment trees (assemble trees a b) x = b x := by
  funext t
  by_cases ht : t = (trees x).root
  · subst t
    exact (treeAssignment_root trees _ x).trans (hb x).symm
  · exact treeAssignment_nonroot trees _ x t ht

private theorem assemble_solution [Finite W] {a : ∀ x, D (p x)}
    {b : ∀ x t, D ((trees x).parent t)} (ha : a ∈ N.solutionsSpec)
    (hb : ∀ x, b x ∈ (trees x).tables.solutionsSpec)
    (hr : ∀ x, b x (trees x).root = rootValue trees a x) :
    assemble trees a b ∈ (augment N trees).solutionsSpec := by
  refine (augment_solutions_iff N trees _).mpr ⟨ha, fun x => ?_⟩
  rw [treeAssignment_assemble trees a b hr x]
  exact hb x

private theorem treeAssignment_mem_cap (U : ∀ y, Set (D y))
    {a : ∀ z, D (parent trees z)} (ha : ∀ z, a z ∈ U (parent trees z))
    (x : W) (t : (trees x).Vars) : treeAssignment trees a x t ∈ U ((trees x).parent t) :=
  (cast_mem_cap U (treeEmbedding_parent trees x t) (a (treeEmbedding trees x t))).mpr
    (ha (treeEmbedding trees x t))

private theorem augment_capped_projection [Finite W] (U T : ∀ y, Set (D y))
    (hT : RootValuesAgree trees U T) :
    baseAssignment trees '' solutionsWithin (augment N trees) (fun z => U (parent trees z)) =
      solutionsWithin N (fun x => T (p x)) := by
  ext s
  constructor
  · rintro ⟨a, ⟨ha, hcap⟩, rfl⟩
    obtain ⟨hbase, htrees⟩ := (augment_solutions_iff N trees a).mp ha
    refine ⟨hbase, fun x => ?_⟩
    have hv : rootValue trees (baseAssignment trees a) x ∈
        ArcPruningTreesSpec.rootValues (trees x).tables (trees x).root U :=
      rootValues_iff.mpr ⟨treeAssignment trees a x, htrees x,
        treeAssignment_mem_cap trees U hcap x, treeAssignment_root trees a x⟩
    rw [hT x] at hv
    exact (cast_mem_cap T (trees x).root_parent.symm _).mp hv
  · rintro ⟨hs, hcap⟩
    have htree (x : W) : ∃ b ∈ (trees x).tables.solutionsSpec,
        (∀ t, b t ∈ U ((trees x).parent t)) ∧ b (trees x).root = rootValue trees s x := by
      apply rootValues_iff.mp
      change rootValue trees s x ∈ ArcPruningTreesSpec.rootValues (trees x).tables (trees x).root U
      rw [hT x]
      exact (cast_mem_cap T (trees x).root_parent.symm _).mpr (hcap x)
    choose b hb hU hr using htree
    refine ⟨assemble trees s b, ⟨assemble_solution N trees hs hb hr, ?_⟩, rfl⟩
    rintro (x | ⟨x, t⟩)
    · apply (cast_mem_cap U (trees x).root_parent.symm (s x)).mp
      change rootValue trees s x ∈ U ((trees x).parent (trees x).root)
      rw [← hr x]
      exact hU x (trees x).root
    · exact hU x t.val

private theorem augment_subdirect_iff [Finite W] :
    (augment N trees).SubdirectSolutionsSpec ↔
      N.SubdirectSolutionsSpec ∧ ∀ x, (trees x).tables.SubdirectSolutionsSpec := by
  classical
  constructor
  · intro h
    constructor
    · intro x d
      obtain ⟨a, ha, hd⟩ := h (.inl x) d
      exact ⟨baseAssignment trees a, ((augment_solutions_iff N trees a).mp ha).1, hd⟩
    · intro x t d
      let e := treeEmbedding trees x
      have hp := treeEmbedding_parent trees x t
      obtain ⟨a, ha, hd⟩ := h (e t) (cast (congrArg D hp.symm) d)
      refine ⟨treeAssignment trees a x, ((augment_solutions_iff N trees a).mp ha).2 x, ?_⟩
      change cast (congrArg D hp) (a (e t)) = d
      rw [hd]
      exact cast_back hp d
  · rintro ⟨hbase, htrees⟩ z d
    have matching (a : ∀ x, D (p x)) (x : W) := htrees x (trees x).root (rootValue trees a x)
    cases z with
    | inl x =>
      obtain ⟨a, ha, hd⟩ := hbase x d
      choose b hb hr using matching a
      exact ⟨assemble trees a b, assemble_solution N trees ha hb hr, hd⟩
    | inr z =>
      obtain ⟨x, t, ht⟩ := z
      obtain ⟨bx, hbx, hxd⟩ := htrees x t d
      have hp := (trees x).root_parent
      obtain ⟨a, ha, hxa⟩ := hbase x (cast (congrArg D hp) (bx (trees x).root))
      have hxroot : bx (trees x).root = rootValue trees a x := by
        change bx (trees x).root = cast (congrArg D hp.symm) (a x)
        rw [hxa]
        exact (cast_back hp.symm _).symm
      choose b hb hr using matching a
      let b' := Function.update b x bx
      have hpieces (y : W) :
          b' y ∈ (trees y).tables.solutionsSpec ∧ b' y (trees y).root = rootValue trees a y := by
        by_cases h : y = x
        · subst y
          simpa only [b', Function.update_self] using And.intro hbx hxroot
        · simpa only [b', Function.update_of_ne h] using And.intro (hb y) (hr y)
      refine ⟨assemble trees a b',
        assemble_solution N trees ha (fun y => (hpieces y).1) (fun y => (hpieces y).2), ?_⟩
      change b' x t = d
      simpa only [b', Function.update_self] using hxd

private theorem tree_subdirect_of_arcConsistent (hJ : J.ArcConsistentSpec) (x : W) :
    (trees x).tables.SubdirectSolutionsSpec := by
  let _ := (trees x).finiteVars
  have hcap : J.ArcConsistentCapSpec (fun _ => Set.univ) := by
    apply (arcConsistent_iff_support J _).mpr
    intro k i a _
    obtain ⟨r, hr, hd⟩ := (Table.subdirect_iff _).mp (hJ k) i a
    exact ⟨r, hr, fun _ => Set.mem_univ _, hd⟩
  have hs := treeCover_capSubdirectSolutions (trees x).isTreeCover hcap
  intro t a
  obtain ⟨b, hb, hd⟩ := hs t ⟨a, Set.mem_univ _⟩
  exact ⟨fun y => (b y).val, ((trees x).tables.cap_solutions_iff _ b).mp hb,
    congrArg Subtype.val hd⟩

end AttachRestrictedTrees

open AttachRestrictedTrees

theorem attachRestrictedTrees : attachment.{u, v, w} := by
  intro V D W _ J p N U T trees hN hT
  let _ (x : W) : Finite (trees x).Vars := (trees x).finiteVars
  refine ⟨inferInstance, augment_cover N trees hN, augment_capped_projection N trees U T hT,
    augment_subdirect_iff N trees, ?_⟩
  intro hJ hbase
  exact (augment_subdirect_iff N trees).mpr
    ⟨hbase, tree_subdirect_of_arcConsistent trees hJ⟩

theorem exists_attachedTreeWitnesses : existsAttachment.{u, v, w} := by
  intro V D _ _ W _ J p N U T _ hT _ hN
  have hg := arcClosure_greatest J U
  have he : arcClosure J U = T := le_antisymm (hT.2 hg.1) (hg.2 hT.1)
  have htree (x : W) : ∃ t : RootedTree J (p x),
      treeRootValues t.tables t.root U = T (t.parent t.root) := by
    obtain ⟨X, hX, parent, tables, root, hp, hc, hr⟩ := arcPruning_treeWitness J U (p x)
    exact ⟨⟨X, hX, parent, tables, root, hp, hc⟩, he ▸ hr⟩
  choose trees htrees using htree
  exact ⟨trees, htrees, attachRestrictedTrees N U T trees hN htrees⟩

end TopicsUA.CSP
