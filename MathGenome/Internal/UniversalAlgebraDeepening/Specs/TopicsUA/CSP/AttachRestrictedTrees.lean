import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ArcPruningTrees

/-! Attaching fresh rooted tree witnesses to an expanded covering (ZF02). -/

namespace TopicsUA.CSP.AttachRestrictedTreesSpec

universe u v w z

variable {V : Type v} {D : V → Type u} {W : Type w}

/-- A finite rooted copy of actual tables of the parent instance. -/
structure RootedTree (J : TableInstance D) (y : V) where
  Vars : Type v
  finiteVars : Finite Vars
  parent : Vars → V
  tables : TableInstance (fun t => D (parent t))
  root : Vars
  root_parent : parent root = y
  isTreeCover : ExpandedCoverSpec.treeCover J parent tables

variable {J : TableInstance D} {p : W → V}

/-- The old cover variables together with each tree's separately tagged nonroot variables. -/
abbrev Variables (trees : ∀ x : W, RootedTree J (p x)) :=
  W ⊕ (Σ x : W, {t : (trees x).Vars // t ≠ (trees x).root})

def parent (trees : ∀ x : W, RootedTree J (p x)) : Variables trees → V
  | .inl x => p x
  | .inr ⟨x, t⟩ => (trees x).parent t.val

/-- A tree embeds at its own root, with every other variable a fresh copy. -/
noncomputable def treeEmbedding (trees : ∀ x : W, RootedTree J (p x)) (x : W) :
    (trees x).Vars ↪ Variables trees := by
  classical
  refine ⟨fun t => if h : t = (trees x).root then .inl x else .inr ⟨x, ⟨t, h⟩⟩, ?_⟩
  intro t s he
  by_cases ht : t = (trees x).root <;> by_cases hs : s = (trees x).root
  · exact ht.trans hs.symm
  · simp [ht, hs] at he
  · simp [ht, hs] at he
  · simpa only [dite_eq_right ht, dite_eq_right hs, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
      Subtype.mk.injEq, true_and] using he

theorem treeEmbedding_parent (trees : ∀ x : W, RootedTree J (p x)) (x : W)
    (t : (trees x).Vars) : parent trees (treeEmbedding trees x t) = (trees x).parent t := by
  classical
  by_cases ht : t = (trees x).root
  · subst t
    simpa [parent, treeEmbedding] using (trees x).root_parent.symm
  · simp [parent, treeEmbedding, ht]

section Relabel

variable {Z : Type z} {p : W → V} {q : Z → V}
variable (e : W ↪ Z) (h : ∀ x, q (e x) = p x)

/-- Read a row in the renamed scope as a row on the original scope. -/
def readRow (P : Finset W) (r : ScopeTuple (fun z => D (q z)) (P.map e)) :
    ScopeTuple (fun x => D (p x)) P :=
  fun i => cast (congrArg D (h i.val)) (r ⟨e i.val, Finset.mem_map_of_mem e i.property⟩)

/-- Relabel a table along a parent-preserving embedding, preserving its exact row relation. -/
def relabelTable (Q : Table (fun x => D (p x))) : Table (fun z => D (q z)) :=
  ⟨Q.scope.map e, {r | readRow e h Q.scope r ∈ Q.rows}⟩

/-- Restrict an assignment along a parent-preserving embedding. -/
def readAssignment (a : ∀ z, D (q z)) : ∀ x, D (p x) :=
  fun x => cast (congrArg D (h x)) (a (e x))

end Relabel

variable (N : TableInstance (fun x => D (p x)))
variable (trees : ∀ x : W, RootedTree J (p x))

/-- The conjunction of all original constraints of the base cover with each tree's
constraints. List positions retain every occurrence, including equal tables. -/
noncomputable def augment [Finite W] : TableInstance (fun z => D (parent trees z)) := by
  classical
  letI := Fintype.ofFinite W
  exact ⟨N.constraints.map (relabelTable (Function.Embedding.inl : W ↪ Variables trees)
      (fun _ => rfl)) ++
    (Finset.univ.toList : List W).flatMap (fun x =>
      (trees x).tables.constraints.map (relabelTable (treeEmbedding trees x)
        (treeEmbedding_parent trees x)))⟩

/-- View capped solutions as a subset of the original assignment space. -/
def solutionsWithin {Z : Type z} {E : Z → Type u} (K : TableInstance E)
    (U : ∀ z, Set (E z)) : Set (∀ z, E z) :=
  {a | a ∈ K.solutionsSpec ∧ ∀ z, a z ∈ U z}

def RootValuesAgree (U T : ∀ y, Set (D y)) : Prop :=
  ∀ x, ArcPruningTreesSpec.rootValues (trees x).tables (trees x).root U =
    T ((trees x).parent (trees x).root)

/-- The covering conclusion, exact projection under the inherited lists, and the two
full-domain subdirectness clauses of the adopted ZF02. -/
def Properties [Finite W] (U T : ∀ y, Set (D y)) : Prop :=
  Finite (Variables trees) ∧
  ExpandedCoverSpec.expandedCover J (parent trees) (augment N trees) ∧
  (fun a x => a (Sum.inl x)) ''
      solutionsWithin (augment N trees) (fun z => U (parent trees z)) =
    solutionsWithin N (fun x => T (p x)) ∧
  ((augment N trees).SubdirectSolutionsSpec ↔
    N.SubdirectSolutionsSpec ∧ ∀ x, (trees x).tables.SubdirectSolutionsSpec) ∧
  (J.ArcConsistentSpec → N.SubdirectSolutionsSpec → (augment N trees).SubdirectSolutionsSpec)

set_option linter.checkUnivs false in
def augmentType :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w} {J : TableInstance D} {p : W → V},
    (N : TableInstance (fun x => D (p x))) →
    (trees : ∀ x : W, RootedTree J (p x)) → [Finite W] →
    TableInstance (fun z => D (parent trees z))
noncomputable def augmentValue : augmentType.{u, v, w} := @augment

/-- The conclusion holds for any choice of the specified tree witnesses. -/
def attachment : Prop :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w} [Finite W]
    {J : TableInstance D} {p : W → V} (N : TableInstance (fun x => D (p x)))
    (U T : ∀ y, Set (D y)) (trees : ∀ x : W, RootedTree J (p x)),
    ExpandedCoverSpec.expandedCover J p N → RootValuesAgree trees U T → Properties N trees U T

/-- In the finite ambient setting the required trees exist for the greatest
arc-consistent reduction. -/
def existsAttachment : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ y, Finite (D y)]
    {W : Type w} [Finite W] (J : TableInstance D) (p : W → V)
    (N : TableInstance (fun x => D (p x))) (U T : ∀ y, Set (D y)),
    (∀ y, Nonempty (D y)) →
    IsGreatest {L : ∀ y, Set (D y) | L ≤ U ∧ J.ArcConsistentCapSpec L} T →
    (∀ y, (T y).Nonempty) → ExpandedCoverSpec.expandedCover J p N →
    ∃ trees : ∀ x : W, RootedTree J (p x), RootValuesAgree trees U T ∧ Properties N trees U T

end TopicsUA.CSP.AttachRestrictedTreesSpec
