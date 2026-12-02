import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.ExpandedCover

namespace TopicsUA.CSP.ArcPruningTreesSpec

universe u v w f

variable {V : Type v} {D : V → Type u}

/-- The union, coordinatewise, of all arc-consistent subcaps of the initial caps. -/
def arcClosure (I : TableInstance D) (U : ∀ x, Set (D x)) : ∀ x, Set (D x) :=
  fun x => {a | ∃ L : ∀ x, Set (D x), L ≤ U ∧ I.ArcConsistentCapSpec L ∧ a ∈ L x}

set_option linter.checkUnivs false in
def arcClosureType :=
  ∀ {V : Type v} {D : V → Type u}, TableInstance D → (∀ x, Set (D x)) → ∀ x, Set (D x)

def closureGreatest : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D) (U : ∀ x, Set (D x)),
    IsGreatest {L : ∀ x, Set (D x) | L ≤ U ∧ I.ArcConsistentCapSpec L} (arcClosure I U)

def arcClosureValue : arcClosureType.{u, v} := @arcClosure

/-- At a root, the values of capped solutions, viewed in its ambient parent domain. -/
def rootValues {W : Type w} {parent : W → V}
    (J : TableInstance (fun x => D (parent x))) (root : W) (U : ∀ x, Set (D x)) :
    Set (D (parent root)) :=
  Subtype.val '' (J.capSpec (fun x => U (parent x))).solutionUnarySpec root

set_option linter.checkUnivs false in
def rootValuesType :=
  ∀ {V : Type v} {D : V → Type u} {W : Type w} {parent : W → V},
    TableInstance (fun x => D (parent x)) → (root : W) → (∀ x, Set (D x)) → Set (D (parent root))

def rootValuesValue : rootValuesType.{u, v, w} := @rootValues

def finiteTreeWitness : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
    (I : TableInstance D) (U : ∀ x, Set (D x)) (y : V),
    ∃ (W : Type v) (_ : Finite W) (parent : W → V)
      (J : TableInstance (fun x => D (parent x))) (root : W),
      parent root = y ∧ ExpandedCoverSpec.treeCover I parent J ∧
        rootValues J root U = arcClosure I U (parent root)

def simultaneousTreeWitness : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Finite V] [∀ x, Finite (D x)]
    (I : TableInstance D) {F : Type f} [Finite F] (U : F → ∀ x, Set (D x)) (y : V),
    ∃ (W : Type v) (_ : Finite W) (parent : W → V)
      (J : TableInstance (fun x => D (parent x))) (root : W),
      parent root = y ∧ ExpandedCoverSpec.treeCover I parent J ∧
        ∀ i, rootValues J root (U i) = arcClosure I (U i) (parent root)

/-- Prescribed cap elements extend at every variable of a finite incidence tree. -/
def treeExtension : Prop :=
  ∀ {W : Type w} {E : W → Type u} [Finite W] (J : TableInstance E)
    (U : ∀ x, Set (E x)),
    (ExpandedCoverSpec.incidenceGraph J).IsTree → J.ArcConsistentCapSpec U →
      (J.capSpec U).SubdirectSolutionsSpec

def inheritedTreeExtension : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u} [Finite W]
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
    {U : ∀ x, Set (D x)},
    ExpandedCoverSpec.treeCover I parent J → I.ArcConsistentCapSpec U →
      (J.capSpec (fun x => U (parent x))).SubdirectSolutionsSpec

end TopicsUA.CSP.ArcPruningTreesSpec
