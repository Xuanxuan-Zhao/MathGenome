import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w

namespace ExpandedCoverSpec

variable {V : Type v} {W : Type w} {D : V → Type u}

/-- A copy carries its parent's domain by definition. A family of ambient algebras on the
parent domains likewise pulls back along the parent map. -/
def copyRow (parent : W → V) {T : Table D} {Q : Table (fun x => D (parent x))}
    (h : ∀ i : Q.scope, parent i.val ∈ T.scope) (r : ScopeTuple D T.scope) :
    ScopeTuple (fun x => D (parent x)) Q.scope :=
  fun i => r ⟨parent i.val, h i⟩

/-- A covering occurrence is a weakening of a projected occurrence on distinct parents,
or a table containing all diagonals on a scope with just one parent whenever nonempty. -/
def expandedCover (I : TableInstance D) (parent : W → V)
    (J : TableInstance (fun x => D (parent x))) : Prop :=
  ∀ k : J.Index,
    (Function.Injective (fun i : (J.table k).scope => parent i.val) ∧
      ∃ l : I.Index, ∃ h : ∀ i : (J.table k).scope, parent i.val ∈ (I.table l).scope,
        ∀ r ∈ (I.table l).rows, copyRow parent h r ∈ (J.table k).rows) ∨
    ((∀ i j : (J.table k).scope, parent i.val = parent j.val) ∧
      ∀ a : ∀ x, D x, (J.table k).holdsSpec (fun x => a (parent x)))

/-- When domain algebras are specified, each copy has exactly its parent's algebra. -/
def algebraExpandedCover {S : UniversalAlgebra.Signature.{s}} (I : TableInstance D)
    (parent : W → V) (J : TableInstance (fun x => D (parent x)))
    (A : ∀ x, Algebra S (D x)) (B : ∀ x, Algebra S (D (parent x))) : Prop :=
  (∀ x, B x = A (parent x)) ∧ expandedCover I parent J

/-- The incidence graph of a tree cover keeps all listed variables and all constraint
occurrences. In particular the root alone is a one-vertex tree. -/
def incidenceGraph {E : W → Type u} (J : TableInstance E) :
    SimpleGraph (W ⊕ J.Index) where
  Adj
    | .inl x, .inr k => x ∈ (J.table k).scope
    | .inr k, .inl x => x ∈ (J.table k).scope
    | _, _ => False
  symm := ⟨by rintro (x | k) (y | l) h <;> exact h⟩
  loopless := ⟨by rintro (x | k) h <;> exact h⟩

/-- A tree cover copies actual parent tables, with bijections of scopes,
and has a tree as its incidence graph. -/
def treeCover (I : TableInstance D) (parent : W → V)
    (J : TableInstance (fun x => D (parent x))) : Prop :=
  (∀ k : J.Index, ∃ l : I.Index,
    ∃ h : ∀ i : (J.table k).scope, parent i.val ∈ (I.table l).scope,
      Function.Bijective (fun i : (J.table k).scope => (⟨parent i.val, h i⟩ : (I.table l).scope)) ∧
      ∀ r, r ∈ (I.table l).rows ↔ copyRow parent h r ∈ (J.table k).rows) ∧
    (incidenceGraph J).IsTree

def expandedCoverType :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u},
    TableInstance D → (parent : W → V) → TableInstance (fun x => D (parent x)) → Prop

def incidenceGraphType :=
  ∀ {W : Type w} {E : W → Type u} (J : TableInstance E),
    SimpleGraph (W ⊕ J.Index)

def algebraExpandedCoverType :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}},
    TableInstance D → (parent : W → V) → TableInstance (fun x => D (parent x)) →
    (∀ x, Algebra S (D x)) → (∀ x, Algebra S (D (parent x))) → Prop

def treeCoverType := expandedCoverType.{u, v, w}

def solutionLifting : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u}
    {I : TableInstance D} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))},
    expandedCover I parent J →
    ∀ a ∈ I.solutionsSpec, (fun x => a (parent x)) ∈ J.solutionsSpec

def sameParentWalk : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u}
    {I : TableInstance D} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))},
    (∀ x, Nonempty (D x)) → expandedCover I parent J → I.CycleConsistentSpec →
    ∀ {x y : W} (p : J.Walk x y) (h : parent x = parent y) (a : D (parent x)),
      p.relSpec a (h ▸ a)

def cycleConsistency : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u}
    {I : TableInstance D} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))},
    (∀ x, Nonempty (D x)) → expandedCover I parent J → I.CycleConsistentSpec →
    J.CycleConsistentSpec

def consistencyAndIrreducibility : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u}
    (I : AmbientTableInstance D) (parent : W → V)
    (J : AmbientTableInstance (fun x => D (parent x))),
    expandedCover I.toTableInstance parent J.toTableInstance →
    I.toTableInstance.CycleConsistentSpec → I.toTableInstance.IrreducibleSpec →
    J.toTableInstance.CycleConsistentSpec ∧ J.toTableInstance.IrreducibleSpec

def treeCoverIsExpanded : Prop :=
  ∀ {V : Type v} {W : Type w} {D : V → Type u}
    {I : TableInstance D} {parent : W → V}
    {J : TableInstance (fun x => D (parent x))},
    treeCover I parent J → expandedCover I parent J

end ExpandedCoverSpec

end TopicsUA.CSP
