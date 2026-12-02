import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TopicsUA.CSP.LinkedComponentsSpec

open UniversalAlgebra
open scoped BigOperators

universe s u v

variable {V : Type v} {D : V → Type u}

/-- An occurrence before diagonal restriction. Different positions can name the same variable. -/
structure RawTable (D : V → Type u) where
  arity : Nat
  variableAt : Fin arity → V
  rows : Set (∀ i, D (variableAt i))

def RawTable.holds (T : RawTable D) (a : ∀ x, D x) : Prop :=
  (fun i => a (T.variableAt i)) ∈ T.rows

def RawTable.diagonal [DecidableEq V] (T : RawTable D) : Table D :=
  let p := Finset.univ.image T.variableAt
  ⟨p, {r | (fun i => r ⟨T.variableAt i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ∈ T.rows}⟩

def diagonalize [DecidableEq V] (tables : List (RawTable D)) : TableInstance D :=
  ⟨tables.map RawTable.diagonal⟩

def Rejected (I : TableInstance D) : Prop :=
  (∃ x, IsEmpty (D x)) ∨ ∃ k : I.Index, (I.table k).rows = ∅

def retained [DecidableEq V] (I : TableInstance D) : Finset V :=
  (Finset.univ : Finset I.Index).biUnion fun k => (I.table k).scope

/-- Relabel the coordinates by the retained-variable subtype. -/
def retainedTable [DecidableEq V] (I : TableInstance D) (k : I.Index) :
    Table (fun x : retained I => D x.val) :=
  let T := I.table k
  let p := T.scope.subtype (· ∈ retained I)
  ⟨p, {r | (fun i : T.scope =>
    r ⟨⟨i.val, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, i.property⟩⟩,
      Finset.mem_subtype.mpr i.property⟩) ∈ T.rows}⟩

/-- In the nonrejected case the omitted nullary constraints are all true. -/
def normalized [DecidableEq V] (I : TableInstance D) :
    TableInstance (fun x : retained I => D x.val) :=
  ⟨((List.finRange I.constraints.length).filter (fun k =>
    decide (I.table k).scope.Nonempty)).map (retainedTable I)⟩

def closedWalkRel (I : TableInstance D) (x : V) (a b : D x) : Prop :=
  ∃ p : I.Walk x x, p.relSpec a b

def componentDomain (I : TableInstance D) (C : I.valueGraphSpec.ConnectedComponent)
    (x : V) : Set (D x) :=
  {a | (⟨x, a⟩ : Σ x, D x) ∈ C.supp}

def componentInstance (I : TableInstance D) (C : I.valueGraphSpec.ConnectedComponent) :
    TableInstance (fun x => componentDomain I C x) :=
  I.capSpec (componentDomain I C)

/-- A direct scan of the explicit row lists tests for a DB04 value edge. -/
def valueAdjacent [DecidableEq V] [∀ x, DecidableEq (D x)]
    (tables : List (ExplicitTable D)) (a b : Σ x, D x) : Bool :=
  a.1 != b.1 && tables.any (fun T =>
    if ha : a.1 ∈ T.scope then
      if hb : b.1 ∈ T.scope then
        decide (∃ r ∈ T.rows, r ⟨a.1, ha⟩ = a.2 ∧ r ⟨b.1, hb⟩ = b.2)
      else false
    else false)

/-- Each round stores the previous set and scans all possible next vertices for each vertex. -/
def reachRound {X : Type v} (vertices : Finset X) [DecidableEq X]
    (edge : X → X → Bool) (seen : Finset X) : Finset X :=
  vertices.filter fun a => a ∈ seen ∨ ∃ b ∈ vertices, edge a b = true ∧ b ∈ seen

def reachRounds {X : Type v} (vertices : Finset X) [DecidableEq X]
    (edge : X → X → Bool) (root : X) : Nat → Finset X
  | 0 => {root}
  | n + 1 => reachRound vertices edge (reachRounds vertices edge root n)

/-- The Boolean result of a scan together with its count of table or vertex operations. -/
abbrev Scan := Bool × Nat

def mergeScans (a b : Scan) : Scan := (a.1 || b.1, a.2 + b.2)

instance : Std.Commutative mergeScans :=
  ⟨fun a b => Prod.ext (Bool.or_comm _ _) (Nat.add_comm _ _)⟩

instance : Std.Associative mergeScans :=
  ⟨fun a b c => Prod.ext (Bool.or_assoc _ _ _) (Nat.add_assoc _ _ _)⟩

def scanFinset {X : Type*} (s : Finset X) (test : X → Scan) : Scan :=
  s.fold mergeScans (false, 0) test

def scanList {X : Type*} (xs : List X) (test : X → Scan) : Scan :=
  xs.foldr (fun x acc => mergeScans (test x) acc) (false, 0)

def scanMember {X : Type*} [DecidableEq X] (s : Finset X) (x : X) : Scan :=
  scanFinset s fun y => (decide (y = x), 1)

-- Scope membership is charged for a full scope scan, including when it stops early.
def inspectTable [DecidableEq V] [∀ x, DecidableEq (D x)] (T : ExplicitTable D)
    (a b : Σ x, D x) : Scan :=
  if ha : a.1 ∈ T.scope then
    if hb : b.1 ∈ T.scope then
      let hit := scanFinset T.rows fun r =>
        (decide (r ⟨a.1, ha⟩ = a.2 ∧ r ⟨b.1, hb⟩ = b.2), 3)
      (hit.1, 1 + 2 * T.scope.card + hit.2)
    else (false, 1 + 2 * T.scope.card)
  else (false, 1 + T.scope.card)

def valueAdjacencyScan [DecidableEq V] [∀ x, DecidableEq (D x)]
    (tables : List (ExplicitTable D)) (a b : Σ x, D x) : Scan :=
  if a.1 = b.1 then (false, 1)
  else
    let hit := scanList tables fun T => inspectTable T a b
    (hit.1, 1 + hit.2)

def reachVertexScan {X : Type*} [DecidableEq X] (vertices seen : Finset X)
    (edge : X → X → Scan) (a : X) : Scan :=
  let already := scanMember seen a
  let neighbors := scanFinset vertices fun b =>
    let adjacent := edge a b
    let reached := scanMember seen b
    (adjacent.1 && reached.1, 1 + adjacent.2 + reached.2)
  (already.1 || neighbors.1, 2 + already.2 + neighbors.2)

def reachRoundScan {X : Type*} [DecidableEq X] (vertices seen : Finset X)
    (edge : X → X → Scan) : Finset X × Nat :=
  let scored := vertices.map ⟨fun a => (a, reachVertexScan vertices seen edge a),
    fun _ _ h => congrArg Prod.fst h⟩
  -- Image construction may compare each accepted output with all earlier outputs.
  ((scored.filter fun pair => pair.2.1 = true).image Prod.fst,
    1 + vertices.card ^ 2 + ∑ pair ∈ scored, pair.2.2)

def reachRoundsScan {X : Type*} [DecidableEq X] (vertices : Finset X)
    (edge : X → X → Scan) (root : X) : Nat → Finset X × Nat
  | 0 => ({root}, 1)
  | n + 1 =>
    let previous := reachRoundsScan vertices edge root n
    let next := reachRoundScan vertices previous.1 edge
    (next.1, previous.2 + next.2)

def componentBlockScan [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)) (root : Σ x, D x) :
    Finset (Σ x, D x) × Nat :=
  reachRoundsScan Finset.univ (valueAdjacencyScan tables) root (Fintype.card (Σ x, D x))

/-- One finite component block per root, with the same block returned at every root in it. -/
def componentBlocks [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)) (root : Σ x, D x) :
    Finset (Σ x, D x) :=
  (componentBlockScan tables root).1

def rowCount (tables : List (ExplicitTable D)) : Nat :=
  (tables.map fun T => T.rows.card).sum

def tableScanWork (T : ExplicitTable D) : Nat := 1 + 2 * T.scope.card + 3 * T.rows.card

def edgeScanWork (tables : List (ExplicitTable D)) : Nat :=
  1 + (tables.map tableScanWork).sum

def roundScanWork (N edgeWork : Nat) : Nat :=
  1 + N ^ 2 + N * (2 + N + N * (1 + N + edgeWork))

/-- Full scan upper bound for all roots, allowing sequential table and set scans. -/
def scanWork (N : Nat) (tables : List (ExplicitTable D)) : Nat :=
  N * (1 + N * roundScanWork N (edgeScanWork tables))

def diagonalSolutions : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] (tables : List (RawTable D)) (a : ∀ x, D x),
    a ∈ (diagonalize tables).solutionsSpec ↔ ∀ T ∈ tables, T.holds a

def rejectionSound : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    Rejected I → ¬ I.SolvableSpec

def normalizationSolutions : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] (I : TableInstance D),
    ¬ Rejected I →
    (∀ a : I.Assignment, (fun x : retained I => a x.val) ∈ (normalized I).solutionsSpec ↔
      a ∈ I.solutionsSpec) ∧
    (∀ (b : (normalized I).Assignment), b ∈ (normalized I).solutionsSpec →
      ∀ (erased : ∀ x, x ∉ retained I → D x),
        ∃ a ∈ I.solutionsSpec,
          (∀ x : retained I, a x.val = b x) ∧ ∀ x (hx : x ∉ retained I), a x = erased x hx) ∧
    (I.SolvableSpec ↔ (normalized I).SolvableSpec)

def normalizedShape : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] (I : TableInstance D),
    ¬ Rejected I →
    (∀ x : retained I, (normalized I).UsedSpec x) ∧
    (∀ k : (normalized I).Index,
      ((normalized I).table k).scope.Nonempty ∧ ((normalized I).table k).rows.Nonempty) ∧
    (retained I = ∅ → ∀ a : I.Assignment, a ∈ I.solutionsSpec)

def closedWalkEquivalence : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D) (x : V),
    Equivalence (closedWalkRel I x)

def walkCompatibility : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    (I : TableInstance D) (A : ∀ x, Algebra S (D x)), I.CompatibleSpec A →
    ∀ {x y} (p : I.Walk x y) (σ : S.Symbol)
      (a : Fin (S.arity σ) → D x) (b : Fin (S.arity σ) → D y),
      (∀ j, p.relSpec (a j) (b j)) → p.relSpec ((A x).op σ a) ((A y).op σ b)

def closedWalkRealization : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D) (x : V) [Finite (D x)],
    I.CycleConsistentSpec →
    ∃ p : I.Walk x x, ∀ a b, p.relSpec a b ↔ closedWalkRel I x a b

def closedWalkCongruence : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    (I : TableInstance D) (A : ∀ x, Algebra S (D x)) (x : V) [Finite (D x)],
    I.CycleConsistentSpec → I.CompatibleSpec A →
    ∃ θ : Congruence (A x), ∀ a b, θ a b ↔ closedWalkRel I x a b

def componentClasses : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    [∀ x, Finite (D x)] (I : TableInstance D) (A : ∀ x, Algebra S (D x)),
    I.CycleConsistentSpec → I.CompatibleSpec A → I.ScopeConnectedSpec →
    ∀ x, ∃ θ : Congruence (A x),
      (∀ a b, θ a b ↔ closedWalkRel I x a b) ∧
      ∀ C : I.valueGraphSpec.ConnectedComponent,
        ∃ a : D x, componentDomain I C x = {b | θ a b}

def properComponentDomains : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    I.ArcConsistentSpec → I.ScopeConnectedSpec → ¬ I.LinkedSpec →
    ∀ (C : I.valueGraphSpec.ConnectedComponent) x, componentDomain I C x ⊂ Set.univ

def solutionInComponent : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    I.ScopeConnectedSpec → ∀ a ∈ I.solutionsSpec,
      ∃ C : I.valueGraphSpec.ConnectedComponent, ∀ x, a x ∈ componentDomain I C x

def componentSplit : Prop :=
  ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    I.ScopeConnectedSpec →
    (I.SolvableSpec ↔ ∃ C : I.valueGraphSpec.ConnectedComponent, (componentInstance I C).SolvableSpec)

def normalizedComponentSplit : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] (I : TableInstance D),
    ¬ Rejected I → (normalized I).ScopeConnectedSpec →
    (I.SolvableSpec ↔ ∃ C : (normalized I).valueGraphSpec.ConnectedComponent,
      (componentInstance (normalized I) C).SolvableSpec)

def singletonScope : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Subsingleton V] (I : TableInstance D)
    (x : V) (a b : D x), closedWalkRel I x a b ↔ a = b

def componentBlocksCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)) (a b : Σ x, D x),
    b ∈ componentBlocks tables a ↔
      b ∈ ((explicitTableInstance tables).valueGraphSpec.connectedComponentMk a).supp

def componentWorkBound : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)),
    (∑ root : Σ x, D x, (componentBlockScan tables root).2) ≤
      scanWork (Fintype.card (Σ x, D x)) tables

def componentWorkPolynomial : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)) (r : Nat),
    (∀ T ∈ tables, T.scope.card ≤ r) →
    (∑ root : Σ x, D x, (componentBlockScan tables root).2) ≤
      16 * (1 + Fintype.card (Σ x, D x) + tables.length + rowCount tables + r)^6

end TopicsUA.CSP.LinkedComponentsSpec
