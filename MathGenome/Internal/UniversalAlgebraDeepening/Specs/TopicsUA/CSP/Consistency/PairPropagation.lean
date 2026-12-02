import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace TopicsUA.CSP.PairPropagation

open UniversalAlgebra

universe v u

variable {V : Type v} {D : V → Type u}

/-- The explicit occurrence format before repeated variables are identified. -/
structure OrderedTable (D : V → Type u) where
  arity : Nat
  scope : Fin arity → V
  rows : Finset (∀ i, D (scope i))

def OrderedTable.Holds (T : OrderedTable D) (a : ∀ x, D x) : Prop :=
  (fun i => a (T.scope i)) ∈ T.rows

def OrderedTable.Closed {m : Nat} (T : OrderedTable D) (f : DomainOperations D m) : Prop :=
  ∀ r : Fin m → (∀ i, D (T.scope i)), (∀ j, r j ∈ T.rows) →
    (fun i => f (T.scope i) (fun j => r j i)) ∈ T.rows

abbrev Value (D : V → Type u) := Σ x, D x
abbrev PairTable (D : V → Type u) := Finset (Value D × Value D)

/-- The running test returns a tag and, for a restriction, its retained values.
The induced tables are obtained by filtering the original rows by the caps. -/
inductive Outcome (D : V → Type u)
  | reject
  | restrict (allowed : Finset (Value D))
  | certify

def caps (allowed : Finset (Value D)) (x : V) : Set (D x) :=
  {a | ⟨x, a⟩ ∈ allowed}

def Feasible (P : PairTable D) (x y : V) (a : D x) (b : D y) : Prop :=
  (⟨x, a⟩, ⟨y, b⟩) ∈ P

def activeSpec (Ts : List (ExplicitTable D)) (x : V) : Prop :=
  ∃ T ∈ Ts, x ∈ T.scope

def Starts (Ts : List (ExplicitTable D)) (x y : V) (a : D x) (b : D y) : Prop :=
  activeSpec Ts x ∧ activeSpec Ts y ∧ ((Sigma.mk x a : Value D) = ⟨y, b⟩ ∨ x ≠ y) ∧
    ∀ T ∈ Ts, ∀ (hx : x ∈ T.scope) (hy : y ∈ T.scope),
      T.toTable.binarySpec ⟨x, hx⟩ ⟨y, hy⟩ a b

def Stable (Ts : List (ExplicitTable D)) (P : PairTable D) : Prop :=
  ∀ x y a b, Feasible P x y a b → ∀ z, activeSpec Ts z →
    ∃ c : D z, Feasible P x z a c ∧ Feasible P z y c b

def Closed {m : Nat} (f : DomainOperations D m) (Ts : List (ExplicitTable D))
    (P : PairTable D) : Prop :=
  ∀ x y, activeSpec Ts x → activeSpec Ts y → ∀ (a : Fin m → D x) (b : Fin m → D y),
    (∀ j, Feasible P x y (a j) (b j)) → Feasible P x y (f x a) (f y b)

def Correct {m : Nat} (f : DomainOperations D m) (Ts : List (ExplicitTable D)) :
    Outcome D → Prop
  | .reject => ¬ (explicitTableInstance Ts).SolvableSpec
  | .restrict allowed =>
      let I := explicitTableInstance Ts
      let U := caps allowed
      (∃ x, U x ≠ Set.univ) ∧
      (∀ x, (U x).Nonempty) ∧
      ∃ hU : ∀ x, IsSubuniverse (WalksSpec.domainAlgebras f x) (U x),
      (∀ t ∈ I.solutionsSpec, ∀ x, t x ∈ U x) ∧
      (∀ a : (I.capSpec U).Assignment,
        a ∈ (I.capSpec U).solutionsSpec ↔ (fun x => (a x).val) ∈ I.solutionsSpec) ∧
      (I.capSpec U).CompatibleSpec
        (fun x => (hU x).algebra)
  | .certify => (explicitTableInstance Ts).CycleConsistentSpec

/-- Number of value tags, counting a value once for each variable at which it occurs. -/
def valueCount (V : Type v) (D : V → Type u) [Fintype V] [∀ x, Fintype (D x)] :=
  Fintype.card (Value D)

/-- Direct explicit-table encoding size in records, including all variables,
domain elements, occurrences, scope coordinates and table entries. -/
def inputSize (V : Type v) (D : V → Type u) [Fintype V] [∀ x, Fintype (D x)]
    (Ts : List (ExplicitTable D)) : Nat :=
  Fintype.card V + valueCount V D +
    (Ts.map (fun T => 1 + T.scope.card + T.rows.card * (1 + T.scope.card))).sum

namespace Recipe

variable [Fintype V] [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

def collapseScope (T : OrderedTable D) : Finset V := Finset.univ.image T.scope

def expand (T : OrderedTable D) (r : ScopeTuple D (collapseScope T)) :
    ∀ i, D (T.scope i) :=
  fun i => r ⟨T.scope i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

def collapse (T : OrderedTable D) : ExplicitTable D :=
  ⟨collapseScope T, Finset.univ.filter (fun r => expand T r ∈ T.rows)⟩

def realTables (Ts : List (ExplicitTable D)) : List (ExplicitTable D) :=
  Ts.filter (fun T => decide (T.scope.Nonempty))

def activeVariables (Ts : List (ExplicitTable D)) : Finset V :=
  let occurrences := realTables Ts
  Finset.univ.filter (fun x => ∃ T ∈ occurrences, x ∈ T.scope)

def initial (Ts : List (ExplicitTable D)) (A : Finset V) : PairTable D :=
  let occurrences := realTables Ts
  Finset.univ.filter (fun p => p.1.1 ∈ A ∧ p.2.1 ∈ A ∧
    (p.1 = p.2 ∨ p.1.1 ≠ p.2.1) ∧
    ∀ T ∈ occurrences, ∀ (hx : p.1.1 ∈ T.scope) (hy : p.2.1 ∈ T.scope),
      ∃ r ∈ T.rows, r ⟨p.1.1, hx⟩ = p.1.2 ∧ r ⟨p.2.1, hy⟩ = p.2.2)

def supported (A : Finset V) (P : PairTable D) (p : Value D × Value D) : Prop :=
  ∀ z ∈ A, ∃ c : D z, (p.1, ⟨z, c⟩) ∈ P ∧ (⟨z, c⟩, p.2) ∈ P

instance (A : Finset V) (P : PairTable D) : DecidablePred (supported A P) :=
  fun p => by unfold supported; infer_instance

def sweep (A : Finset V) (P : PairTable D) : PairTable D := P.filter (supported A P)

def settle (A : Finset V) : Nat → PairTable D → PairTable D × Nat
  | 0, P => (P, 0)
  | k+1, P =>
    let Q := sweep A P
    if Q = P then (P, 1)
    else
      let result := settle A k Q
      (result.1, result.2 + 1)

def propagate (Ts : List (ExplicitTable D)) : PairTable D × Nat :=
  let A := activeVariables Ts
  let P := initial Ts A
  settle A (P.card + 1) P

def badInput (Ts : List (ExplicitTable D)) : Prop :=
  (∃ x : V, Fintype.card (D x) = 0) ∨ ∃ T ∈ Ts, T.rows = ∅

instance : DecidablePred (badInput (D := D)) := fun Ts => by unfold badInput; infer_instance

def badPair (A : Finset V) (P : PairTable D) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ¬ ∃ (a : D x) (b : D y), (⟨x, a⟩, ⟨y, b⟩) ∈ P

instance (A : Finset V) (P : PairTable D) : Decidable (badPair A P) := by
  unfold badPair
  infer_instance

def allowed (A : Finset V) (P : PairTable D) : Finset (Value D) :=
  Finset.univ.filter (fun p => p.1 ∉ A ∨ (p, p) ∈ P)

def test (Ts : List (ExplicitTable D)) : Outcome D :=
  if badInput Ts then .reject
  else
    let A := activeVariables Ts
    let P := (propagate Ts).1
    if badPair A P then .reject
    else
      let U := allowed A P
      if U = Finset.univ then .certify else .restrict U

def inducedTable (U : Finset (Value D)) (T : ExplicitTable D) :
    ExplicitTable (fun x => caps U x) :=
  let p := fun r : ScopeTuple D T.scope => ∀ i, (⟨i.val, r i⟩ : Value D) ∈ U
  let rows := T.rows.filter p
  ⟨T.scope, rows.attach.image (fun r i =>
    ⟨r.val i, ((Finset.mem_filter (p := p)).mp r.property).2 i⟩)⟩

def induced (U : Finset (Value D)) (Ts : List (ExplicitTable D)) :
    List (ExplicitTable (fun x => caps U x)) :=
  Ts.map (inducedTable U)

end Recipe

/-- A value and the work charged for computing it in a finite-table scan.
Charges count comparisons of identifiers and visits to explicit records.
A finite set is scanned as its underlying nodup multiset. -/
abbrev TableWork (A : Type*) := A × Nat

namespace Measured

def atom (b : Bool) : TableWork Bool := (b, 1)

def both (p q : TableWork Bool) : TableWork Bool := (p.1 && q.1, p.2 + q.2 + 1)
def either (p q : TableWork Bool) : TableWork Bool := (p.1 || q.1, p.2 + q.2 + 1)
def neg (p : TableWork Bool) : TableWork Bool := (!p.1, p.2 + 1)

def anyFinset (s : Finset α) (p : α → TableWork Bool) : TableWork Bool :=
  let samples := s.val.map p
  (decide (∃ (b : TableWork Bool) (_ : b ∈ samples), b.1 = true), (samples.map Prod.snd).sum + 5*s.card + 1)

def allFinset (s : Finset α) (p : α → TableWork Bool) : TableWork Bool :=
  let samples := s.val.map p
  (decide (∀ b ∈ samples, b.1 = true), (samples.map Prod.snd).sum + 5*s.card + 1)

def anyList (s : List α) (p : α → TableWork Bool) : TableWork Bool :=
  let samples := s.map p
  (samples.any Prod.fst, (samples.map Prod.snd).sum + 5*s.length + 1)

def allList (s : List α) (p : α → TableWork Bool) : TableWork Bool :=
  let samples := s.map p
  (samples.all Prod.fst, (samples.map Prod.snd).sum + 5*s.length + 1)

/-- The filter and the bookkeeping pass can each evaluate the predicate. -/
def filter (s : Finset α) (p : α → TableWork Bool) : TableWork (Finset α) :=
  (s.filter (fun a => (p a).1 = true), 2 * (s.val.map (fun a => (p a).2)).sum + 5*s.card + 1)

def mem [DecidableEq α] (a : α) (s : Finset α) : TableWork Bool :=
  anyFinset s (fun b => atom (decide (a = b)))

theorem observed_mem [DecidableEq α] (a : α) (s : Finset α) :
    (mem a s).1 = true ↔ a ∈ s := by
  simp only [mem, anyFinset, decide_eq_true_eq, exists_prop, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, ht⟩
    have he : a = b := of_decide_eq_true ht
    exact he.symm ▸ hb
  · intro ha
    exact ⟨atom (decide (a = a)), ⟨a, ha, rfl⟩, decide_eq_true rfl⟩

variable [Fintype V] [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

def active (Ts : List (ExplicitTable D)) : TableWork (Finset V) :=
  filter Finset.univ (fun x => anyList Ts (fun T => mem x T.scope))

def pairProjection (T : ExplicitTable D) (p : Value D × Value D) : TableWork Bool :=
  let left := mem p.1.1 T.scope
  let right := mem p.2.1 T.scope
  let scan := left.2 + right.2 + 2
  if h : left.1 = true ∧ right.1 = true then
    let hx := (observed_mem p.1.1 T.scope).mp h.1
    let hy := (observed_mem p.2.1 T.scope).mp h.2
    let r := anyFinset T.rows (fun r =>
      both (atom (decide (r ⟨p.1.1, hx⟩ = p.1.2))) (atom (decide (r ⟨p.2.1, hy⟩ = p.2.2))))
    (r.1, scan + r.2 + 1)
  else (true, scan + 1)

def start (Ts : List (ExplicitTable D)) (A : Finset V) : TableWork (PairTable D) :=
  filter Finset.univ (fun p : Value D × Value D =>
    both (both (mem p.1.1 A) (mem p.2.1 A))
      (both (either (atom (decide (p.1 = p.2))) (atom (decide (p.1.1 ≠ p.2.1))))
        (allList Ts (fun T => pairProjection T p))))

def support (A : Finset V) (P : PairTable D) (p : Value D × Value D) : TableWork Bool :=
  allFinset A (fun z => anyFinset (Finset.univ : Finset (D z))
    (fun c => both (mem (p.1, ⟨z, c⟩) P) (mem (⟨z, c⟩, p.2) P)))

def sweep (A : Finset V) (P : PairTable D) : TableWork (PairTable D) :=
  filter P (support A P)

def settle (A : Finset V) : Nat → PairTable D → TableWork (PairTable D × Nat)
  | 0, P => ((P, 0), 0)
  | k+1, P =>
    let Q := sweep A P
    let step := Q.2 + Q.1.card + P.card + 2
    if Q.1.card = P.card then ((P, 1), step)
    else
      let result := settle A k Q.1
      ((result.1.1, result.1.2 + 1), step + result.2)

def invalid (Ts : List (ExplicitTable D)) : TableWork Bool :=
  either
    (anyFinset (Finset.univ : Finset V) (fun x =>
      (decide (Fintype.card (D x) = 0), 1 + Fintype.card (D x))))
    (anyList Ts (fun T => (decide (T.rows = ∅), 1 + T.rows.card)))

def emptyPair (A : Finset V) (P : PairTable D) : TableWork Bool :=
  anyFinset A (fun x => anyFinset A (fun y =>
    neg (anyFinset (Finset.univ : Finset (D x)) (fun a =>
      anyFinset (Finset.univ : Finset (D y)) (fun b => mem (⟨x, a⟩, ⟨y, b⟩) P)))))

def keep (A : Finset V) (P : PairTable D) : TableWork (Finset (Value D)) :=
  filter Finset.univ (fun p : Value D => either (neg (mem p.1 A)) (mem (p, p) P))

/-- This is the executable table test with work accounting. Cardinality tests
on subset outputs replace equality tests against their original sets. -/
def test (Ts : List (ExplicitTable D)) : TableWork (Outcome D) :=
  let bad := invalid Ts
  if bad.1 then (.reject, bad.2 + 1)
  else
    let R := Recipe.realTables Ts
    let A := active R
    let P := start R A.1
    let result := settle A.1 (P.1.card + 1) P.1
    let empty := emptyPair A.1 result.1.1
    let work := bad.2 + 2 * (Ts.length + 1) + A.2 + P.2 + (1 + P.1.card) +
      result.2 + empty.2 + 3
    if empty.1 then (.reject, work)
    else
      let U := keep A.1 result.1.1
      (if U.1.card = Fintype.card (Value D) then .certify else .restrict U.1,
        work + U.2 + 2 * (1 + Fintype.card (Value D)))

def tupleEq (T : OrderedTable D) (r s : ∀ i, D (T.scope i)) : TableWork Bool :=
  allFinset Finset.univ (fun i => atom (decide (r i = s i)))

/-- Bounds the sizes of the partial products used to enumerate scoped tuples,
even when the final product is empty. Repeated slots only increase this bound. -/
def enumerationSpace (T : OrderedTable D) : Nat :=
  ∏ i : Fin T.arity, (1 + Fintype.card (D (T.scope i)))

def collapse (T : OrderedTable D) : TableWork (ExplicitTable D) :=
  let scope := Recipe.collapseScope T
  let R := filter (Finset.univ : Finset (ScopeTuple D scope)) (fun r =>
    anyFinset T.rows (fun s => tupleEq T (Recipe.expand T r) s))
  -- Include formation and deduplication of the scope, and enumeration of partial tuples.
  (⟨scope, R.1⟩, R.2 + 10 * (1 + T.arity)^2 * enumerationSpace T)

/-- Test the original explicit ordered occurrences, with diagonal pullback performed first. -/
def orderedTest (Ts : List (OrderedTable D)) : TableWork (Outcome D) :=
  let tables := Ts.map collapse
  let result := test (tables.map Prod.fst)
  (result.1, result.2 + (tables.map Prod.snd).sum + 5 * Ts.length + 1)

end Measured

def orderedInputSize (V : Type v) (D : V → Type u) [Fintype V] [∀ x, Fintype (D x)]
    (Ts : List (OrderedTable D)) : Nat :=
  Fintype.card V + valueCount V D +
    (Ts.map (fun T => 1 + T.arity + T.rows.card * (1 + T.arity))).sum

namespace Spec

variable [Fintype V] [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

def collapseType := OrderedTable D → ExplicitTable D

def collapseExact (collapse : collapseType (D := D)) : Prop :=
  ∀ T (r : ScopeTuple D (collapse T).scope),
    ∃ h : (collapse T).scope = Finset.univ.image T.scope,
      r ∈ (collapse T).rows ↔
        (fun i => r ⟨T.scope i, h.symm ▸ Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, rfl⟩⟩) ∈ T.rows

def collapseSound (collapse : collapseType (D := D)) : Prop :=
  (∀ T (a : ∀ x, D x), (collapse T).toTable.holdsSpec a ↔ T.Holds a) ∧
  ∀ {m} (f : DomainOperations D m) T, T.Closed f →
    (collapse T).toTable.CompatibleSpec (WalksSpec.domainAlgebras f)

/-- Produce the fixed-point relation and count the actual sweeps. -/
def propagateType := List (ExplicitTable D) → PairTable D × Nat

def propagateSound (propagate : propagateType (D := D)) : Prop :=
  ∀ {m} (f : DomainOperations D m) (Ts : List (ExplicitTable D)),
    (∀ x a, f x (fun _ => a) = a) →
    (explicitTableInstance Ts).CompatibleSpec (WalksSpec.domainAlgebras f) →
    let result := propagate Ts
    let I := explicitTableInstance Ts
    Stable Ts result.1 ∧ Closed f Ts result.1 ∧
    (∀ x y a b, Feasible result.1 x y a b → Starts Ts x y a b) ∧
    (∀ a ∈ I.solutionsSpec, ∀ x y, activeSpec Ts x → activeSpec Ts y →
      Feasible result.1 x y (a x) (a y)) ∧
    ∀ d : Nat, (∀ x, Fintype.card (D x) ≤ d) →
      result.2 ≤ (Fintype.card V)^2 * d^2 + 1

def testType := List (ExplicitTable D) → Outcome D

def testSound (test : testType (D := D)) : Prop :=
  ∀ {m} (f : DomainOperations D m) (Ts : List (ExplicitTable D)),
    (∀ x a, f x (fun _ => a) = a) →
    (explicitTableInstance Ts).CompatibleSpec (WalksSpec.domainAlgebras f) →
    Correct f Ts (test Ts)

def inducedType :=
  (allowed : Finset (Value D)) → List (ExplicitTable D) →
    List (ExplicitTable (fun x => caps allowed x))

def inducedExact (induced : inducedType (D := D)) : Prop :=
  ∀ allowed Ts, explicitTableInstance (induced allowed Ts) =
    (explicitTableInstance Ts).capSpec (caps allowed)

def collapseSize (collapse : collapseType (D := D)) : Prop :=
  ∀ (d : Nat), (∀ x, Fintype.card (D x) ≤ d) → ∀ T,
    (collapse T).scope.card ≤ T.arity ∧
      Fintype.card (ScopeTuple D (collapse T).scope) ≤ (d + 1)^T.arity

end Spec

-- Closed expected propositions. The executable witnesses live in Recipe and Measured.
namespace Spec

def collapseRowsExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)], collapseExact (Recipe.collapse (D := D))

def collapseSoundExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)], collapseSound (Recipe.collapse (D := D))

def collapseSizeExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)], collapseSize (Recipe.collapse (D := D))

def propagateExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)], propagateSound (Recipe.propagate (D := D))

def testExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)], testSound (Recipe.test (D := D))

def inducedExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)], inducedExact (Recipe.induced (D := D))

def sweepWorkExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] (A : Finset V) (P : PairTable D),
    (Measured.sweep A P).1 = Recipe.sweep A P ∧
    (Measured.sweep A P).2 ≤ 100 * (1 + Fintype.card V + valueCount V D)^6

def measuredTestExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] (Ts : List (ExplicitTable D)),
    (Measured.test Ts).1 = Recipe.test Ts ∧
    (Measured.test Ts).2 ≤ 1000 * (1 + inputSize V D Ts)^10

def orderedTestExpected : Prop :=
  ∀ {V : Type v} {D : V → Type u} [Fintype V] [DecidableEq V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] (Ts : List (OrderedTable D)),
    let normalized := Ts.map Recipe.collapse
    (∀ a : ∀ x, D x,
      a ∈ (explicitTableInstance normalized).solutionsSpec ↔ ∀ T ∈ Ts, T.Holds a) ∧
    (∀ {m} (f : DomainOperations D m), (∀ x a, f x (fun _ => a) = a) →
      (∀ T ∈ Ts, T.Closed f) → Correct f normalized (Measured.orderedTest Ts).1) ∧
    ∀ d k, (∀ x, Fintype.card (D x) ≤ d) → (∀ T ∈ Ts, T.arity ≤ k) →
      (Measured.orderedTest Ts).2 ≤
        10000 * (1 + k + (d+1)^k)^12 * (1 + orderedInputSize V D Ts)^10

end Spec
end TopicsUA.CSP.PairPropagation
