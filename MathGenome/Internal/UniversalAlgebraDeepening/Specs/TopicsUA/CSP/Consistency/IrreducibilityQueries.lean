import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.LinkedComponents
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Interval.Finset.Fin

namespace TopicsUA.CSP.IrreducibilityQueriesSpec

open UniversalAlgebra

universe u v
variable {V : Type v} {D : V → Type u}

abbrev Label (d : Nat) (X : Type u) := X → Fin (d + 1)
abbrev Run (D : V → Type u) (d : Nat) := Σ x, Label d (D x)
abbrev Pin (D : V → Type u) (d : Nat) := Run D d × (Σ x, D x)
abbrev Labels (D : V → Type u) (d : Nat) := ∀ x, Option (Label d (D x))

def Refines {X : Type u} {d : Nat} (f g : Label d X) : Prop :=
  ∀ a b, f a = f b → g a = g b

instance {X : Type u} [Fintype X] {d : Nat} (f g : Label d X) :
    Decidable (Refines f g) := inferInstanceAs (Decidable (∀ a b, _ → _))

def Proper {X : Type u} {d : Nat} (f : Label d X) : Prop :=
  ∃ a b, f a ≠ f b

instance {X : Type u} [Fintype X] {d : Nat} (f : Label d X) :
    Decidable (Proper f) := inferInstanceAs (Decidable (∃ a b, _ ≠ _))

def Preserved {X : Type u} {d n : Nat} (w : (Fin n → X) → X) (f : Label d X) : Prop :=
  ∀ a b : Fin n → X, (∀ i, f (a i) = f (b i)) → f (w a) = f (w b)

instance {X : Type u} [Fintype X] {d n : Nat} (w : (Fin n → X) → X) (f : Label d X) :
    Decidable (Preserved w f) :=
  inferInstanceAs (Decidable (∀ a b : Fin n → X, (∀ i, _ = _) → _ = _))

def candidates {X : Type u} [Fintype X] [DecidableEq X] {d n : Nat} (w : (Fin n → X) → X) :
    Finset (Label d X) :=
  Finset.univ.filter fun f => Proper f ∧ Preserved w f

def maximalSeeds {X : Type u} [Fintype X] [DecidableEq X] {d n : Nat} (w : (Fin n → X) → X) :
    Finset (Label d X) :=
  let pool := candidates w
  pool.filter fun f => ∀ g ∈ pool, Refines f g → Refines g f

def starts [DecidableEq V] [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d n : Nat}
    (w : DomainOperations D n) : Finset (Run D d) :=
  Finset.univ.sigma fun x => maximalSeeds (w x)

/-- Compute the label carried to a target value by the rows of a single table.
The comparison of all the rows rejects the transport if images of distinct labels overlap. -/
def transport [∀ x, DecidableEq (D x)] {d : Nat}
    (T : ExplicitTable D) (i j : T.scope) (f : Label d (D i.val)) :
    Option (Label d (D j.val)) :=
  let pairs := T.rows.image fun r => (r j, f (r i))
  let g : Label d (D j.val) := fun b =>
    (pairs.filter fun p => p.1 = b).sup Prod.snd
  if ∀ r ∈ T.rows, f (r i) = g (r j) then some g else none

variable [DecidableEq V]

def tryEdge [∀ x, DecidableEq (D x)] {d : Nat} (T : ExplicitTable D)
    (s : Labels D d) (x y : V) : Option (Label d (D y)) :=
  if hx : x ∈ T.scope then
    if hy : y ∈ T.scope then
      (s x).bind (transport T ⟨x, hx⟩ ⟨y, hy⟩)
    else none
  else none

def lookupLabels {d : Nat} (entries : List (Σ x, Option (Label d (D x)))) (y : V) :
    Option (Label d (D y)) :=
  (entries.findSome? fun e => if h : e.1 = y then some (h ▸ e.2) else none).join

def nextLabel [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (s : Labels D d) (y : V) :
    Option (Label d (D y)) :=
  (s y).orElse fun _ =>
    vars.findSome? fun x => tables.findSome? fun T => tryEdge T s x y

/-- A supplied enumeration fixes the deterministic order of propagation. -/
def round [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (s : Labels D d) : Labels D d :=
  let entries := vars.map fun y => (⟨y, nextLabel vars tables s y⟩ : Σ x, Option (Label d (D x)))
  lookupLabels entries

/-- Stored list of labels for one propagation stage, in the supplied variable order. -/
structure StoredLabels (D : V → Type u) (d : Nat) where
  entries : List (Σ x, Option (Label d (D x)))

instance {d : Nat} : CoeFun (StoredLabels D d) (fun _ => Labels D d) :=
  ⟨fun s => lookupLabels s.entries⟩

def initialLabel {d : Nat} (seed : Run D d) : Labels D d :=
  fun y => if h : seed.1 = y then some (h ▸ seed.2) else none

def storedStages [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) : Nat → StoredLabels D d
  | 0 => ⟨vars.map fun y => ⟨y, initialLabel seed y⟩⟩
  | k + 1 =>
    let prev := storedStages vars tables seed k
    ⟨vars.map fun y => ⟨y, nextLabel vars tables prev y⟩⟩

def stages [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) (k : Nat) : Labels D d :=
  storedStages vars tables seed k

def run [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) : StoredLabels D d :=
  storedStages vars tables seed vars.length

def reached [Fintype V] {d : Nat} (s : Labels D d) : Finset V :=
  Finset.univ.filter fun x => (s x).isSome

def projectTable [∀ x, DecidableEq (D x)] (U : Finset V) (T : ExplicitTable D) :
    ExplicitTable (fun x : U => D x.val) :=
  let p := T.scope.subtype (· ∈ U)
  ⟨p, T.rows.image fun r i => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩⟩

def projection [∀ x, DecidableEq (D x)] (U : Finset V) (tables : List (ExplicitTable D)) :
    TableInstance (fun x : U => D x.val) :=
  explicitTableInstance (tables.map (projectTable U))

/-- Query data contain all projected tables and the allowed values of each retained variable.
A row is allowed in the query precisely when all its entries belong to the indicated caps. -/
structure Query (D : V → Type u) where
  retained : Finset V
  tables : List (ExplicitTable (fun x : retained => D x.val))
  caps : ∀ x : retained, Finset (D x.val)

def Query.Solvable (q : Query D) : Prop :=
  ((explicitTableInstance q.tables).capSpec fun x => (q.caps x : Set (D x.val))).SolvableSpec

def Query.Rows [∀ x, DecidableEq (D x)] (q : Query D)
    (T : ExplicitTable (fun x : q.retained => D x.val)) :
    Finset (ScopeTuple (fun x : q.retained => D x.val) T.scope) :=
  T.rows.filter fun r => ∀ i : T.scope, r i ∈ q.caps i.val

def Query.singletonOnly (q : Query D) : Prop := ∀ x, (q.caps x).card ≤ 1

instance (q : Query D) : Decidable q.singletonOnly :=
  inferInstanceAs (Decidable (∀ x : q.retained, _ ≤ _))

def Query.reply [∀ x, DecidableEq (D x)] (oracle : Query D → Bool) (q : Query D) : Bool :=
  if q.singletonOnly then
    decide (∀ x, (q.caps x).Nonempty) &&
      q.tables.all (fun T => decide (q.Rows T).Nonempty)
  else oracle q

def pinCaps [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d : Nat}
    (s : Labels D d) (x : reached s) (a : D x.val) (y : reached s) : Finset (D y.val) :=
  if e : x = y then {e ▸ a}
  else
    let sourceLabel := (s x.val).map (fun f => f a)
    let target := s y.val
    Finset.univ.filter (fun b => target.map (fun f => f b) = sourceLabel)

def pinQuery [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d : Nat} (s : Labels D d)
    (tables : List (ExplicitTable D)) (x : reached s) (a : D x.val) : Query D :=
  let U := reached s
  ⟨U, tables.map (projectTable U), pinCaps s x a⟩

/-- A completed propagation and projection, with the failing endpoint. It admits
any new pin at the same tested variable without repeating propagation or projection. -/
structure FailedPin (D : V → Type u) [Fintype V] (d : Nat) where
  seed : Run D d
  labels : StoredLabels D d
  tables : List (ExplicitTable (fun x : reached labels => D x.val))
  tested : reached labels
  value : D tested.val

def FailedPin.endpoint [Fintype V] {d : Nat} (p : FailedPin D d) : Pin D d :=
  (p.seed, ⟨p.tested.val, p.value⟩)

def FailedPin.repin [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d : Nat}
    (p : FailedPin D d) (a : D p.tested.val) : Query D :=
  ⟨reached p.labels, p.tables, pinCaps p.labels p.tested a⟩

def preparePin [Fintype V] [∀ x, DecidableEq (D x)] {d : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (p : Pin D d) : Option (FailedPin D d) :=
  let labels := run vars tables p.1
  let U := reached labels
  if h : p.2.1 ∈ U then
    some ⟨p.1, labels, tables.map (projectTable U), ⟨p.2.1, h⟩, p.2.2⟩
  else none

def pins [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n) :
    Finset (Pin D d) :=
  ((starts w).product Finset.univ).filter fun p =>
    (run vars tables p.1 p.2.1).isSome

def failures [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (oracle : Query D → Bool) : Finset (Pin D d) :=
  (pins vars tables w).filter fun p =>
    let labels := run vars tables p.1
    if h : p.2.1 ∈ reached labels then
      (pinQuery labels tables ⟨p.2.1, h⟩ p.2.2).reply oracle = false
    else False

def failureRecords [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (oracle : Query D → Bool) : Multiset (FailedPin D d) :=
  (failures vars tables w oracle).val.filterMap (preparePin vars tables)

def ParentConditions [Fintype V] [∀ x, Fintype (D x)] {n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (d r : Nat) : Prop :=
  let I := explicitTableInstance tables
  vars.Nodup ∧ (∀ x, x ∈ vars) ∧ (∀ x, Nonempty (D x)) ∧
  (∀ x, Fintype.card (D x) ≤ d) ∧
  (∀ T ∈ tables, T.rows.Nonempty ∧ T.scope.card ≤ r) ∧
  3 ≤ n ∧ WalksSpec.specialWNUFamily w ∧
  I.CycleConsistentSpec ∧ I.CompatibleSpec (WalksSpec.domainAlgebras w) ∧
  I.ScopeConnectedSpec ∧ (∀ x, I.UsedSpec x)

/-- Correctness of a single binary propagation for a subdirect table. -/
def transportCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [∀ x, DecidableEq (D x)] {d n : Nat}
    (w : DomainOperations D n) (T : ExplicitTable D) (i j : T.scope)
    (f : Label d (D i.val)),
    T.toTable.SubdirectSpec →
    T.toTable.CompatibleSpec (WalksSpec.domainAlgebras w) →
    (∀ g, transport T i j f = some g ↔ ∀ a b, T.toTable.binarySpec i j a b → f a = g b) ∧
    (∀ g, transport T i j f = some g →
      Set.range g = Set.range f ∧ (Preserved (w i.val) f → Preserved (w j.val) g))

/-- Every pair of endpoints admitted by the walk receives the same label. -/
def WalkCarries {I : TableInstance D} {d : Nat} {x y : V}
    (p : I.Walk x y) (f : Label d (D x)) (g : Label d (D y)) : Prop :=
  ∀ a b, p.relSpec a b → f a = g b

/-- Labels at every stage are witnessed by walks from the seed. A walk transporting
the same seed to that variable always gives the same labels. -/
def pathIndependentLabels : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    ∀ (k : Nat) (y : V) (g : Label d (D y)), stages vars tables seed k y = some g →
      let I := explicitTableInstance tables
      (∃ p : I.Walk seed.1 y, WalkCarries p seed.2 g) ∧
      (∀ (q : I.Walk seed.1 y) (g' : Label d (D y)), WalkCarries q seed.2 g' → g' = g) ∧
      Set.range g = Set.range seed.2 ∧ Proper g ∧
      ∃ θ : Congruence (WalksSpec.domainAlgebras w y), ∀ a b, θ a b ↔ g a = g b

/-- For this fixed projection, completing the pins at a variable yields exactly its
unary solution projection. This also gives a necessary condition for an ambient solution. -/
def pinProjection : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    ∀ (x : reached (run vars tables seed)) (a : D x.val),
      let q := pinQuery (run vars tables seed) tables x a
      (q.Solvable ↔ a ∈ (projection (reached (run vars tables seed)) tables).solutionUnarySpec x) ∧
      (a ∈ (explicitTableInstance tables).solutionUnarySpec x.val → q.Solvable)

/-- Every given solution of the fixed projection satisfies the caps for its own pin. -/
def projectedSolutionCaps : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    let labels := run vars tables seed
    ∀ (x : reached labels) (a : ∀ y : reached labels, D y.val),
      a ∈ (projection (reached labels) tables).solutionsSpec →
      ∀ y : reached labels, a y ∈ (pinQuery labels tables x (a x)).caps y

/-- Every possible recursive call decreases the maximum domain size. Singleton-only calls
are handled by direct evaluation of the unique assignment. -/
def smallerQueries : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    ∀ (x : reached (run vars tables seed)) (a : D x.val),
      let q := pinQuery (run vars tables seed) tables x a
      ∀ y : q.retained, (q.caps y).Nonempty ∧ (q.caps y).card < Fintype.card (D y.val)

/-- Each cap is closed under the designated operation, including the pinned singleton. -/
def queryCapsCompatible : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    ∀ (x : reached (run vars tables seed)) (a : D x.val),
      let q := pinQuery (run vars tables seed) tables x a
      ∀ y : q.retained,
        IsSubuniverse (WalksSpec.domainAlgebras w y.val) (q.caps y : Set (D y.val))

/-- Success of the pin decision is exact at each value of the fixed projected instance. -/
def pinReplyCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    ∀ (x : reached (run vars tables seed)) (a : D x.val) (oracle : Query D → Bool),
      let q := pinQuery (run vars tables seed) tables x a
      (¬ q.singletonOnly → (oracle q = true ↔ q.Solvable)) →
      (q.reply oracle = true ↔
        a ∈ (projection (reached (run vars tables seed)) tables).solutionUnarySpec x)

/-- Correct replies to the generated nonsingleton pins make every failed pin
impossible in the ambient instance. If no pins fail, every DB04 projection
witness has subdirect solutions. -/
def checkCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (oracle : Query D → Bool),
    (∀ (seed : Run D d), seed ∈ starts w →
      ∀ (x : reached (run vars tables seed)) (a : D x.val),
        let q := pinQuery (run vars tables seed) tables x a
        ¬ q.singletonOnly → (oracle q = true ↔ q.Solvable)) →
    let bad := failures (d := d) vars tables w oracle
    (∀ p ∈ bad, p.2.2 ∉ (explicitTableInstance tables).solutionUnarySpec p.2.1) ∧
    (bad = ∅ → (explicitTableInstance tables).IrreducibleSpec)

/-- The records contain exactly the failed endpoints. Pins in any record use the same
projected tables and coincide with the original run's pin queries. -/
def failureRecordsCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (oracle : Query D → Bool),
    let records := failureRecords (d := d) vars tables w oracle
    (∀ p, p ∈ failures vars tables w oracle ↔ ∃ rec ∈ records, rec.endpoint = p) ∧
    (∀ rec ∈ records,
      ∀ a : D rec.tested.val,
        ∃ x : reached (run vars tables rec.seed), ∃ e : x.val = rec.tested.val,
          rec.repin a = pinQuery (run vars tables rec.seed) tables x (e.symm ▸ a))

def Query.maximumDomainSize (q : Query D) : Nat :=
  Finset.univ.sup fun x : q.retained => (q.caps x).card

def maximumDomainSize [Fintype V] (D : V → Type u) [∀ x, Fintype (D x)] : Nat :=
  Finset.univ.sup fun x : V => Fintype.card (D x)

def recursiveDomainDecrease : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d), seed ∈ starts w →
    ∀ (x : reached (run vars tables seed)) (a : D x.val),
      (pinQuery (run vars tables seed) tables x a).maximumDomainSize < maximumDomainSize D

/-- A recursive oracle defined below the parent's maximum domain size only needs
to answer the generated nonsingleton pins correctly. -/
def checkCorrectOfSmaller : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (oracle : (q : Query D) → q.maximumDomainSize < maximumDomainSize D → Bool),
    (∀ (seed : Run D d), seed ∈ starts w →
      ∀ (x : reached (run vars tables seed)) (a : D x.val),
        let q := pinQuery (run vars tables seed) tables x a
        ∀ hq : q.maximumDomainSize < maximumDomainSize D,
          ¬ q.singletonOnly → (oracle q hq = true ↔ q.Solvable)) →
    let bad := failures (d := d) vars tables w fun q =>
      if hq : q.maximumDomainSize < maximumDomainSize D then oracle q hq else false
    (∀ p ∈ bad, p.2.2 ∉ (explicitTableInstance tables).solutionUnarySpec p.2.1) ∧
    (bad = ∅ → (explicitTableInstance tables).IrreducibleSpec)

/-- The direct branch computes satisfiability when all query caps have at most one value. -/
def singletonQueries : Prop :=
  ∀ {V : Type v} {D : V → Type u} [∀ x, DecidableEq (D x)]
    (q : Query D) (oracle : Query D → Bool), q.singletonOnly →
    (q.reply oracle = true ↔ q.Solvable)

/-- Count the callback work in a short-circuiting search. -/
def countedSearch {A B : Type*} (f : A → Option B × Nat) : List A → Option B × Nat
  | [] => (none, 0)
  | x :: xs =>
    let u := f x
    match u.1 with
    | some b => (some b, u.2)
    | none =>
      let v := countedSearch f xs
      (v.1, u.2 + v.2)

def weightedNextLabel [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (s : Labels D d) (y : V)
    (charge : ExplicitTable D → Nat) : Option (Label d (D y)) × Nat :=
  match s y with
  | some f => (some f, 0)
  | none => countedSearch
      (fun x => countedSearch (fun T => (tryEdge T s x y, charge T)) tables) vars

def countedNextLabel [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (s : Labels D d) (y : V) :
    Option (Label d (D y)) × Nat :=
  weightedNextLabel vars tables s y (fun _ => 1)

open scoped BigOperators

def propagationAttempts [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) : Nat :=
  ∑ k ∈ Finset.range vars.length,
    ((vars.map fun y => (countedNextLabel vars tables (stages vars tables seed k) y).2).sum)

/-- Projection is charged for scanning the reached set, the scope membership tests,
and the row projection and image deduplication. Tuple comparison is charged by arity. -/
def projectionCharge (N : Nat) (tables : List (ExplicitTable D)) : Nat :=
  N * (N + 1) + (tables.map fun T =>
    (T.scope.card + 1) * (N + 1 + (T.rows.card + 1)^2)).sum

/-- Full scans of all label maps, all value pairs and all pairs of operation inputs.
The maximality test scans a pool of at most `s` candidates for each label map. -/
def partitionCharge (s k m : Nat) : Nat :=
  (s+1)^2 * (k+1) * (m+1) *
    (8 + k^2 + k^(2*m) * (m+3) + 2*k^2)

def startingCharge [Fintype V] (D : V → Type u) [∀ x, Fintype (D x)] (d m : Nat) : Nat :=
  ∑ x : V, partitionCharge ((d+1)^Fintype.card (D x)) (Fintype.card (D x)) m

/-- A full propagation pass can test every ordered pair in the supplied variable list
against every original table. This is the budget for all the passes of a run. -/
def propagationSlots (vars : List V) (tables : List (ExplicitTable D)) : Nat :=
  vars.length * (vars.length * (vars.length * tables.length))

/-! Charges use table operations: comparing indices or entries, inspecting or writing a
list cell, or evaluating a designated operation on one tuple in its fixed finite table.
Scope membership and label lookup can use linear scans. Row images are charged for
pairwise deduplication and comparison of tuples in every coordinate. -/

/-- One attempted edge. The previous label uses either a seed map on at most `d` values
or a stored image with at most `R` rows. The charge covers scope membership, one
lookup in the previous stage, the image of the original rows and the disjointness
check, which can compare each original row against the whole image. -/
def edgeCharge (N d R scopeSize rowCount : Nat) : Nat :=
  (N+1) + 2*(scopeSize+1) + 32*(rowCount+1)*(scopeSize+1)*(d+R+rowCount+1)

def stageCharge (N : Nat) : Nat :=
  N + 1 + N * N * (2*N+4)

def runCharge [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) (R : Nat) : Nat :=
  stageCharge vars.length +
    ∑ k ∈ Finset.range vars.length,
      (vars.map fun y => (weightedNextLabel vars tables (stages vars tables seed k) y
        (fun T => edgeCharge vars.length d R T.scope.card T.rows.card)).2).sum

/-- Evaluate one cap by looking up the two labels and scanning the target domain. -/
def capCharge (N d R : Nat) : Nat :=
  (d+1)*(4*(N+1)+8*(d+R+1))

/-- Bound the direct branch including both scans of the caps and testing every
projected row against the caps on its scope. -/
def directReplyCharge (N d r R M : Nat) : Nat :=
  1 + 2*(N+1)*(capCharge N d R+1) +
    M*(R+1)*(r+1)*(capCharge N d R+d+6)

/-- Restricting an ambient solution solves every projected table, including those
whose retained subscope is empty. -/
def projectSound : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    (tables : List (ExplicitTable D)) (U : Finset V) (a : ∀ x, D x),
    a ∈ (explicitTableInstance tables).solutionsSpec →
    (fun x : U => a x.val) ∈ (projection U tables).solutionsSpec

private def typeOf {α : Sort*} (_ : α) := α

def runType := typeOf (@run)
def pinQueryType := typeOf (@pinQuery)
def failuresType := typeOf (@failures)
def failureRecordsType := typeOf (@failureRecords)

def runValue : runType := @run
def pinQueryValue : pinQueryType := @pinQuery
def failuresValue : failuresType := @failures
def failureRecordsValue : failureRecordsType := @failureRecords

/-- Bounds for enumeration, propagation attempts and the dimensions of emitted query data. -/
def enumerationBounds : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r),
    (starts (d := d) w).card ≤ vars.length * (d + 1)^d ∧
    (pins (d := d) vars tables w).card ≤ vars.length^2 * d * (d + 1)^d ∧
    ((starts (d := d) w).card * Fintype.card (Σ x, D x) +
      2 * (pins (d := d) vars tables w).card) * propagationSlots vars tables ≤
      3 * vars.length^5 * d * (d + 1)^d * tables.length ∧
    (∀ (seed : Run D d) (k : Nat), (storedStages vars tables seed k).entries.length = vars.length) ∧
    (∀ T ∈ tables, T.rows.card ≤ d^r) ∧
    (∀ (seed : Run D d) (x : reached (run vars tables seed)) (a : D x.val),
      let q := pinQuery (run vars tables seed) tables x a
      q.retained.card ≤ vars.length ∧ q.tables.length = tables.length ∧
      (∀ T ∈ q.tables, T.scope.card ≤ r ∧ T.rows.card ≤ d^r) ∧
      ∀ y, (q.caps y).card ≤ d)

/-- The measured edge attempts use the exact short-circuit search, including the skipped
search for an already labeled variable. Projection and partition charges use full scans. -/
def localScanBounds : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r),
    (∀ (s : Labels D d) y, (countedNextLabel vars tables s y).1 = nextLabel vars tables s y) ∧
    (∀ seed : Run D d, propagationAttempts vars tables seed ≤ propagationSlots vars tables) ∧
    startingCharge D d n ≤ vars.length * partitionCharge ((d+1)^d) d n ∧
    2 * (pins (d := d) vars tables w).card * projectionCharge vars.length tables ≤
      2 * (vars.length^2 * d * (d+1)^d) *
        (vars.length * (vars.length+1) +
          tables.length * ((r+1) * (vars.length+1 + (d^r+1)^2)))

/-- Polynomial charges for all propagation calls and all projection and cap scans.
The bound counts run calls before the reached-variable filter, the failed-pin test,
and the construction of each stored failure record. -/
def tableWorkBounds : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r),
    let N := vars.length
    let M := tables.length
    let R := d^r
    let P := N^2 * d * (d+1)^d
    let B := stageCharge N + propagationSlots vars tables * edgeCharge N d R r R
    let C := (N+1)*capCharge N d R + directReplyCharge N d r R M
    (∀ (s : Labels D d) y charge,
        (weightedNextLabel vars tables s y charge).1 = nextLabel vars tables s y) ∧
    (∀ seed : Run D d, runCharge vars tables seed R ≤ B) ∧
    ((starts (d := d) w).card * Fintype.card (Σ x, D x) +
      2*(pins (d := d) vars tables w).card) * B ≤ 3*P*B ∧
    2*(pins (d := d) vars tables w).card * (projectionCharge N tables + C) ≤
      2*P * (N*(N+1) + M*((r+1)*(N+1+(R+1)^2)) + C)

/-- A nonempty table projected onto the empty scope gives the full nullary table. -/
def nullaryProjectionFull : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    (U : Finset V) (T : ExplicitTable D), T.rows.Nonempty →
    (projectTable U T).scope = ∅ → (projectTable U T).toTable.rows = Set.univ

/-- A used scope component inherits the hypotheses of the test. Full nullary
projections are permitted, so the algorithm may keep every projected occurrence. -/
def componentInput : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (tables : List (ExplicitTable D)) (w : DomainOperations D n) (r : Nat),
    (∀ x, Nonempty (D x)) → (∀ x, Fintype.card (D x) ≤ d) →
    (∀ T ∈ tables, T.rows.Nonempty ∧ T.scope.card ≤ r) →
    3 ≤ n → WalksSpec.specialWNUFamily w →
    let I := explicitTableInstance tables
    I.CycleConsistentSpec → I.CompatibleSpec (WalksSpec.domainAlgebras w) →
    ∀ (U : Finset V) (z : V), I.UsedSpec z →
      (∀ y, y ∈ U ↔ I.scopeGraphSpec.Reachable z y) →
      ∀ (vars : List U), vars.Nodup → (∀ y, y ∈ vars) →
        ParentConditions vars (tables.map (projectTable U)) (fun y => w y.val) d r

/-- A connected projection retaining an unused variable has only that variable,
and all of its tables are true nullary projections. -/
def freeWitnessSubdirect : Prop :=
  ∀ {V : Type v} {D : V → Type u} (tables : List (ExplicitTable D)),
    (∀ T ∈ tables, T.rows.Nonempty) →
    ∀ (J : (explicitTableInstance tables).ProjectionInstance) (x : J.retained),
      J.toInstanceSpec.ScopeConnectedSpec →
      ¬ (explicitTableInstance tables).UsedSpec x.val →
      J.toInstanceSpec.SubdirectSolutionsSpec

/-- If each scope component passes the test, the whole instance is irreducible. -/
def componentwise : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] (tables : List (ExplicitTable D)),
    (∀ x, Nonempty (D x)) → (∀ T ∈ tables, T.rows.Nonempty) →
    (let I := explicitTableInstance tables
     ∀ U : Finset V, (∃ x : V, I.UsedSpec x ∧ ∀ y, y ∈ U ↔ I.scopeGraphSpec.Reachable x y) →
       (projection U tables).IrreducibleSpec) →
    (explicitTableInstance tables).IrreducibleSpec


section MeasuredScans

open LinkedComponentsSpec (Scan scanFinset scanList)

abbrev Measured (X : Type*) := X × Nat

/-- Each element visit is charged in addition to its callback. The evaluated
callbacks are kept in a list for the output and the work total. -/
def measuredListMap {X Y : Type*} (xs : List X) (f : X → Measured Y) : Measured (List Y) :=
  let results := xs.map f
  (results.map Prod.fst, (results.map fun r => r.2 + 1).sum)

def measuredBagMap {X Y : Type*} (xs : Multiset X) (f : X → Measured Y) : Measured (Multiset Y) :=
  let results := xs.map f
  (results.map Prod.fst, (results.map fun r => r.2 + 1).sum)

def measuredFilterMap {X Y : Type*} (xs : Multiset X) (f : X → Measured (Option Y)) :
    Measured (Multiset Y) :=
  let results := measuredBagMap xs f
  (results.1.filterMap id, results.2 + xs.card)

theorem measuredFilterMap_value {X Y : Type*} (xs : Multiset X)
    (f : X → Measured (Option Y)) :
    (measuredFilterMap xs f).1 = xs.filterMap (fun x => (f x).1) := by
  simp [measuredFilterMap, measuredBagMap, Multiset.map_map, Multiset.filterMap_map, Function.comp_def]

def measuredFilter {X : Type*} (s : Finset X) (test : X → Scan) : Measured (Finset X) :=
  let keep (x : X) := let a := test x; (Option.guard (fun _ => a.1) x, a.2)
  let run := measuredFilterMap s.val keep
  (⟨run.1, by
    rw [measuredFilterMap_value]
    have e : (fun x => (keep x).1) = Option.guard (fun x => (test x).1 = true) := by
      funext x
      cases (test x).1 <;> rfl
    rw [e, Multiset.filterMap_eq_filter]
    exact s.nodup.filter _⟩, run.2)

/-- Charge a scan of all mapped rows and pairwise equality tests for deduplication.
The equality charge is in coordinate comparisons. -/
def measuredImage {X Y : Type*} [DecidableEq Y] (s : Finset X)
    (f : X → Measured Y) (eqCharge : Nat) : Measured (Finset Y) :=
  let run := measuredBagMap s.val f
  (run.1.toFinset, run.2 + s.card * (s.card + 1) * (eqCharge + 1))

def measuredAll {X : Type*} (s : Finset X) (test : X → Scan) : Scan :=
  let rejects := scanFinset s fun x => let r := test x; (!r.1, r.2 + 1)
  (!rejects.1, rejects.2)

def measuredListAll {X : Type*} (xs : List X) (test : X → Scan) : Scan :=
  let rejects := scanList xs fun x => let r := test x; (!r.1, r.2 + 1)
  (!rejects.1, rejects.2)

def measuredBoth (p q : Scan) : Scan := (p.1 && q.1, p.2 + q.2 + 1)
def measuredImplies (p q : Scan) : Scan := (!p.1 || q.1, p.2 + q.2 + 1)

def measureEntry {d : Nat} (s : StoredLabels D d) (y : V) :
    Measured (Option (Label d (D y))) :=
  let entry := countedSearch (fun e : Σ x, Option (Label d (D x)) =>
    (if h : e.1 = y then some (h ▸ e.2) else none, 2)) s.entries
  (entry.1.join, entry.2 + 1)

def carriedLabel [∀ x, DecidableEq (D x)] {d : Nat} (y : V)
    (pairs : Finset (D y × Fin (d+1))) (b : D y) : Measured (Fin (d+1)) :=
  let scored := measuredFilter pairs fun p => (decide (p.1 = b), 1)
  (scored.1.sup Prod.snd, scored.2 + 2 * scored.1.card + 1)

def measuredTransport [∀ x, DecidableEq (D x)] {d : Nat} (T : ExplicitTable D)
    (i j : T.scope) (f : Label d (D i.val)) (readCharge : Nat) :
    Measured (Option (Label d (D j.val))) :=
  let pairData := measuredImage T.rows
    (fun r => ((r j, f (r i)), 2*(T.scope.card+1)+readCharge)) 2
  let agree := measuredAll T.rows fun r =>
    let target := carriedLabel j.val pairData.1 (r j)
    (decide (f (r i) = target.1), 2*(T.scope.card+1)+readCharge+target.2+1)
  if agree.1 then
    (some fun b => (carriedLabel j.val pairData.1 b).1, pairData.2+agree.2+1)
  else (none, pairData.2+agree.2+1)

def measuredEdge [∀ x, DecidableEq (D x)] {d : Nat} (T : ExplicitTable D)
    (s : StoredLabels D d) (x y : V) (readCharge : Nat) :
    Measured (Option (Label d (D y))) :=
  let scopeWork := 2 * (T.scope.card + 1) + 1
  if hx : x ∈ T.scope then
    if hy : y ∈ T.scope then
      let lookup := measureEntry s x
      match lookup.1 with
      | none => (none, scopeWork + lookup.2)
      | some f =>
        let t := measuredTransport T ⟨x, hx⟩ ⟨y, hy⟩ f readCharge
        (t.1, scopeWork + lookup.2 + t.2)
    else (none, scopeWork)
  else (none, scopeWork)

def measuredLabel [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (s : StoredLabels D d) (y : V) (readCharge : Nat) :
    Measured (Option (Label d (D y))) :=
  let previous := measureEntry s y
  match previous.1 with
  | some f => (some f, previous.2 + 1)
  | none =>
    let search := countedSearch (fun x =>
      let candidates := countedSearch (fun T => measuredEdge T s x y readCharge) tables
      (candidates.1, candidates.2 + 1)) vars
    (search.1, previous.2 + search.2 + 1)

/-- A seed is read as a table on at most d values. The other label readers
scan the image of at most R rows produced by measuredTransport. -/
def labelReadCharge (d R : Nat) : Nat := 6 * (d + R + 1) + 4

def measuredStages [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) (R : Nat) :
    Nat → Measured (StoredLabels D d)
  | 0 => (⟨vars.map fun y => ⟨y, initialLabel seed y⟩⟩, 3*vars.length+1)
  | k+1 =>
    let prev := measuredStages vars tables seed R k
    let scored := measuredListMap vars fun y =>
      let label := measuredLabel vars tables prev.1 y (labelReadCharge d R)
      ((⟨y, label.1⟩ : Σ x, Option (Label d (D x))), label.2)
    (⟨scored.1⟩, prev.2 + scored.2 + 1)

def measuredRun [∀ x, DecidableEq (D x)] {d : Nat} (vars : List V)
    (tables : List (ExplicitTable D)) (seed : Run D d) (R : Nat) :
    Measured (StoredLabels D d) :=
  measuredStages vars tables seed R vars.length

def measuredReached [Fintype V] {d : Nat} (s : StoredLabels D d) : Measured (Finset V) :=
  measuredFilter Finset.univ fun y =>
    let entry := measureEntry s y
    (entry.1.isSome, entry.2+1)

def measuredProjectTable [∀ x, DecidableEq (D x)] (U : Finset V) (T : ExplicitTable D) :
    Measured (ExplicitTable (fun x : U => D x.val)) :=
  let scope := T.scope.subtype (· ∈ U)
  let scored := measuredImage T.rows (fun r =>
    ((fun i : scope => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩), scope.card+1)) (scope.card+1)
  (⟨scope, scored.1⟩, 1 + T.scope.card*(U.card+2) + scored.2)

def measuredCap [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d : Nat}
    (s : StoredLabels D d) (U : Finset V) (x : U) (a : D x.val) (y : U) (readCharge : Nat) :
    Measured (Finset (D y.val)) :=
  if e : x = y then ({e ▸ a}, 2)
  else
    let fx := measureEntry s x.val
    let fy := measureEntry s y.val
    let label := fx.1.map (fun f => f a)
    let candidates := measuredFilter Finset.univ fun b =>
      (decide (fy.1.map (fun f => f b) = label), readCharge+2)
    (candidates.1, 1 + fx.2 + fy.2 + readCharge + candidates.2)

def measuredPinQuery [Fintype V] [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d : Nat}
    (s : StoredLabels D d) (tables : List (ExplicitTable D))
    (x : reached s) (a : D x.val) (R : Nat) : Measured (Query D) :=
  let U := reached s
  let p := measuredListMap tables (measuredProjectTable U)
  let caps (y : U) := measuredCap s U x a y (labelReadCharge d R)
  (⟨U, p.1, fun y => (caps y).1⟩,
    (measuredReached s).2 + p.2 + (∑ y : U, ((caps y).2 + 1)))

def measuredRepin [Fintype V] [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d : Nat}
    (rec : FailedPin D d) (a : D rec.tested.val) (R : Nat) : Measured (Query D) :=
  let U := reached rec.labels
  let caps (y : U) := measuredCap rec.labels U rec.tested a y (labelReadCharge d R)
  (⟨U, rec.tables, fun y => (caps y).1⟩,
    (measuredReached rec.labels).2 + (∑ y : U, ((caps y).2 + 1)))

/-- The local reply charges every attempted lookup in the caps. In the last
branch the recursive decision is one oracle call. -/
def measuredReply [∀ x, DecidableEq (D x)] (q : Query D) (oracle : Query D → Bool)
    (caps : ∀ y : q.retained, Measured (Finset (D y.val))) : Scan :=
  let single := measuredAll (Finset.univ : Finset q.retained) fun y =>
    let c := caps y
    (decide (c.1.card ≤ 1), c.2+1)
  if single.1 then
    let nonempty := measuredAll (Finset.univ : Finset q.retained) fun y =>
      let c := caps y
      (decide c.1.Nonempty, c.2+1)
    let rows := measuredListAll q.tables fun T =>
      scanFinset T.rows fun t =>
        let allowed := measuredAll (Finset.univ : Finset T.scope) fun i =>
          let c := caps i.val
          (decide (t i ∈ c.1), c.2+c.1.card+2)
        (allowed.1, allowed.2+1)
    (nonempty.1 && rows.1, 1 + single.2 + nonempty.2 + rows.2)
  else (oracle q, single.2+1)

def measuredProper {X : Type u} [Fintype X] {d : Nat} (f : Label d X) (lookup : Nat) : Scan :=
  scanFinset Finset.univ fun a =>
    let different := scanFinset Finset.univ fun b => (decide (f a ≠ f b), 2*lookup+3)
    (different.1, different.2+1)

def measuredPreserved {X : Type u} [Fintype X] {d n : Nat} (w : (Fin n → X) → X)
    (f : Label d X) (lookup : Nat) : Scan :=
  measuredAll Finset.univ fun a => measuredAll Finset.univ fun b =>
    measuredImplies
      (measuredAll (Finset.univ : Finset (Fin n)) fun i =>
        (decide (f (a i) = f (b i)), 2*lookup+2*n+2))
      (decide (f (w a) = f (w b)), 2*lookup+2*n+3)

def measuredRefines {X : Type u} [Fintype X] {d : Nat} (f g : Label d X) (lookup : Nat) : Scan :=
  measuredAll Finset.univ fun a => measuredAll Finset.univ fun b =>
    (decide (f a = f b → g a = g b), 4*lookup+4)

def measuredSeeds {X : Type u} [Fintype X] [DecidableEq X] {d n : Nat}
    (w : (Fin n → X) → X) : Measured (Finset (Label d X)) :=
  let k := Fintype.card X
  let domain := (Finset.univ : Finset (Label d X))
  let pool := measuredFilter domain fun f => measuredBoth (measuredProper f (k+1))
    (measuredPreserved w f (k+1))
  let best := measuredFilter pool.1 fun f => measuredAll pool.1 fun g =>
    measuredImplies (measuredRefines f g (k+1)) (measuredRefines g f (k+1))
  -- Tuple enumerations list every map on the indicated finite index type.
  let enumeration := (domain.card+1)*(k+1)^2 + (k^n+1)*(n+1)^2
  (best.1, enumeration+pool.2+best.2+1)

def measuredStarts [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d n : Nat}
    (w : DomainOperations D n) : Measured (Finset (Run D d)) :=
  let steps := measuredBagMap (Finset.univ : Finset V).val fun x =>
    let seeds := measuredSeeds (d := d) (w x)
    ((seeds.1.val.map fun f => (⟨x, f⟩ : Run D d)), seeds.2 + seeds.1.card)
  let records := steps.1.join
  (records.toFinset, steps.2 + records.card * (records.card+1) * (Fintype.card V+2*d+2))

def measuredPreparePin [Fintype V] [∀ x, DecidableEq (D x)] {d : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (p : Pin D d) (R : Nat) :
    Measured (Option (FailedPin D d)) :=
  let run := measuredRun vars tables p.1 R
  let U := reached run.1
  let reachCost := (measuredReached run.1).2
  if h : p.2.1 ∈ U then
    let proj := measuredListMap tables (measuredProjectTable U)
    (some ⟨p.1, run.1, proj.1, ⟨p.2.1, h⟩, p.2.2⟩, run.2+reachCost+U.card+proj.2+1)
  else (none, run.2+reachCost+U.card+1)

def measuredReplay [Fintype V] [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d : Nat}
    (rec : FailedPin D d) (a : D rec.tested.val) (oracle : Query D → Bool) (R : Nat) :
    Measured (Query D × Bool) :=
  let pin := measuredRepin rec a R
  let caps (y : pin.1.retained) :=
    measuredCap rec.labels (reached rec.labels) rec.tested a y (labelReadCharge d R)
  let answer := measuredReply pin.1 oracle caps
  ((pin.1, answer.1), pin.2 + answer.2)

def measuredPinFamily [Fintype V] [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d : Nat}
    (rec : FailedPin D d) (oracle : Query D → Bool) (R : Nat) :
    Measured (Multiset (D rec.tested.val × (Query D × Bool))) :=
  measuredBagMap (Finset.univ : Finset (D rec.tested.val)).val fun a =>
    let pin := measuredReplay rec a oracle R
    ((a, pin.1), pin.2)

def measuredFailure [Fintype V] [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (oracle : Query D → Bool)
    (p : Pin D d) (R : Nat) : Measured (Option (FailedPin D d)) :=
  let prep := measuredPreparePin vars tables p R
  match prep.1 with
  | none => (none, prep.2+1)
  | some rec =>
    let pin := measuredReplay rec rec.value oracle R
    (if pin.1.2 then none else some rec, prep.2+pin.2+1)

/-- Measured failure records, with at most one oracle query for each raw pin. -/
def measuredFailureRecords [Fintype V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (oracle : Query D → Bool) (R : Nat) : Measured (Multiset (FailedPin D d)) :=
  let start := measuredStarts (d := d) w
  let values : Finset (Σ x, D x) := Finset.univ
  let pins := start.1.product values
  let records := measuredFilterMap pins.val (fun p => measuredFailure vars tables oracle p R)
  (records.1, start.2+values.card+pins.card+records.2+1)

def transportBudget (r R L : Nat) : Nat :=
  R*(2*(r+1)+L+1) + 3*R*(R+1) + R*(2*(r+1)+L+5*R+3) + 1

def edgeBudget (N r R L : Nat) : Nat :=
  2*(r+1)+1 + (2*N+1) + transportBudget r R L

def stageBudget (N M r R L : Nat) : Nat :=
  N*((2*N+1)+1 + N*(M*edgeBudget N r R L+1) + 1)+1

def runBudget (N M d r : Nat) : Nat :=
  3*N+1 + N*stageBudget N M r (d^r) (labelReadCharge d (d^r))

def reachedBudget (N : Nat) : Nat := N*(2*N+4)

def projectionBudget (N r R : Nat) : Nat :=
  1+r*(N+2)+R*(r+2)+R*(R+1)*(r+2)

def oneCapBudget (N d L : Nat) : Nat :=
  1+(2*N+1)+(2*N+1)+L+d*(L+4)+2

def replayBudget (N M d r : Nat) : Nat :=
  let R := d^r
  let C := oneCapBudget N d (labelReadCharge d R)
  reachedBudget N+N*(C+1) + (1+2*N*(C+2)+M*(R*(r*(C+d+3)+1)+1))

def seedBudget (d n : Nat) : Nat :=
  let A := (d+1)^d
  let T := d^n
  let read := d+1
  let proper := d*(d*(2*read+3)+1)
  let pres := T*(T*(n*(2*read+2*n+3)+2*read+2*n+5)+1)
  let refine := d*(d*(4*read+5)+1)
  (A+1)*(d+1)^2 + (T+1)*(n+1)^2 +
    A*(proper+pres+3) + A*(A*(2*refine+2)+2) + 1

def startsBudget (N d n : Nat) : Nat :=
  let A := (d+1)^d
  N*(seedBudget d n + A + 1) + (N*A)*(N*A+1)*(N+2*d+2)

def prepareBudget (N M d r : Nat) : Nat :=
  runBudget N M d r + reachedBudget N + N + M*(projectionBudget N r (d^r)+1) + 1

/-- The table-work bound for the complete scan. The polynomial has fixed
coefficients and degree in the variable and occurrence counts when d, r, n are fixed. -/
def recordsBudget (N M d r n : Nat) : Nat :=
  let P := (N*(d+1)^d)*(N*d)
  startsBudget N d n + N*d + P + P*(prepareBudget N M d r+replayBudget N M d r+3) + 1

def measuredFailureRecordsType := typeOf (@measuredFailureRecords)
def measuredFailureRecordsValue : measuredFailureRecordsType := @measuredFailureRecords
def measuredPinFamilyType := typeOf (@measuredPinFamily)
def measuredPinFamilyValue : measuredPinFamilyType := @measuredPinFamily

/-- Agreement of the counted computation and its polynomial bound. Both
claims hold for arbitrary Boolean replies. -/
def measuredRecordsCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r) (oracle : Query D → Bool),
    let records := measuredFailureRecords (d := d) vars tables w oracle (d^r)
    records.1 = failureRecords vars tables w oracle ∧
    records.2 ≤ recordsBudget vars.length tables.length d r n

def measuredQueriesCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r)
    (seed : Run D d) (x : reached (run vars tables seed)) (a : D x.val),
    let q := measuredPinQuery (run vars tables seed) tables x a (d^r)
    q.1 = pinQuery (run vars tables seed) tables x a ∧
    q.2 ≤ reachedBudget vars.length + tables.length*(projectionBudget vars.length r (d^r)+1) +
      vars.length*(oneCapBudget vars.length d (labelReadCharge d (d^r))+1)

def measuredFamilyCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [Fintype V]
    [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)] {d n : Nat}
    (vars : List V) (tables : List (ExplicitTable D)) (w : DomainOperations D n)
    (r : Nat) (h : ParentConditions vars tables w d r) (oracle : Query D → Bool),
    ∀ rec ∈ failureRecords (d := d) vars tables w oracle,
      let work := measuredPinFamily rec oracle (d^r)
      work.1 = (Finset.univ : Finset (D rec.tested.val)).val.map
        (fun a => (a, rec.repin a, (rec.repin a).reply oracle)) ∧
      work.2 ≤ d*(replayBudget vars.length tables.length d r+1)

end MeasuredScans

end TopicsUA.CSP.IrreducibilityQueriesSpec
