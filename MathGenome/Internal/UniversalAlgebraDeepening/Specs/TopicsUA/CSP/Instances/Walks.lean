import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

/-! Dependent tables and incidence walks for DB04. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w

/-- A dependent tuple indexed by the distinct variables of a scope. -/
abbrev ScopeTuple {V : Type v} (D : V → Type u) (scope : Finset V) :=
  ∀ i : scope, D i.val

/-- A constraint table, including the cases of empty and singleton scopes. -/
structure Table {V : Type v} (D : V → Type u) where
  scope : Finset V
  rows : Set (ScopeTuple D scope)

/-- Occurrences are indexed by their positions. The variable type also records unused variables.
Ambient domains are finite and nonempty in the uses below; the same carrier is used with empty
domains for intermediate cap restrictions. -/
structure TableInstance {V : Type v} (D : V → Type u) where
  constraints : List (Table D)

/-- The finite, nonempty ambient setting of DB04. Its table instance can be restricted
to caps without requiring those caps to be nonempty. -/
structure AmbientTableInstance {V : Type v} (D : V → Type u) extends TableInstance D where
  finiteVariables : Finite V
  finiteDomain : ∀ x, Finite (D x)
  nonemptyDomain : ∀ x, Nonempty (D x)


/-- An explicit table lists its accepted dependent tuples within its scope. -/
structure ExplicitTable {V : Type v} (D : V → Type u) where
  scope : Finset V
  rows : Finset (ScopeTuple D scope)

def ExplicitTable.toTable {V : Type v} {D : V → Type u} (T : ExplicitTable D) : Table D :=
  ⟨T.scope, ↑T.rows⟩

/-- An explicit input lists all table occurrences, including repeated ones. -/
def explicitTableInstance {V : Type v} {D : V → Type u}
    (tables : List (ExplicitTable D)) : TableInstance D :=
  ⟨tables.map ExplicitTable.toTable⟩

namespace Table

variable {V : Type v} {D : V → Type u}

/-- Membership of the tuple induced by an ambient assignment. -/
def holdsSpec (T : Table D) (a : ∀ x, D x) : Prop :=
  (fun i : T.scope => a i.val) ∈ T.rows

/-- Restrict a tuple to a subscope. -/
def restrictTupleSpec {p q : Finset V} (h : p ⊆ q) (a : ScopeTuple D q) : ScopeTuple D p :=
  fun i => a ⟨i.val, h i.property⟩

/-- The exact projection, with existential extension in the original table. -/
def projectSpec (T : Table D) (p : Finset V) (h : p ⊆ T.scope) : Table D :=
  ⟨p, {a | ∃ r ∈ T.rows, restrictTupleSpec h r = a}⟩

/-- Pull back a table on a subscope to a table on the specified larger scope. -/
def cylinderSpec (T : Table D) (q : Finset V) (h : T.scope ⊆ q) : Table D :=
  ⟨q, {a | restrictTupleSpec h a ∈ T.rows}⟩

/-- The unary projection of the table at a coordinate. -/
def unarySpec (T : Table D) (i : T.scope) : Set (D i.val) :=
  {a | ∃ r ∈ T.rows, r i = a}

/-- Both prescribed values must be realized by one row, even if the coordinates coincide. -/
def binarySpec (T : Table D) (i j : T.scope) : D i.val → D j.val → Prop :=
  fun a b => ∃ r ∈ T.rows, r i = a ∧ r j = b

/-- Full unary projections. The condition is vacuous on the empty scope. -/
def SubdirectSpec (T : Table D) : Prop :=
  ∀ i, T.unarySpec i = Set.univ

/-- Intersect with the product of caps, then regard the resulting rows as tuples of cap elements. -/
def capSpec (T : Table D) (U : ∀ x, Set (D x)) : Table (fun x => U x) :=
  ⟨T.scope, {a | (fun i : T.scope => (a i).val) ∈ T.rows}⟩

variable {S : UniversalAlgebra.Signature.{s}}

/-- Restriction from a product to a subproduct is an algebra homomorphism. -/
def restrictionHomSpec (A : ∀ x, Algebra S (D x)) {p q : Finset V} (h : p ⊆ q) :
    Hom (Algebra.pi (fun i : q => A i.val)) (Algebra.pi (fun i : p => A i.val)) :=
  ⟨restrictTupleSpec h, fun _ _ => rfl⟩

/-- Closure under the coordinatewise basic operations. -/
def CompatibleSpec (T : Table D) (A : ∀ x, Algebra S (D x)) : Prop :=
  IsSubuniverse (Algebra.pi (fun i : T.scope => A i.val)) T.rows

/-- A same-scope strict compatible enlargement, expressed as a relation on the original tuples. -/
def StrictWeakeningSpec (T : Table D) (A : ∀ x, Algebra S (D x))
    (R : Set (ScopeTuple D T.scope)) : Prop :=
  T.rows ⊂ R ∧ (Table.mk T.scope R).CompatibleSpec A

/-- The intersection of all strict compatible enlargements, including the empty intersection. -/
def weakeningRowsSpec (T : Table D) (A : ∀ x, Algebra S (D x)) : Set (ScopeTuple D T.scope) :=
  {r | ∀ R, T.StrictWeakeningSpec A R → r ∈ R}

/-- Among compatible tables, critical tables are proper and are not intersections of strict
compatible enlargements. It suffices to test the intersection of all such enlargements. -/
def CriticalSpec (T : Table D) (A : ∀ x, Algebra S (D x)) : Prop :=
  T.CompatibleSpec A ∧ T.rows ≠ Set.univ ∧ T.rows ≠ T.weakeningRowsSpec A

/-- The columns in a row are read on all the other coordinates. -/
def rowSpec (T : Table D) (i : T.scope) (a : D i.val) : Set (∀ j : {j : T.scope // j ≠ i}, D j.val.val) :=
  {c | ∃ r ∈ T.rows, r i = a ∧ ∀ j, r j.val = c j}

/-- Two row values occur with a common column. -/
def sameColumnSpec (T : Table D) (i : T.scope) : D i.val → D i.val → Prop :=
  fun a b => ∃ c, c ∈ T.rowSpec i a ∧ c ∈ T.rowSpec i b

/-- Rows meeting in a column have identical column sets. -/
def RectangularAtSpec (T : Table D) (i : T.scope) : Prop :=
  ∀ ⦃a b⦄, T.sameColumnSpec i a b → T.rowSpec i a = T.rowSpec i b

/-- A subscope supports a table if the cylinder of its exact projection recovers the table. -/
def SupportsSpec (T : Table D) (p : Finset V) : Prop :=
  ∃ h : p ⊆ T.scope, ((T.projectSpec p h).cylinderSpec T.scope h).rows = T.rows

/-- A dummy coordinate can be removed by projection without changing the table's cylinder. -/
noncomputable def DummySpec (T : Table D) (i : T.scope) : Prop :=
  letI := Classical.decEq V
  T.SupportsSpec (T.scope.erase i.val)

/-- A support of smallest cardinality. This definition uses only the finite original scope. -/
theorem exists_min_support (T : Table D) :
    ∃ p, T.SupportsSpec p ∧ ∀ q, T.SupportsSpec q → p.card ≤ q.card := by
  classical
  let candidates := T.scope.powerset.filter T.SupportsSpec
  have nonempty : candidates.Nonempty := by
    refine ⟨T.scope, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), ?_⟩⟩
    refine ⟨fun _ h => h, Set.ext fun r => ?_⟩
    change (∃ t ∈ T.rows, t = r) ↔ r ∈ T.rows
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ ht, fun hr => ⟨r, hr, rfl⟩⟩
  obtain ⟨p, hp, hmin⟩ := candidates.exists_min_image Finset.card nonempty
  refine ⟨p, (Finset.mem_filter.mp hp).2, fun q hq => ?_⟩
  exact hmin q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hq.choose, hq⟩)

/-- Project onto a smallest subscope that preserves all rows upon taking the cylinder. -/
noncomputable def normalizeSpec (T : Table D) : Table D :=
  T.projectSpec (T.exists_min_support.choose) T.exists_min_support.choose_spec.1.choose

/-- The individual normalized constraints in the simultaneous weakening. -/
noncomputable def weakeningTablesSpec [∀ x, Finite (D x)] (T : Table D)
    (A : ∀ x, Algebra S (D x)) : List (Table D) :=
  letI (i : T.scope) := Fintype.ofFinite (D i.val)
  letI := Classical.propDecidable
  (Finset.univ.filter (T.StrictWeakeningSpec A)).toList.map (fun R => (Table.mk T.scope R).normalizeSpec)

end Table

namespace TableInstance

variable {V : Type v} {D : V → Type u} (I : TableInstance D)

abbrev Assignment (_I : TableInstance D) := ∀ x, D x
abbrev Index := Fin I.constraints.length

def table (k : I.Index) : Table D := I.constraints.get k

def solutionsSpec : Set I.Assignment :=
  {a | ∀ k : I.Index, (I.table k).holdsSpec a}

def SolvableSpec : Prop := I.solutionsSpec.Nonempty

def SubdirectSolutionsSpec : Prop :=
  ∀ x (a : D x), ∃ t ∈ I.solutionsSpec, t x = a

/-- The exact solution projection onto any scope of ambient variables. -/
def solutionTableSpec (p : Finset V) : Table D :=
  ⟨p, {r | ∃ a ∈ I.solutionsSpec, (fun i : p => a i.val) = r}⟩

def solutionUnarySpec (x : V) : Set (D x) :=
  {a | ∃ t ∈ I.solutionsSpec, t x = a}

def solutionBinarySpec (x y : V) : D x → D y → Prop :=
  fun a b => ∃ t ∈ I.solutionsSpec, t x = a ∧ t y = b

def capSpec (U : ∀ x, Set (D x)) : TableInstance (fun x => U x) :=
  ⟨I.constraints.map (fun T => T.capSpec U)⟩

def ArcConsistentSpec : Prop := ∀ k : I.Index, (I.table k).SubdirectSpec

def ArcConsistentCapSpec (U : ∀ x, Set (D x)) : Prop :=
  (I.capSpec U).ArcConsistentSpec

/-- A step specifies a constraint occurrence incident with both endpoints. -/
structure Step (x y : V) where
  index : I.Index
  left : x ∈ (I.table index).scope
  right : y ∈ (I.table index).scope

/-- A walk keeps the actual constraint occurrences, and may repeat any variable or table. -/
inductive Walk : V → V → Type v
  | nil {x} : Walk x x
  | cons {x y z} : I.Step x y → Walk y z → Walk x z

def Step.relSpec {I : TableInstance D} {x y : V} (e : I.Step x y) : D x → D y → Prop :=
  (I.table e.index).binarySpec ⟨x, e.left⟩ ⟨y, e.right⟩

/-- Composition of the step relations, with the diagonal for a zero-step walk. -/
def Walk.relSpec {I : TableInstance D} {x y : V} (p : I.Walk x y) : D x → D y → Prop :=
  match p with
  | .nil => Eq
  | .cons e q => fun a c => ∃ b, e.relSpec a b ∧ q.relSpec b c

def Walk.lengthSpec {I : TableInstance D} {x y : V} (p : I.Walk x y) : Nat :=
  match p with
  | .nil => 0
  | .cons _ q => q.lengthSpec + 1

def Walk.appendSpec {I : TableInstance D} {x y z : V} (p : I.Walk x y) (q : I.Walk y z) :
    I.Walk x z :=
  match p with
  | .nil => q
  | .cons e p => .cons e (p.appendSpec q)

def Step.reverseSpec {I : TableInstance D} {x y : V} (e : I.Step x y) : I.Step y x :=
  ⟨e.index, e.right, e.left⟩

def Walk.reverseSpec {I : TableInstance D} {x y : V} (p : I.Walk x y) : I.Walk y x :=
  match p with
  | .nil => .nil
  | .cons e q => q.reverseSpec.appendSpec (.cons e.reverseSpec .nil)

def CycleConsistentSpec : Prop :=
  I.ArcConsistentSpec ∧ ∀ x (p : I.Walk x x) (a : D x), p.relSpec a a

def LinkedSpec : Prop :=
  ∀ x (a b : D x), ∃ p : I.Walk x x, p.relSpec a b

def UsedSpec (x : V) : Prop := ∃ k : I.Index, x ∈ (I.table k).scope

def LinkedOnUsedSpec : Prop :=
  ∀ x, I.UsedSpec x → ∀ a b : D x, ∃ p : I.Walk x x, p.relSpec a b

/-- Edges record shared scopes and do not require a tuple in the table. -/
def scopeGraphSpec : SimpleGraph V where
  Adj x y := x ≠ y ∧ Nonempty (I.Step x y)
  symm := ⟨fun _ _ ⟨hne, ⟨e⟩⟩ => ⟨hne.symm, ⟨⟨e.index, e.right, e.left⟩⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Graph on all ambient variable-value pairs, with edges between distinct variables. -/
def valueGraphSpec : SimpleGraph (Σ x, D x) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ e : I.Step a.1 b.1, e.relSpec a.2 b.2
  symm := ⟨by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨hne, e, r, hr, ha, hb⟩
    exact ⟨hne.symm, ⟨e.index, e.right, e.left⟩, r, hr, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def usedScopeGraphSpec : SimpleGraph {x // I.UsedSpec x} := I.scopeGraphSpec.induce {x | I.UsedSpec x}

def usedValueGraphSpec : SimpleGraph {a : Σ x, D x // I.UsedSpec a.1} :=
  I.valueGraphSpec.induce {a : Σ x, D x | I.UsedSpec a.1}

/-- The value graph restricted to one scope component. -/
def componentValueGraphSpec (z : V) :
    SimpleGraph {a : Σ x, D x // I.scopeGraphSpec.Reachable z a.1} :=
  I.valueGraphSpec.induce {a : Σ x, D x | I.scopeGraphSpec.Reachable z a.1}

/-- Subdirectness for the tables whose scopes meet the scope component of `z`. -/
def arcConsistentOnComponentSpec (z : V) : Prop :=
  ∀ k : I.Index, (∃ x ∈ (I.table k).scope, I.scopeGraphSpec.Reachable z x) →
    (I.table k).SubdirectSpec

/-- Connectivity of the scope graph on all listed variables, including isolated ones. -/
def ScopeConnectedSpec : Prop := I.scopeGraphSpec.Connected

/-- The variables of each projected scope and their original domain types. -/
structure ProjectedOccurrence (retained : Finset V) where
  parent : I.Index
  scope : Finset (↑retained)
  included : ∀ i : scope, i.val.val ∈ (I.table parent).scope

def ProjectedOccurrence.table {I : TableInstance D} {retained : Finset V} (c : I.ProjectedOccurrence retained) :
    Table (fun x : retained => D x.val) :=
  ⟨c.scope, {a | ∃ r ∈ (I.table c.parent).rows,
    ∀ i : c.scope, r ⟨i.val.val, c.included i⟩ = a i}⟩

/-- A finite collection of projected occurrences on a separately chosen set of retained
variables. Each retained variable keeps its original ambient domain. -/
structure ProjectionInstance where
  retained : Finset V
  occurrences : List (I.ProjectedOccurrence retained)

def ProjectionInstance.toInstanceSpec (J : I.ProjectionInstance) :
    TableInstance (fun x : J.retained => D x.val) :=
  ⟨J.occurrences.map ProjectedOccurrence.table⟩

/-- The all-used specialization for incidence-graph arguments. -/
def ProjectionInstance.AllUsedSpec {I : TableInstance D} (J : I.ProjectionInstance) : Prop :=
  ∀ x : J.retained, ∃ c ∈ J.occurrences, x ∈ c.scope

/-- DB04 tests all retained variables for scope connectivity, linkedness and subdirectness. -/
def IrreducibleSpec : Prop :=
  ∀ J : I.ProjectionInstance, J.toInstanceSpec.ScopeConnectedSpec →
    ¬ J.toInstanceSpec.LinkedSpec → J.toInstanceSpec.SubdirectSolutionsSpec

variable {S : UniversalAlgebra.Signature.{s}}

/-- Every constraint is preserved by the common basic operations on the domains. -/
def CompatibleSpec (A : ∀ x, Algebra S (D x)) : Prop :=
  ∀ k : I.Index, (I.table k).CompatibleSpec A

/-- Replace one occurrence by the conjunction of all normalized strict compatible weakenings. -/
noncomputable def replaceByWeakeningsSpec [∀ x, Finite (D x)]
    (A : ∀ x, Algebra S (D x)) (k : I.Index) : TableInstance D :=
  ⟨I.constraints.eraseIdx k.val ++ (I.table k).weakeningTablesSpec A⟩

end TableInstance

/-- One designated operation of a common arity on each domain. -/
abbrev DomainOperations {V : Type v} (D : V → Type u) (n : Nat) :=
  ∀ x, (Fin n → D x) → D x

namespace WalksSpec

-- The original fixed-template occurrence, pulled back along its possibly repeating scope.
def fixedTemplateTable {L : TopicsUA.CSP.Signature.{w}} {n : Nat}
    (D : Template.{w, u} L) (c : Constraint L n) : Table (fun _ : Fin n => D.Carrier) :=
  let scope := Finset.univ.image c.2
  ⟨scope, {r | (fun j => r ⟨c.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) ∈ D.Rel c.1}⟩

def fixedTemplateInstance {L : TopicsUA.CSP.Signature.{w}}
    (I : Instance L) (D : Template.{w, u} L) :
    TableInstance (fun _ : Fin I.numVars => D.Carrier) :=
  ⟨I.constraints.map (fixedTemplateTable D)⟩

def fixedTemplateAmbient {L : TopicsUA.CSP.Signature.{w}}
    (I : Instance L) (D : Template.{w, u} L) :
    AmbientTableInstance (fun _ : Fin I.numVars => D.Carrier) where
  toTableInstance := fixedTemplateInstance I D
  finiteVariables := inferInstance
  finiteDomain := fun _ => inferInstance
  nonemptyDomain := fun _ => inferInstance

def domainAlgebras {V : Type v} {D : V → Type u} {n : Nat}
    (f : DomainOperations D n) : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x) :=
  fun x => OperationIdentitiesSpec.algebra (f x)

def specialWNUFamily {V : Type v} {D : V → Type u} {n : Nat}
    (f : DomainOperations D n) : Prop :=
  2 ≤ n ∧ ∀ x, OperationIdentitiesSpec.specialWNU (f x)


set_option linter.checkUnivs false

-- Types of the definitional interfaces, derived from their independent expected values.
private def typeOf {α : Sort u} (_ : α) := α

def TableHoldsType := typeOf (@Table.holdsSpec)
def TableRestrictTupleType := typeOf (@Table.restrictTupleSpec)
def TableProjectType := typeOf (@Table.projectSpec)
def TableCylinderType := typeOf (@Table.cylinderSpec)
def TableUnaryType := typeOf (@Table.unarySpec)
def TableBinaryType := typeOf (@Table.binarySpec)
def TableSubdirectType := typeOf (@Table.SubdirectSpec)
def TableCapType := typeOf (@Table.capSpec)
def TableRestrictionHomType := typeOf (@Table.restrictionHomSpec)
def TableCompatibleType := typeOf (@Table.CompatibleSpec)
def TableStrictWeakeningType := typeOf (@Table.StrictWeakeningSpec)
def TableWeakeningRowsType := typeOf (@Table.weakeningRowsSpec)
def TableCriticalType := typeOf (@Table.CriticalSpec)
def TableRowType := typeOf (@Table.rowSpec)
def TableSameColumnType := typeOf (@Table.sameColumnSpec)
def TableRectangularAtType := typeOf (@Table.RectangularAtSpec)
def TableSupportsType := typeOf (@Table.SupportsSpec)
def TableDummyType := typeOf (@Table.DummySpec)
def TableNormalizeType := typeOf (@Table.normalizeSpec)
def TableWeakeningTablesType := typeOf (@Table.weakeningTablesSpec)
def TableInstanceSolutionsType := typeOf (@TableInstance.solutionsSpec)
def TableInstanceSolvableType := typeOf (@TableInstance.SolvableSpec)
def TableInstanceSubdirectSolutionsType := typeOf (@TableInstance.SubdirectSolutionsSpec)
def TableInstanceSolutionTableType := typeOf (@TableInstance.solutionTableSpec)
def TableInstanceSolutionUnaryType := typeOf (@TableInstance.solutionUnarySpec)
def TableInstanceSolutionBinaryType := typeOf (@TableInstance.solutionBinarySpec)
def TableInstanceCapType := typeOf (@TableInstance.capSpec)
def TableInstanceArcConsistentType := typeOf (@TableInstance.ArcConsistentSpec)
def TableInstanceArcConsistentCapType := typeOf (@TableInstance.ArcConsistentCapSpec)
def TableInstanceCycleConsistentType := typeOf (@TableInstance.CycleConsistentSpec)
def TableInstanceLinkedType := typeOf (@TableInstance.LinkedSpec)
def TableInstanceUsedType := typeOf (@TableInstance.UsedSpec)
def TableInstanceLinkedOnUsedType := typeOf (@TableInstance.LinkedOnUsedSpec)
def TableInstanceScopeGraphType := typeOf (@TableInstance.scopeGraphSpec)
def TableInstanceValueGraphType := typeOf (@TableInstance.valueGraphSpec)
def TableInstanceUsedScopeGraphType := typeOf (@TableInstance.usedScopeGraphSpec)
def TableInstanceUsedValueGraphType := typeOf (@TableInstance.usedValueGraphSpec)
def TableInstanceComponentValueGraphType := typeOf (@TableInstance.componentValueGraphSpec)
def TableInstanceArcConsistentOnComponentType := typeOf (@TableInstance.arcConsistentOnComponentSpec)
def TableInstanceScopeConnectedType := typeOf (@TableInstance.ScopeConnectedSpec)
def TableInstanceIrreducibleType := typeOf (@TableInstance.IrreducibleSpec)
def TableInstanceCompatibleType := typeOf (@TableInstance.CompatibleSpec)
def TableInstanceReplaceByWeakeningsType := typeOf (@TableInstance.replaceByWeakeningsSpec)
def TableInstanceStepRelType := typeOf (@TableInstance.Step.relSpec)
def TableInstanceStepReverseType := typeOf (@TableInstance.Step.reverseSpec)
def TableInstanceWalkRelType := typeOf (@TableInstance.Walk.relSpec)
def TableInstanceWalkLengthType := typeOf (@TableInstance.Walk.lengthSpec)
def TableInstanceWalkAppendType := typeOf (@TableInstance.Walk.appendSpec)
def TableInstanceWalkReverseType := typeOf (@TableInstance.Walk.reverseSpec)
def TableInstanceProjectionInstanceToInstanceType := typeOf (@TableInstance.ProjectionInstance.toInstanceSpec)
def TableInstanceProjectionInstanceAllUsedType := typeOf (@TableInstance.ProjectionInstance.AllUsedSpec)



def TableHoldsValue : TableHoldsType := @Table.holdsSpec
def TableRestrictTupleValue : TableRestrictTupleType := @Table.restrictTupleSpec
def TableProjectValue : TableProjectType := @Table.projectSpec
def TableCylinderValue : TableCylinderType := @Table.cylinderSpec
def TableUnaryValue : TableUnaryType := @Table.unarySpec
def TableBinaryValue : TableBinaryType := @Table.binarySpec
def TableSubdirectValue : TableSubdirectType := @Table.SubdirectSpec
def TableCapValue : TableCapType := @Table.capSpec
def TableRestrictionHomValue : TableRestrictionHomType := @Table.restrictionHomSpec
def TableCompatibleValue : TableCompatibleType := @Table.CompatibleSpec
def TableStrictWeakeningValue : TableStrictWeakeningType := @Table.StrictWeakeningSpec
def TableWeakeningRowsValue : TableWeakeningRowsType := @Table.weakeningRowsSpec
def TableCriticalValue : TableCriticalType := @Table.CriticalSpec
def TableRowValue : TableRowType := @Table.rowSpec
def TableSameColumnValue : TableSameColumnType := @Table.sameColumnSpec
def TableRectangularAtValue : TableRectangularAtType := @Table.RectangularAtSpec
def TableSupportsValue : TableSupportsType := @Table.SupportsSpec
def TableDummyValue : TableDummyType := @Table.DummySpec
noncomputable def TableNormalizeValue : TableNormalizeType := @Table.normalizeSpec
noncomputable def TableWeakeningTablesValue : TableWeakeningTablesType := @Table.weakeningTablesSpec
def TableInstanceSolutionsValue : TableInstanceSolutionsType := @TableInstance.solutionsSpec
def TableInstanceSolvableValue : TableInstanceSolvableType := @TableInstance.SolvableSpec
def TableInstanceSubdirectSolutionsValue : TableInstanceSubdirectSolutionsType := @TableInstance.SubdirectSolutionsSpec
def TableInstanceSolutionTableValue : TableInstanceSolutionTableType := @TableInstance.solutionTableSpec
def TableInstanceSolutionUnaryValue : TableInstanceSolutionUnaryType := @TableInstance.solutionUnarySpec
def TableInstanceSolutionBinaryValue : TableInstanceSolutionBinaryType := @TableInstance.solutionBinarySpec
def TableInstanceCapValue : TableInstanceCapType := @TableInstance.capSpec
def TableInstanceArcConsistentValue : TableInstanceArcConsistentType := @TableInstance.ArcConsistentSpec
def TableInstanceArcConsistentCapValue : TableInstanceArcConsistentCapType := @TableInstance.ArcConsistentCapSpec
def TableInstanceCycleConsistentValue : TableInstanceCycleConsistentType := @TableInstance.CycleConsistentSpec
def TableInstanceLinkedValue : TableInstanceLinkedType := @TableInstance.LinkedSpec
def TableInstanceUsedValue : TableInstanceUsedType := @TableInstance.UsedSpec
def TableInstanceLinkedOnUsedValue : TableInstanceLinkedOnUsedType := @TableInstance.LinkedOnUsedSpec
def TableInstanceScopeGraphValue : TableInstanceScopeGraphType := @TableInstance.scopeGraphSpec
def TableInstanceValueGraphValue : TableInstanceValueGraphType := @TableInstance.valueGraphSpec
def TableInstanceUsedScopeGraphValue : TableInstanceUsedScopeGraphType := @TableInstance.usedScopeGraphSpec
def TableInstanceUsedValueGraphValue : TableInstanceUsedValueGraphType := @TableInstance.usedValueGraphSpec
def TableInstanceComponentValueGraphValue : TableInstanceComponentValueGraphType := @TableInstance.componentValueGraphSpec
def TableInstanceArcConsistentOnComponentValue : TableInstanceArcConsistentOnComponentType :=
  @TableInstance.arcConsistentOnComponentSpec
def TableInstanceScopeConnectedValue : TableInstanceScopeConnectedType := @TableInstance.ScopeConnectedSpec
def TableInstanceIrreducibleValue : TableInstanceIrreducibleType := @TableInstance.IrreducibleSpec
def TableInstanceCompatibleValue : TableInstanceCompatibleType := @TableInstance.CompatibleSpec
noncomputable def TableInstanceReplaceByWeakeningsValue : TableInstanceReplaceByWeakeningsType := @TableInstance.replaceByWeakeningsSpec
def TableInstanceStepRelValue : TableInstanceStepRelType := @TableInstance.Step.relSpec
def TableInstanceStepReverseValue : TableInstanceStepReverseType := @TableInstance.Step.reverseSpec
def TableInstanceWalkRelValue : TableInstanceWalkRelType := @TableInstance.Walk.relSpec
def TableInstanceWalkLengthValue : TableInstanceWalkLengthType := @TableInstance.Walk.lengthSpec
def TableInstanceWalkAppendValue : TableInstanceWalkAppendType := @TableInstance.Walk.appendSpec
def TableInstanceWalkReverseValue : TableInstanceWalkReverseType := @TableInstance.Walk.reverseSpec
def TableInstanceProjectionInstanceToInstanceValue : TableInstanceProjectionInstanceToInstanceType := @TableInstance.ProjectionInstance.toInstanceSpec
def TableInstanceProjectionInstanceAllUsedValue : TableInstanceProjectionInstanceAllUsedType := @TableInstance.ProjectionInstance.AllUsedSpec

def tableExplicit : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D)
    [∀ x, Finite (D x)], ∃ E : ExplicitTable D, E.toTable = T

def tableSubdirectIff : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D),
  T.SubdirectSpec ↔ ∀ (i : T.scope) (a : D i.val), ∃ r ∈ T.rows, r i = a

def binarySelf : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D)
    (i : T.scope) (a b : D i.val), T.SubdirectSpec → (T.binarySpec i i a b ↔ a = b)

def binarySubdirect : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D)
    (i j : T.scope), T.SubdirectSpec →
  AbsorptionSpec.subdirect {ab : D i.val × D j.val | T.binarySpec i j ab.1 ab.2}

def binaryCompatible : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    (A : ∀ x, Algebra S (D x)), T.CompatibleSpec A → ∀ i j : T.scope,
  AbsorptionSpec.compatible (A i.val) (A j.val)
    {ab : D i.val × D j.val | T.binarySpec i j ab.1 ab.2}

def projectProject : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D)
    {p q : Finset V} (hp : p ⊆ q) (hq : q ⊆ T.scope),
  (T.projectSpec q hq).projectSpec p hp = T.projectSpec p (fun _ h => hq (hp h))

def projectCompatible : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    (A : ∀ x, Algebra S (D x)), T.CompatibleSpec A → ∀ {p : Finset V} (h : p ⊆ T.scope),
  (T.projectSpec p h).CompatibleSpec A

def weakeningCylinder : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    (A : ∀ x, Algebra S (D x)) (Q : Table D) (h : Q.scope ⊆ T.scope),
    Q.CompatibleSpec A →
  (T.StrictWeakeningSpec A (Q.cylinderSpec T.scope h).rows ↔
    T.rows ⊂ (Q.cylinderSpec T.scope h).rows)

def normalizeScope : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D) (i : T.scope),
  i.val ∈ T.normalizeSpec.scope ↔ ¬ T.DummySpec i

def normalizeHolds : Prop := ∀ {V : Type v} {D : V → Type u} (T : Table D) (a : ∀ x, D x),
  T.normalizeSpec.holdsSpec a ↔ T.holdsSpec a

def normalizeNoDummy : Prop :=
  ∀ {V : Type v} {D : V → Type u} (T : Table D) (i : T.normalizeSpec.scope), ¬ T.normalizeSpec.DummySpec i

def criticalNoIntersection : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    (A : ∀ x, Algebra S (D x)),
    T.CriticalSpec A ↔ T.CompatibleSpec A ∧ T.rows ≠ Set.univ ∧
      ¬ ∃ F : Set (Set (ScopeTuple D T.scope)),
        (∀ R ∈ F, T.StrictWeakeningSpec A R) ∧ T.rows = ⋂₀ F

def rowCongruenceExists : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    (A : ∀ x, Algebra S (D x)) (i : T.scope),
    T.CompatibleSpec A → T.SubdirectSpec → T.RectangularAtSpec i →
      ∃ θ : Congruence (A i.val), ∀ a b, θ a b ↔ T.sameColumnSpec i a b

def allWeakeningTables : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) (a : ∀ x, D x),
    (∀ Q ∈ T.weakeningTablesSpec A, Q.holdsSpec a) ↔
      (fun i : T.scope => a i.val) ∈ T.weakeningRowsSpec A

def weakeningTableProperties : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) {Q : Table D},
    Q ∈ T.weakeningTablesSpec A → Q.CompatibleSpec A ∧ ∀ i : Q.scope, ¬ Q.DummySpec i

def instanceExplicit : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    [∀ x, Finite (D x)], ∃ tables : List (ExplicitTable D), explicitTableInstance tables = I

def solutionsIff : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (a : I.Assignment), a ∈ I.solutionsSpec ↔ ∀ T ∈ I.constraints, T.holdsSpec a

def capSolutions : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (U : ∀ x, Set (D x)) (a : (I.capSpec U).Assignment),
    a ∈ (I.capSpec U).solutionsSpec ↔ (fun x => (a x).val) ∈ I.solutionsSpec

def capSolvable : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (U : ∀ x, Set (D x)), (I.capSpec U).SolvableSpec ↔ ∃ a ∈ I.solutionsSpec, ∀ x, a x ∈ U x

def subdirectSolutions : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
  I.SubdirectSolutionsSpec ↔ ∀ x, I.solutionUnarySpec x = Set.univ

def solutionTableUnary : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (p : Finset V) (i : p), (I.solutionTableSpec p).unarySpec i = I.solutionUnarySpec i.val

def solutionTableBinary : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (p : Finset V) (i j : p) (a : D i.val) (b : D j.val),
    (I.solutionTableSpec p).binarySpec i j a b ↔ I.solutionBinarySpec i.val j.val a b

def solutionTableProject : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    {p q : Finset V} (h : p ⊆ q), (I.solutionTableSpec q).projectSpec p h = I.solutionTableSpec p

def projectionRestrictsSolution : Prop := ∀ {V : Type v} {D : V → Type u} {I : TableInstance D}
    (J : I.ProjectionInstance) {a : I.Assignment},
    a ∈ I.solutionsSpec → (fun x : J.retained => a x.val) ∈ J.toInstanceSpec.solutionsSpec

def stepSelf : Prop := ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} {x : V}
    (e : I.Step x x), (I.table e.index).SubdirectSpec → ∀ a b : D x, e.relSpec a b ↔ a = b

def walkNil : Prop := ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} {x : V}
    (a b : D x), (TableInstance.Walk.nil : I.Walk x x).relSpec a b ↔ a = b

def walkCons : Prop := ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} {x y z : V}
    (e : I.Step x y) (p : I.Walk y z) (a : D x) (c : D z),
    (TableInstance.Walk.cons e p).relSpec a c ↔ ∃ b, e.relSpec a b ∧ p.relSpec b c

def walkAppend : Prop := ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} {x y z : V}
    (p : I.Walk x y) (q : I.Walk y z) (a : D x) (c : D z),
    (p.appendSpec q).relSpec a c ↔ ∃ b, p.relSpec a b ∧ q.relSpec b c

def walkReverse : Prop := ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} {x y : V}
    (p : I.Walk x y) (a : D x) (b : D y), p.reverseSpec.relSpec b a ↔ p.relSpec a b

def valueReachable : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (x y : V) (a : D x) (b : D y),
    I.valueGraphSpec.Reachable ⟨x, a⟩ ⟨y, b⟩ ↔ ∃ p : I.Walk x y, p.relSpec a b

def linkedValueReachable : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D),
    I.LinkedSpec ↔ ∀ x (a b : D x), I.valueGraphSpec.Reachable ⟨x, a⟩ ⟨x, b⟩

def valuePropagates : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    {x y : V}, I.scopeGraphSpec.Reachable x y → I.ArcConsistentSpec →
    ∀ a : D x, ∃ b : D y, I.valueGraphSpec.Reachable ⟨x, a⟩ ⟨y, b⟩

def linkedComponent : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    [∀ x, Nonempty (D x)], I.ArcConsistentSpec → ∀ z : V,
    (∀ x, I.scopeGraphSpec.Reachable z x → ∀ a b : D x, ∃ p : I.Walk x x, p.relSpec a b) ↔
      (I.componentValueGraphSpec z).Connected

def linkedComponentOfSubdirect : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    (z : V) [Nonempty (D z)], I.arcConsistentOnComponentSpec z →
    ((∀ x, I.scopeGraphSpec.Reachable z x → ∀ a b : D x, ∃ p : I.Walk x x, p.relSpec a b) ↔
      (I.componentValueGraphSpec z).Connected)

def linkedWholeGraph : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    [∀ x, Nonempty (D x)], I.ArcConsistentSpec → I.ScopeConnectedSpec →
    (I.LinkedSpec ↔ I.valueGraphSpec.Connected)

def linkedUsedGraph : Prop := ∀ {V : Type v} {D : V → Type u} (I : TableInstance D)
    [∀ x, Nonempty (D x)], I.ArcConsistentSpec → I.usedScopeGraphSpec.Connected →
    (I.LinkedOnUsedSpec ↔ I.usedValueGraphSpec.Connected)

def replacementSolutions : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (I : TableInstance D)
    [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) (k : I.Index) (a : I.Assignment),
    a ∈ (I.replaceByWeakeningsSpec A k).solutionsSpec ↔
      (∀ j : I.Index, j ≠ k → (I.table j).holdsSpec a) ∧
        (fun i : (I.table k).scope => a i.val) ∈ (I.table k).weakeningRowsSpec A

def criticalOfRestoration : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (I : TableInstance D)
    [∀ x, Finite (D x)] (A : ∀ x, Algebra S (D x)) (k : I.Index) (P : Set I.Assignment),
    (I.table k).CompatibleSpec A →
    (¬ ∃ a ∈ P, a ∈ I.solutionsSpec) →
    (∃ a ∈ P, a ∈ (I.replaceByWeakeningsSpec A k).solutionsSpec) →
    (I.table k).CriticalSpec A

def capCompatible : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}} (T : Table D)
    (A : ∀ x, Algebra S (D x)) (U : ∀ x, Set (D x)) (hU : ∀ x, IsSubuniverse (A x) (U x)),
    T.CompatibleSpec A → (T.capSpec U).CompatibleSpec (fun x => (hU x).algebra)

def projectionAllUsedIff : Prop :=
  ∀ {V : Type v} {D : V → Type u} {I : TableInstance D} (J : I.ProjectionInstance),
    J.AllUsedSpec ↔ ∀ x : J.retained, J.toInstanceSpec.UsedSpec x

def fixedTemplateAmbientType := typeOf (@fixedTemplateAmbient)

def fixedTemplateInstanceType := typeOf (@fixedTemplateInstance)

def fixedTemplateSolutions : Prop :=
  ∀ {L : TopicsUA.CSP.Signature.{w}} (I : Instance L) (D : Template.{w, u} L)
    (a : Specs.assignment I D), a ∈ (fixedTemplateInstance I D).solutionsSpec ↔ Specs.satisfies I D a

def domainAlgebrasType := typeOf (@domainAlgebras)

def specialWNUFamilyType := typeOf (@specialWNUFamily)

end WalksSpec
end TopicsUA.CSP
