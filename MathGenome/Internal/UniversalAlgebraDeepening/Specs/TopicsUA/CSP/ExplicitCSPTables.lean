import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Choose.Bounds
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SpecialWNU
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

/-! Finite tables for the fixed-template algorithm of ZA06. -/

namespace TopicsUA.CSP.ExplicitCSPTablesSpec

open UniversalAlgebra

universe u v w

variable {V : Type v} {D : V → Type u}

instance explicitTableDecidableEq [DecidableEq V] [∀ x, Fintype (D x)]
    [∀ x, DecidableEq (D x)] : DecidableEq (ExplicitTable D) := fun ⟨p, R⟩ ⟨q, S⟩ =>
  if h : p = q then
    match q, h, S with
    | _, rfl, S => if hR : R = S then isTrue (congrArg (ExplicitTable.mk p) hR)
                  else isFalse (fun e => hR (ExplicitTable.mk.injEq _ _ _ _ |>.mp e |>.2.eq))
  else isFalse (fun e => h (congrArg ExplicitTable.scope e))

section FiniteTables

variable [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

def project (T : ExplicitTable D) (p : Finset V) (h : p ⊆ T.scope) : ExplicitTable D :=
  ⟨p, T.rows.image (Table.restrictTupleSpec h)⟩

def cylinder (T : ExplicitTable D) (q : Finset V) (h : T.scope ⊆ q) : ExplicitTable D :=
  ⟨q, Finset.univ.filter (fun r => Table.restrictTupleSpec h r ∈ T.rows)⟩

def supportTest (T : ExplicitTable D) (p : Finset V) (h : p ⊆ T.scope) : Prop :=
  (cylinder (project T p h) T.scope h).rows = T.rows

instance (T : ExplicitTable D) (p : Finset V) (h : p ⊆ T.scope) :
    Decidable (supportTest T p h) :=
  (inferInstance : DecidableEq (Finset (ScopeTuple D T.scope))) _ _

def essentialScope (T : ExplicitTable D) : Finset V :=
  T.scope.filter (fun x => ¬ supportTest T (T.scope.erase x) (Finset.erase_subset _ _))

def normalize (T : ExplicitTable D) : ExplicitTable D :=
  project T (essentialScope T) (Finset.filter_subset _ _)

def isFull (T : ExplicitTable D) : Prop := T.rows = Finset.univ

instance (T : ExplicitTable D) : Decidable (isFull T) :=
  inferInstanceAs (Decidable (T.rows = Finset.univ))

def normalizeInput [Fintype V] (ts : List (ExplicitTable D)) : Option (List (ExplicitTable D)) :=
  if (∀ x, Fintype.card (D x) ≠ 0) ∧ (∀ T ∈ ts, T.rows.Nonempty) then
    some (((ts.map normalize).filter (fun T => decide (¬ isFull T))).dedup)
  else none

/-- The second component counts the predicate calls in a short-circuiting list scan. -/
def scanAnyCount {α : Type*} (test : α → Bool) : List α → Bool × Nat
  | [] => (false, 0)
  | a :: as =>
    if test a then (true, 1)
    else
      let rest := scanAnyCount test as
      (rest.1, rest.2 + 1)

/-- Charge one visit per occurrence and one comparison per entry searched in
the deduplicated tail, as in the pairwise filter underlying `List.dedup`. -/
def dedupCount {α : Type*} [DecidableEq α] : List α → List α × Nat
  | [] => ([], 0)
  | a :: as =>
    let rest := dedupCount as
    let search := scanAnyCount (fun b => decide (a = b)) rest.1
    (if search.1 then rest.1 else a :: rest.1, rest.2 + search.2 + 1)

/-- One table visit, at most one support test per coordinate, one projection,
and one full-table test are charged for each occurrence. -/
def normalizationCandidates : List (ExplicitTable D) → List (ExplicitTable D) × Nat
  | [] => ([], 0)
  | T :: ts =>
    let Q := normalize T
    let rest := normalizationCandidates ts
    (if isFull Q then rest.1 else Q :: rest.1, rest.2 + T.scope.card + 3)

/-- Cost in local table operations. The domain sweep is charged in full even
if rejection can short-circuit. The other passes and equality tests follow
the explicit list traversals; the cost of operating within a bounded table
is controlled by the scope and tuple bounds. -/
def normalizeInputCount [Fintype V] (ts : List (ExplicitTable D)) :
    Option (List (ExplicitTable D)) × Nat :=
  let scan := scanAnyCount (fun T => decide (¬ T.rows.Nonempty)) ts
  let initial := Fintype.card V + scan.2
  if (∀ x, Fintype.card (D x) ≠ 0) ∧ scan.1 = false then
    let candidates := normalizationCandidates ts
    let out := dedupCount candidates.1
    (some out.1, initial + candidates.2 + out.2)
  else (none, initial)

def closedRows {m : Nat} (f : DomainOperations D m) (T : ExplicitTable D) : Prop :=
  ∀ a : Fin m → ScopeTuple D T.scope, (∀ j, a j ∈ T.rows) →
    (fun i : T.scope => f i.val (fun j => a j i)) ∈ T.rows

instance {m : Nat} (f : DomainOperations D m) (T : ExplicitTable D) :
    Decidable (closedRows f T) := inferInstanceAs (Decidable (∀ a : Fin m → ScopeTuple D T.scope,
      (∀ j, a j ∈ T.rows) → (fun i : T.scope => f i.val (fun j => a j i)) ∈ T.rows))

def compatibleRows {m : Nat} (f : DomainOperations D m) (p : Finset V) :
    Finset (Finset (ScopeTuple D p)) :=
  (Finset.univ.powerset).filter (fun R => closedRows f ⟨p, R⟩)

def strictRows {m : Nat} (f : DomainOperations D m) (T : ExplicitTable D) :
    Finset (Finset (ScopeTuple D T.scope)) :=
  (compatibleRows f T.scope).filter (T.rows ⊂ ·)

def weakenings {m : Nat} (f : DomainOperations D m) (T : ExplicitTable D) :
    Finset (ExplicitTable D) :=
  ((strictRows f T).image (fun R => normalize ⟨T.scope, R⟩)).filter (fun Q => ¬ isFull Q)

def cap (T : ExplicitTable D) (U : ∀ x, Finset (D x)) :
    ExplicitTable (fun x => ↥(U x)) :=
  ⟨T.scope, Finset.univ.filter (fun r => (fun i => (r i).val) ∈ T.rows)⟩

def normalizeCapped [Fintype V] (ts : List (ExplicitTable D)) (U : ∀ x, Finset (D x)) :
    Option (List (ExplicitTable (fun x => ↥(U x)))) :=
  normalizeInput (ts.map (fun T => cap T U))

def testAssignment (ts : List (ExplicitTable D)) (a : ∀ x, D x) : Bool :=
  ts.all fun T => decide ((fun i : T.scope => a i.val) ∈ T.rows)

/-- A replacement drops the indicated occurrence and adds all its normalized
strict weakenings. The resulting set merges identical tables. -/
def replaceOne {m : Nat} (f : DomainOperations D m) (ts : List (ExplicitTable D))
    (j : Fin ts.length) : Finset (ExplicitTable D) :=
  (ts.eraseIdx j.val).toFinset ∪ weakenings f ts[j]

def replaceAll {m : Nat} (f : DomainOperations D m) (ts : List (ExplicitTable D)) :
    Finset (ExplicitTable D) :=
  ts.toFinset.biUnion (weakenings f)

def unarySize (T : ExplicitTable D) (i : T.scope) : Nat :=
  (T.rows.image (fun r => r i)).card

def unarySizeSum (T : ExplicitTable D) : Nat :=
  ∑ i : T.scope, unarySize T i

/-- A natural-number encoding of the source's lexicographic rank on bounded tables. -/
def rank (d k : Nat) (T : ExplicitTable D) : Nat :=
  (T.scope.card * (k * d + 1) + unarySizeSum T) * (d ^ k + 1) + (d ^ k - T.rows.card)

end FiniteTables

section Template

variable {L : Signature.{w}} (B : Template.{w, u} L)

/-- Relation tables stored once for the fixed template. -/
abbrev RelationData := ∀ s, Finset (Fin (L.arity s) → B.Carrier)

def represents (rel : RelationData B) : Prop :=
  ∀ s, (rel s : Set (Fin (L.arity s) → B.Carrier)) = B.Rel s

def preserves {m : Nat} (f : (Fin m → B.Carrier) → B.Carrier) : Prop :=
  ∀ s (a : Fin m → Fin (L.arity s) → B.Carrier), (∀ j, a j ∈ B.Rel s) →
    (fun i => f (fun j => a j i)) ∈ B.Rel s

variable [DecidableEq B.Carrier]

def occurrence (rel : RelationData B) {n : Nat} (c : Constraint L n) :
    ExplicitTable (fun _ : Fin n => B.Carrier) :=
  let p := Finset.univ.image c.2
  ⟨p, Finset.univ.filter fun r =>
    (fun j => r ⟨c.2 j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) ∈ rel c.1⟩

def compile (rel : RelationData B) (I : Instance L) :
    Option (List (ExplicitTable (fun _ : Fin I.numVars => B.Carrier))) :=
  normalizeInput (I.constraints.map (occurrence B rel))

def compileWord (rel : RelationData B) (e : TimeModelSpec.SymbolEnumeration L)
    (w : TimeModelSpec.Word) :
    Option (Σ n, List (ExplicitTable (fun _ : Fin n => B.Carrier))) :=
  match TimeModelSpec.decodeInstance e w with
  | none => none
  | some I => (compile B rel I).map fun tables => ⟨I.numVars, tables⟩

end Template

section Dictionaries

variable {A : Type u} [Fintype A] [DecidableEq A]

def allDomains : Finset (Finset A) := Finset.univ.powerset

def boundedScopes (n k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.range (k + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j)

def tableCatalogue {n m : Nat} {E : Fin n → Type u} [∀ x, Fintype (E x)]
    [∀ x, DecidableEq (E x)] (f : DomainOperations E m) (k : Nat) :
    Finset (ExplicitTable E) :=
  (boundedScopes n k).biUnion fun p => (compatibleRows f p).image (ExplicitTable.mk p)

/-- Values in the fixed dictionary. The PC entry records both a congruence graph
and one of its classes. -/
inductive Choice (A : Type u) where
  | ba (cap : Finset A)
  | center (cap : Finset A)
  | pc (graph : Finset (A × A)) (cap : Finset A)
  deriving DecidableEq

def allChoices : Finset (Choice A) :=
  allDomains.image Choice.ba ∪ allDomains.image Choice.center ∪
    ((Finset.univ.powerset : Finset (Finset (A × A))) ×ˢ allDomains).image
      (fun (g, C) => Choice.pc g C)

/-- The choice predicate uses the algebra of the current domain. Any center witnesses
are confined to the semantics used to fill the fixed dictionary. -/
def validChoice {m : Nat} (f : (Fin m → A) → A) (U : Finset A) (choice : Choice A) : Prop :=
  ∃ hU : IsSubuniverse (OperationIdentitiesSpec.algebra f) (U : Set A),
    let M := hU.algebra
    let proper := fun C : Finset A => C.Nonempty ∧ C ⊂ U
    let subset := fun C : Finset A => {x : ↥(U : Set A) | x.val ∈ C}
    match choice with
    | .ba C => proper C ∧ CentersSpec.binaryAbsorber M (subset C)
    | .center C => proper C ∧ CentersSpec.center M () (subset C)
    | .pc G C => proper C ∧ ∃ θ : Congruence M, CentersSpec.pcQuotient () θ ∧
      (∀ a b : ↥(U : Set A), θ a b ↔ (a.val, b.val) ∈ G) ∧
      (∀ a b : A, (a,b) ∈ G → a ∈ U ∧ b ∈ U) ∧
      ∃ a : ↥(U : Set A), ∀ b : ↥(U : Set A), b.val ∈ C ↔ θ a b

def lookup (dictionary : Finset (Finset A × Choice A)) (U : Finset A) : Finset (Choice A) :=
  allChoices.filter (fun c => (U, c) ∈ dictionary)

end Dictionaries

section Obligations

variable [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

def ProjectCorrect : Prop := ∀ (T : ExplicitTable D) (p : Finset V) (h : p ⊆ T.scope),
  (project T p h).toTable = T.toTable.projectSpec p h

def CylinderCorrect : Prop := ∀ (T : ExplicitTable D) (q : Finset V) (h : T.scope ⊆ q),
  (cylinder T q h).toTable = T.toTable.cylinderSpec q h

def CapCorrect : Prop := ∀ (T : ExplicitTable D) (U : ∀ x, Finset (D x)),
  (cap T U).toTable = T.toTable.capSpec (fun x => ↑(U x))

def NormalizeCorrect : Prop := ∀ (T : ExplicitTable D),
  (normalize T).toTable = T.toTable.normalizeSpec

def NormalizeInputCorrect [Fintype V] : Prop := ∀ (ts : List (ExplicitTable D))
  (a : ∀ x, D x),
  (∃ out, normalizeInput ts = some out ∧ a ∈ (explicitTableInstance out).solutionsSpec) ↔
    a ∈ (explicitTableInstance ts).solutionsSpec

def NormalizeInputForm [Fintype V] : Prop := ∀ (ts out : List (ExplicitTable D)),
  normalizeInput ts = some out → out.Nodup ∧
    (∀ x, Nonempty (D x)) ∧
    ∀ T ∈ out, T.rows.Nonempty ∧ ¬ isFull T ∧
      (∀ i : T.scope, ¬ T.toTable.DummySpec i) ∧
      ∃ R ∈ ts, T = normalize R

def RejectExactly [Fintype V] : Prop := ∀ ts : List (ExplicitTable D),
  normalizeInput ts = none ↔ (∃ x, IsEmpty (D x)) ∨ ∃ T ∈ ts, T.rows = ∅

def BaseCases : Prop :=
  ((∀ x, Nonempty (D x)) → (explicitTableInstance ([] : List (ExplicitTable D))).SolvableSpec) ∧
  ∀ (ts : List (ExplicitTable D)) (a : ∀ x, D x), (∀ x (b : D x), b = a x) →
    ((explicitTableInstance ts).SolvableSpec ↔ a ∈ (explicitTableInstance ts).solutionsSpec)

def SingletonTest : Prop := ∀ (ts : List (ExplicitTable D)) (a : ∀ x, D x),
  (∀ x (b : D x), b = a x) →
    ((explicitTableInstance ts).SolvableSpec ↔ testAssignment ts a = true)

def NormalizeCappedCorrect [Fintype V] : Prop := ∀ (ts : List (ExplicitTable D))
    (U : ∀ x, Finset (D x)) (a : ∀ x, ↥(U x)),
  (∃ out, normalizeCapped ts U = some out ∧ a ∈ (explicitTableInstance out).solutionsSpec) ↔
    (fun x => (a x).val) ∈ (explicitTableInstance ts).solutionsSpec

def CompatibleRowsCorrect : Prop := ∀ {m} (f : DomainOperations D m) p R,
  R ∈ compatibleRows f p ↔
    (Table.mk p (↑R)).CompatibleSpec (WalksSpec.domainAlgebras f)

def WeakeningMembership : Prop := ∀ {m} (f : DomainOperations D m) (T Q : ExplicitTable D),
  Q ∈ weakenings f T ↔ ¬ isFull Q ∧
    (∃ R, T.toTable.StrictWeakeningSpec (WalksSpec.domainAlgebras f) R ∧
      Q.toTable = (Table.mk T.scope R).normalizeSpec)

def WeakeningCorrect : Prop := ∀ {m} (f : DomainOperations D m) (T : ExplicitTable D)
    (a : ∀ x, D x),
  (∀ Q ∈ weakenings f T, Q.toTable.holdsSpec a) ↔
    (fun i : T.scope => a i.val) ∈ T.toTable.weakeningRowsSpec (WalksSpec.domainAlgebras f)

def WeakeningCylinder : Prop := ∀ {m} (f : DomainOperations D m) (T Q : ExplicitTable D),
  Q ∈ weakenings f T ↔ ¬ isFull Q ∧ (∀ i : Q.scope, ¬ Q.toTable.DummySpec i) ∧
    ∃ h : Q.scope ⊆ T.scope,
      Q.toTable.CompatibleSpec (WalksSpec.domainAlgebras f) ∧
      T.rows ⊂ (cylinder Q T.scope h).rows

def ReplaceOneCorrect : Prop := ∀ {m} (f : DomainOperations D m) (ts : List (ExplicitTable D))
    (j : Fin ts.length) (a : ∀ x, D x),
  let I := explicitTableInstance ts
  let i : I.Index := ⟨j.val, by simp [I, explicitTableInstance, TableInstance.Index]⟩
  (∀ Q ∈ replaceOne f ts j, Q.toTable.holdsSpec a) ↔
    a ∈ (I.replaceByWeakeningsSpec (WalksSpec.domainAlgebras f) i).solutionsSpec

def ReplaceAllCorrect : Prop := ∀ {m} (f : DomainOperations D m) (ts : List (ExplicitTable D))
    (a : ∀ x, D x),
  (∀ Q ∈ replaceAll f ts, Q.toTable.holdsSpec a) ↔
    ∀ T ∈ ts, (fun i : T.scope => a i.val) ∈
      T.toTable.weakeningRowsSpec (WalksSpec.domainAlgebras f)

def RankBound : Prop := ∀ (d k : Nat) (T : ExplicitTable D),
  (∀ x, Fintype.card (D x) ≤ d) → T.scope.card ≤ k →
    rank d k T < (k + 1) * (k * d + 1) * (d ^ k + 1)

def WeakeningRank : Prop := ∀ {m} (f : DomainOperations D m) (d k : Nat)
    (T Q : ExplicitTable D), 0 < d → (∀ x, Fintype.card (D x) ≤ d) → T.scope.card ≤ k →
    T.toTable.SubdirectSpec → Q ∈ weakenings f T → rank d k Q < rank d k T

def EnumerationBounds : Prop := ∀ {m} (f : DomainOperations D m) (d k : Nat)
    (T : ExplicitTable D), 0 < d → (∀ x, Fintype.card (D x) ≤ d) → T.scope.card ≤ k →
    Fintype.card (ScopeTuple D T.scope) ≤ d ^ k ∧
    (compatibleRows f T.scope).card ≤ 2 ^ (d ^ k) ∧
    (weakenings f T).card ≤ 2 ^ (d ^ k)

def SpecialPolymorphism : Prop := ∀ {L : Signature.{w}} (B : Template.{w,u} L) {n}
    (f : (Fin n → B.Carrier) → B.Carrier), 3 ≤ n → OperationIdentitiesSpec.wnu f →
    preserves B f → ∃ (m : Nat) (t : Term (OperationIdentitiesSpec.signature n) (Fin m)),
      n ≤ m ∧ (Odd n → Odd m) ∧
      OperationIdentitiesSpec.specialWNU (t.eval (OperationIdentitiesSpec.algebra f)) ∧
      preserves B (t.eval (OperationIdentitiesSpec.algebra f))

def RelationDataExists : Prop := ∀ {L : Signature.{w}} (B : Template.{w,u} L),
  ∃ rel : RelationData B, represents B rel

def CompileCorrect : Prop := ∀ {L : Signature.{w}} (B : Template.{w,u} L)
    [DecidableEq B.Carrier] (rel : RelationData B), represents B rel →
    ∀ (I : Instance L) (a : Specs.assignment I B),
      (∃ out, compile B rel I = some out ∧ a ∈ (explicitTableInstance out).solutionsSpec) ↔
        Specs.satisfies I B a

def CompileCompatible : Prop := ∀ {L : Signature.{w}} (B : Template.{w,u} L)
    [DecidableEq B.Carrier] (rel : RelationData B), represents B rel →
    ∀ {m} (f : (Fin m → B.Carrier) → B.Carrier), preserves B f →
    ∀ (I : Instance L) out, compile B rel I = some out →
      (explicitTableInstance out).CompatibleSpec (WalksSpec.domainAlgebras (fun _ => f)) ∧
      ∀ T ∈ out, T.scope.card ≤ TimeModelSpec.maxArity L

def CompileWordCorrect : Prop := ∀ {L : Signature.{w}} (B : Template.{w,u} L)
    [DecidableEq B.Carrier] (rel : RelationData B), represents B rel →
    ∀ (e : TimeModelSpec.SymbolEnumeration L) w,
      (∃ out, compileWord B rel e w = some out ∧
        (explicitTableInstance out.2).SolvableSpec) ↔ TimeModelSpec.cspLanguage e B w

def ScopeBound : Prop := ∀ n k, (∀ p : Finset (Fin n), p ∈ boundedScopes n k ↔ p.card ≤ k) ∧
    (boundedScopes n k).card ≤ (k + 1) * (n + 1) ^ k

def CatalogueCorrect : Prop := ∀ {n m : Nat} {E : Fin n → Type u} [∀ x, Fintype (E x)]
    [∀ x, DecidableEq (E x)] (f : DomainOperations E m) (k : Nat) (T : ExplicitTable E),
  T ∈ tableCatalogue f k ↔ T.scope.card ≤ k ∧
    T.toTable.CompatibleSpec (WalksSpec.domainAlgebras f)

def CatalogueBound : Prop := ∀ {n m : Nat} {E : Fin n → Type u} [∀ x, Fintype (E x)]
    [∀ x, DecidableEq (E x)] (f : DomainOperations E m) (d k : Nat),
  0 < d → (∀ x, Fintype.card (E x) ≤ d) →
    (tableCatalogue f k).card ≤ (k + 1) * (n + 1) ^ k * 2 ^ (d ^ k)

def DictionaryCorrect : Prop := ∀ {A : Type u} [Fintype A] [DecidableEq A] {m}
    (f : (Fin m → A) → A),
    ∃ data : Finset (Finset A × Choice A), ∀ U c, c ∈ lookup data U ↔ validChoice f U c

def DictionaryBound : Prop := ∀ {A : Type u} [Fintype A] [DecidableEq A],
    (allDomains (A := A)).card = 2 ^ Fintype.card A ∧
    (allChoices (A := A)).card ≤ 2 * 2 ^ Fintype.card A +
      2 ^ (Fintype.card A * Fintype.card A) * 2 ^ Fintype.card A

def RestrictedCompatible : Prop := ∀ {m} (f : DomainOperations D m)
    (T : ExplicitTable D) (U : ∀ x, Finset (D x))
    (hU : ∀ x, IsSubuniverse (OperationIdentitiesSpec.algebra (f x)) (↑(U x) : Set (D x))),
    T.toTable.CompatibleSpec (WalksSpec.domainAlgebras f) →
      (cap T U).toTable.CompatibleSpec (fun x => (hU x).algebra)

def RestrictionRank : Prop := ∀ (d k : Nat) (T : ExplicitTable D) (U : ∀ x, Finset (D x)),
    0 < d → (∀ x, Fintype.card (D x) ≤ d) → T.scope.card ≤ k →
    rank d k (normalize (cap T U)) ≤ rank d k T

def DomainEnumeration : Prop := ∀ {A : Type u} [Fintype A] [DecidableEq A] (U : Finset A),
    U ∈ allDomains

def NormalizeInputSize [Fintype V] : Prop := ∀ (ts out : List (ExplicitTable D)),
    normalizeInput ts = some out → out.length ≤ ts.length

def NormalizeInputCountCorrect [Fintype V] : Prop := ∀ (ts : List (ExplicitTable D)),
  (normalizeInputCount ts).1 = normalizeInput ts

def NormalizeInputCountBound [Fintype V] : Prop := ∀ (ts : List (ExplicitTable D)) (k : Nat),
  (∀ T ∈ ts, T.scope.card ≤ k) →
    (normalizeInputCount ts).2 ≤ Fintype.card V + (k + 5) * ts.length + ts.length ^ 2

def CompileNormalizationWork : Prop := ∀ {L : Signature.{w}} (B : Template.{w,u} L)
    [DecidableEq B.Carrier] (rel : RelationData B) (I : Instance L),
  let counted := normalizeInputCount (I.constraints.map (occurrence B rel))
  counted.1 = compile B rel I ∧
    counted.2 ≤ I.numVars + (TimeModelSpec.maxArity L + 5) * I.constraints.length +
      I.constraints.length ^ 2

def CappedNormalizationWork [Fintype V] : Prop := ∀ (ts : List (ExplicitTable D))
    (U : ∀ x, Finset (D x)) (k : Nat),
  (∀ T ∈ ts, T.scope.card ≤ k) →
    let counted := normalizeInputCount (ts.map (fun T => cap T U))
    counted.1 = normalizeCapped ts U ∧
      counted.2 ≤ Fintype.card V + (k + 5) * ts.length + ts.length ^ 2

def ProjectedScopes : Prop := ∀ (T : ExplicitTable D) (p : Finset V),
    p ∈ T.scope.powerset ↔ p ⊆ T.scope

def ClosureChecks : Prop := ∀ (m d k : Nat) (T : ExplicitTable D),
    0 < d → (∀ x, Fintype.card (D x) ≤ d) → T.scope.card ≤ k →
    Fintype.card (Fin m → ScopeTuple D T.scope) ≤ (d ^ k) ^ m

end Obligations

private def interfaceType {α : Sort*} (_ : α) := α

set_option linter.checkUnivs false

def projectType := interfaceType (@project)
def cylinderType := interfaceType (@cylinder)
def supportTestType := interfaceType (@supportTest)
def essentialScopeType := interfaceType (@essentialScope)
def normalizeType := interfaceType (@normalize)
def isFullType := interfaceType (@isFull)
def normalizeInputType := interfaceType (@normalizeInput)
def normalizeInputCountType := interfaceType (@normalizeInputCount)
def closedRowsType := interfaceType (@closedRows)
def compatibleRowsType := interfaceType (@compatibleRows)
def strictRowsType := interfaceType (@strictRows)
def weakeningsType := interfaceType (@weakenings)
def capType := interfaceType (@cap)
def normalizeCappedType := interfaceType (@normalizeCapped)
def testAssignmentType := interfaceType (@testAssignment)
def replaceOneType := interfaceType (@replaceOne)
def replaceAllType := interfaceType (@replaceAll)
def unarySizeType := interfaceType (@unarySize)
def unarySizeSumType := interfaceType (@unarySizeSum)
def rankType := interfaceType (@rank)
def representsType := interfaceType (@represents)
def preservesType := interfaceType (@preserves)
def occurrenceType := interfaceType (@occurrence)
def compileType := interfaceType (@compile)
def compileWordType := interfaceType (@compileWord)
def allDomainsType := interfaceType (@allDomains)
def boundedScopesType := interfaceType (@boundedScopes)
def tableCatalogueType := interfaceType (@tableCatalogue)
def allChoicesType := interfaceType (@allChoices)
def validChoiceType := interfaceType (@validChoice)
def lookupType := interfaceType (@lookup)
def RelationDataType := interfaceType (@RelationData)
def ChoiceType := interfaceType (@Choice)


private def tableStatement
    (P : ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, Fintype (D x)]
      [∀ x, DecidableEq (D x)], Prop) : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, Fintype (D x)]
    [∀ x, DecidableEq (D x)], P (D := D)

private def finiteVariableStatement
    (P : ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, Fintype (D x)]
      [∀ x, DecidableEq (D x)] [Fintype V], Prop) : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, Fintype (D x)]
    [∀ x, DecidableEq (D x)] [Fintype V], P (D := D)

def projectValue : projectType := @project
def cylinderValue : cylinderType := @cylinder
def supportTestValue : supportTestType := @supportTest
def essentialScopeValue : essentialScopeType := @essentialScope
def normalizeValue : normalizeType := @normalize
def isFullValue : isFullType := @isFull
def normalizeInputValue : normalizeInputType := @normalizeInput
def normalizeInputCountValue : normalizeInputCountType := @normalizeInputCount
def closedRowsValue : closedRowsType := @closedRows
def compatibleRowsValue : compatibleRowsType := @compatibleRows
def strictRowsValue : strictRowsType := @strictRows
def weakeningsValue : weakeningsType := @weakenings
def capValue : capType := @cap
def unarySizeValue : unarySizeType := @unarySize
def unarySizeSumValue : unarySizeSumType := @unarySizeSum
def rankValue : rankType := @rank
def representsValue : representsType := @represents
def preservesValue : preservesType := @preserves
def occurrenceValue : occurrenceType := @occurrence
def compileValue : compileType := @compile
def compileWordValue : compileWordType := @compileWord
def allDomainsValue : allDomainsType := @allDomains
def boundedScopesValue : boundedScopesType := @boundedScopes
def allChoicesValue : allChoicesType := @allChoices
def validChoiceValue : validChoiceType := @validChoice
def lookupValue : lookupType := @lookup
def RelationDataValue : RelationDataType := @RelationData
def ChoiceValue : ChoiceType := @Choice
def ProjectCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => ProjectCorrect (D := D))
def CylinderCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => CylinderCorrect (D := D))
def CapCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => CapCorrect (D := D))
def NormalizeCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => NormalizeCorrect (D := D))
def NormalizeInputCorrectStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => NormalizeInputCorrect (D := D))
def NormalizeInputFormStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => NormalizeInputForm (D := D))
def RejectExactlyStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => RejectExactly (D := D))
def BaseCasesStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => BaseCases (D := D))
def CompatibleRowsCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => CompatibleRowsCorrect (D := D))
def WeakeningMembershipStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => WeakeningMembership (D := D))
def WeakeningCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => WeakeningCorrect (D := D))
def WeakeningCylinderStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => WeakeningCylinder (D := D))
def RankBoundStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => RankBound (D := D))
def WeakeningRankStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => WeakeningRank (D := D))
def EnumerationBoundsStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => EnumerationBounds (D := D))
def RestrictedCompatibleStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => RestrictedCompatible (D := D))
def RestrictionRankStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => RestrictionRank (D := D))
def NormalizeInputSizeStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => NormalizeInputSize (D := D))
def ProjectedScopesStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => ProjectedScopes (D := D))
def ClosureChecksStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => ClosureChecks (D := D))
def normalizeCappedValue : normalizeCappedType := @normalizeCapped
def testAssignmentValue : testAssignmentType := @testAssignment
def replaceOneValue : replaceOneType := @replaceOne
def replaceAllValue : replaceAllType := @replaceAll
def tableCatalogueValue : tableCatalogueType := @tableCatalogue
def SingletonTestStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => SingletonTest (D := D))
def NormalizeCappedCorrectStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => NormalizeCappedCorrect (D := D))
def ReplaceOneCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => ReplaceOneCorrect (D := D))
def ReplaceAllCorrectStatement : Prop :=
  tableStatement.{u,v} (fun {_} {D} _ _ _ => ReplaceAllCorrect (D := D))
def NormalizeInputCountCorrectStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => NormalizeInputCountCorrect (D := D))
def NormalizeInputCountBoundStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => NormalizeInputCountBound (D := D))
def CappedNormalizationWorkStatement : Prop :=
  finiteVariableStatement.{u,v} (fun {_} {D} _ _ _ _ => CappedNormalizationWork (D := D))

end TopicsUA.CSP.ExplicitCSPTablesSpec
