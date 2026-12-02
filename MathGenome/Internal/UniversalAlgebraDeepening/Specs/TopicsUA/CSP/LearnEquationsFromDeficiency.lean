import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ExplicitCSPTables
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OneEquationForLinkedDeficiency

namespace TopicsUA.CSP.Affine.LearningSpec

open UniversalAlgebra WalksSpec
open BasicSpec LiftingQueriesSpec
open LinkedDeficiencyFieldEnlargementSpec (allWeakened)

universe u v

variable {V : Type v} {D : V → Type u} {m : ℕ}
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

/-- The recursive decision call on an instance with prescribed domain lists. -/
abbrev CapOracle (D : V → Type u) :=
  TableInstance D → (∀ x, Finset (D x)) → Bool

def answersBelow [Fintype V] (bound : ℕ) (oracle : CapOracle D) : Prop :=
  ∀ J U, (∀ x, (U x).Nonempty) → maxDomain U < bound →
    (oracle J U = true ↔ (J.capSpec fun x => (U x : Set (D x))).SolvableSpec)

def seedsFull [Fintype V] [∀ x, Fintype (D x)] (F : ParameterFamily A)
    (oracle : CapOracle D) (I : TableInstance D) : Bool :=
  (MembershipQuerySpec.seeds F.space.toPrimeSpace).all (liftQuery F (oracle I))

/-- Try single replacements in occurrence order. Preserve a failed seed query
and remove duplicate tables after each successful replacement. -/
noncomputable def nextWeakening [Fintype V] [∀ x, Fintype (D x)] [∀ x, Finite (D x)]
    (F : ParameterFamily A) (oracle : CapOracle D) (I : TableInstance D) :
    Option (TableInstance D) :=
  let replace := fun k : I.Index => CrucialWeakeningSpec.deduplicate
    (I.replaceByWeakeningsSpec A k)
  ((List.finRange I.constraints.length).find? fun k => !seedsFull F oracle (replace k)).map replace

def learningStep [Fintype V] [∀ x, Fintype (D x)] [∀ x, Finite (D x)]
    (F : ParameterFamily A) (oracle : CapOracle D) (I J : TableInstance D) : Prop :=
  nextWeakening F oracle I = some J

/-- The step relation is well founded. At a failed seed it reaches a deficient
descendant whose every individual replacement is full in the parameter space. -/
def weakeningLoopCorrect.{a, b} : Prop :=
  ∀ {V : Type b} {D : V → Type a} [Fintype V] [∀ x, Fintype (D x)] {m : ℕ}
    (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D m) (F : ParameterFamily (domainAlgebras f))
      (oracle : CapOracle D),
      (∃ x, Nontrivial (D x)) →
      (∀ x, Nontrivial (D x) → Nontrivial (F.quotients x).space.Point) →
      answersBelow (maxDomain (D := D) fun _ => Finset.univ) oracle →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      CrucialWeakeningSpec.normalized I.toTableInstance →
      WellFounded (fun J K => learningStep F oracle K J) ∧
      (seedsFull F oracle I.toTableInstance = false →
        ∃ J, Relation.ReflTransGen (learningStep F oracle) I.toTableInstance J ∧
          nextWeakening F oracle J = none ∧
          CrucialWeakeningSpec.descendant I.toTableInstance J ∧
          CrucialWeakeningSpec.normalized J ∧ J.CompatibleSpec (domainAlgebras f) ∧
          liftingSet F I.toTableInstance ⊆ liftingSet F J ∧
          (∃ b ∈ MembershipQuerySpec.seeds F.space.toPrimeSpace, b ∉ liftingSet F J) ∧
          ∀ k : J.Index,
            liftingSet F (J.replaceByWeakeningsSpec (domainAlgebras f) k) = Set.univ)

/-- Keep precisely the nonnullary occurrences in the scope component of the root. -/
noncomputable def componentPart (I : TableInstance D) (root : V) : TableInstance D := by
  classical
  exact ⟨I.constraints.filter fun T => decide
    (T.scope.Nonempty ∧ ∀ x ∈ T.scope, I.scopeGraphSpec.Reachable root x)⟩

/-- Relabel the component on exactly its used variables. -/
noncomputable abbrev componentSupport [DecidableEq V] (I : TableInstance D) (root : V) :=
  LinkedComponentsSpec.retained (componentPart I root)

noncomputable def scopeComponent [DecidableEq V] (I : TableInstance D) (root : V) :
    TableInstance (fun x : componentSupport I root => D x.val) :=
  LinkedComponentsSpec.normalized (componentPart I root)

def restrictFamily {W : Type v} (F : ParameterFamily A) (parent : W → V) :
    ParameterFamily (fun x => A (parent x)) :=
  ⟨F.space, fun x => F.quotients (parent x),
    ⟨fun b x => F.parametrization b (parent x), fun op a =>
      funext fun x => congrFun (F.parametrization.map_op op a) (parent x)⟩⟩

noncomputable def explicitTables [∀ x, Fintype (D x)] (I : TableInstance D) :
    List (ExplicitTable D) := by
  classical
  exact I.constraints.map fun T => ⟨T.scope, T.rows.toFinset⟩

/-- Linked-component learning uses the single-equation membership procedure. -/
def learnLinked [Fintype V] [∀ x, Fintype (D x)] (F : ParameterFamily A)
    (oracle : CapOracle D) (J : TableInstance D) :
    MembershipQuerySpec.Result F.space.toPrimeSpace :=
  ((MembershipQuerySpec.recoveryProgram F.space.toPrimeSpace).run
    (liftQuery F (oracle J))).1

/-- Nonlinked-component learning reconstructs the quotient image from
queries fixing only the selected scalar coordinates in each value component. -/
noncomputable def learnNonlinked [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] (F : ParameterFamily A)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (oracle : CapOracle D) (J : TableInstance D) :
    Option (List (ProjectedEquation P.space.toPrimeSpace)) :=
  reconstruct fun s b => componentQuery (explicitTables J) (oracle J) (scalarCaps F.quotients P s b)

def nonlinkedCut (F : ParameterFamily A)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (out : Option (List (ProjectedEquation P.space.toPrimeSpace))) : Set F.space.Point :=
  match out with
  | none => ∅
  | some rows => {b | P.coordinateIso (F.parametrization b) ∈ projectedSystemPoints rows}

def linkedCut {P : PrimeSpace} (out : MembershipQuerySpec.Result P) : Set P.Point :=
  match out with
  | none => ∅
  | some row => row.points

open Classical in
/-- The initial seed tests accept on an actual lift and reject a failed
singleton family. Otherwise the round finds a deficient scope component
at a tested parameter and learns its exact lift conditions. -/
noncomputable def learningRoundCorrect.{a, b} : Prop :=
  ∀ {V : Type b} {D : V → Type a} [Fintype V] [LinearOrder V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}
    (I : AmbientTableInstance D),
    letI := I.finiteDomain
    ∀ (f : DomainOperations D m) (F : ParameterFamily (domainAlgebras f))
      (oracle : CapOracle D)
      (componentOracle : ∀ s : Finset V, CapOracle (fun x : s => D x.val)),
      let bound := maxDomain (D := D) fun _ => Finset.univ
      specialWNUFamily f →
      I.toTableInstance.CompatibleSpec (domainAlgebras f) →
      I.toTableInstance.CycleConsistentSpec →
      I.toTableInstance.IrreducibleSpec →
      CrucialWeakeningSpec.normalized I.toTableInstance →
      (∀ k : I.toTableInstance.Index, (I.table k).rows.Nonempty) →
      (∀ x, NonlinearFree (f x)) →
      (∀ x, (F.quotients x).congruence = LeastLinearQuotientSpec.leastLinearCongruence (f x)) →
      (∀ x, Nontrivial (D x) → Nontrivial (F.quotients x).space.Point) →
      (∃ x, Nontrivial (D x)) →
      quotientImage F.quotients I.toTableInstance ⊆ Set.range (fun b => F.parametrization b) →
      (allWeakened I.toTableInstance f).SubdirectSolutionsSpec →
      answersBelow bound oracle →
      (∀ s, answersBelow bound (componentOracle s)) →
      if (MembershipQuerySpec.seeds F.space.toPrimeSpace).any
          (liftQuery F (oracle I.toTableInstance)) then I.toTableInstance.SolvableSpec
      else if IsEmpty F.space.Coordinate then ¬ I.toTableInstance.SolvableSpec
      else
        ∃ J, Relation.ReflTransGen (learningStep F oracle) I.toTableInstance J ∧
          nextWeakening F oracle J = none ∧
          ∃ (root : V) (b : F.space.Point),
            J.UsedSpec root ∧ b ∈ MembershipQuerySpec.seeds F.space.toPrimeSpace ∧
            let s := componentSupport J root
            let C := scopeComponent J root
            let G := restrictFamily F (fun x : s => x.val)
            let g : DomainOperations (fun x : s => D x.val) m := fun x => f x.val
            C.ScopeConnectedSpec ∧ C.CycleConsistentSpec ∧
            CrucialInstanceSpec.supportedIncidenceIrreducible C ∧
            (allWeakened C g).SubdirectSolutionsSpec ∧
            (∀ k : C.Index, liftingSet G (C.replaceByWeakeningsSpec (domainAlgebras g) k) = Set.univ) ∧
            b ∉ liftingSet G C ∧
            let cut :=
              if C.LinkedSpec then linkedCut (learnLinked G (componentOracle s) C)
              else nonlinkedCut G (groupQuotients (fun x => (G.quotients x).space)
                F.space.validArity.1)
                (learnNonlinked G (groupQuotients (fun x => (G.quotients x).space)
                  F.space.validArity.1) (componentOracle s) C)
            cut = liftingSet G C ∧ liftingSet F I.toTableInstance ⊆ cut ∧
            (cut = ∅ ∨ ∃ E : AffineSubset F.space.toPrimeSpace,
              affinePoints E = cut ∧ 0 < codimension E)


section FiniteRound

variable [Fintype V] [LinearOrder V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

open ExplicitCSPTablesSpec (explicitTableDecidableEq)

/-- The recursive decision interface operates on explicit occurrences and cap lists. -/
abbrev ExplicitCapOracle (D : V → Type u) :=
  List (ExplicitTable D) → (∀ x, Finset (D x)) → Bool

def explicitAnswersBelow (bound : ℕ) (oracle : ExplicitCapOracle D) : Prop :=
  ∀ ts U, (∀ x, (U x).Nonempty) → maxDomain U < bound →
    (oracle ts U = true ↔
      ((explicitTableInstance ts).capSpec fun x => (U x : Set (D x))).SolvableSpec)

/-- An enumeration fixes the traversal order of a finite replacement set.
An implementation can sort by its encoded tables. -/
structure TableEnumeration (D : V → Type u) where
  list : Finset (ExplicitTable D) → List (ExplicitTable D)
  nodup : ∀ s, (list s).Nodup
  complete : ∀ s, ∀ T, T ∈ list s ↔ T ∈ s

def replaceExplicit (f : DomainOperations D m) (order : TableEnumeration D)
    (ts : List (ExplicitTable D)) (k : Fin ts.length) : List (ExplicitTable D) :=
  order.list (ExplicitCSPTablesSpec.replaceOne f ts k)

def nextExplicit (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (ts : List (ExplicitTable D)) : Option (List (ExplicitTable D)) :=
  let replace := replaceExplicit f order ts
  ((List.finRange ts.length).find? fun k =>
    !(MembershipQuerySpec.seeds F.space.toPrimeSpace).all (liftQuery F (oracle (replace k)))).map replace

/-- The finite search scans replacement occurrences in the current list order. -/
def explicitWeakening {f : DomainOperations D m} (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D) :
    List (ExplicitTable D) → List (ExplicitTable D) → Prop :=
  fun js ts => nextExplicit f order F oracle ts = some js

abbrev ExplicitTermination.{a, b} : Prop :=
  ∀ {V : Type b} {D : V → Type a} [Fintype V] [LinearOrder V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}
    (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D),
    (∀ x, Nonempty (D x)) → WellFounded (explicitWeakening order F oracle)

def runWeakening {f : DomainOperations D m} (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (termination : WellFounded (explicitWeakening order F oracle))
    (ts : List (ExplicitTable D)) : List (ExplicitTable D) :=
  termination.fix (fun current recur =>
    match h : nextExplicit f order F oracle current with
    | none => current
    | some next => recur next h) ts

def uses (ts : List (ExplicitTable D)) (x : V) : Bool :=
  ts.any fun T => decide (x ∈ T.scope)

def scopeEdge (ts : List (ExplicitTable D)) (x y : V) : Bool :=
  (x != y) && ts.any fun T => decide (x ∈ T.scope ∧ y ∈ T.scope)

def reachedScope (ts : List (ExplicitTable D)) (root : V) : Finset V :=
  LinkedComponentsSpec.reachRounds Finset.univ (scopeEdge ts) root (Fintype.card V)

def inComponent (ts : List (ExplicitTable D)) (root : V) (T : ExplicitTable D) : Bool :=
  decide (T.scope.Nonempty ∧ T.scope ⊆ reachedScope ts root)

def explicitPart (ts : List (ExplicitTable D)) (root : V) : List (ExplicitTable D) :=
  ts.filter (inComponent ts root)

def usedComponent (ts : List (ExplicitTable D)) (root : V) : Finset V :=
  LinkedComponentsSpec.retained (explicitTableInstance (explicitPart ts root))

/-- Relabel one component table using its scope inclusion in the used component. -/
def copyExplicit (T : ExplicitTable D) (s : Finset V) (_h : T.scope ⊆ s) :
    ExplicitTable (fun x : s => D x.val) :=
  let t := T.scope.subtype (· ∈ s)
  ⟨t, T.rows.image fun r i => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩⟩

def relabelExplicit (ts : List (ExplicitTable D)) :
    List (ExplicitTable (fun x : LinkedComponentsSpec.retained (explicitTableInstance ts) => D x.val)) :=
  let I := explicitTableInstance ts
  ts.pmap (fun T h => copyExplicit T (LinkedComponentsSpec.retained I) h) (fun T h x hx => by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h
    let i : I.Index := ⟨k.val, by simpa [I, explicitTableInstance] using k.isLt⟩
    change x ∈ (Finset.univ : Finset I.Index).biUnion fun j => (I.table j).scope
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    have e : (I.table i).scope = ts[k].scope := by
      simp [I, i, explicitTableInstance, TableInstance.table, ExplicitTable.toTable]
    have hk' : ts[k] = T := by simpa [List.get_eq_getElem] using hk
    rw [e, hk']
    exact hx)

def componentRows (ts : List (ExplicitTable D)) (root : V) :
    List (ExplicitTable (fun x : usedComponent ts root => D x.val)) :=
  relabelExplicit (explicitPart ts root)

def linkedTest {W : Type v} {E : W → Type u} [DecidableEq W] [Fintype W]
    [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)] (ts : List (ExplicitTable E)) : Bool :=
  decide (∀ x (a b : E x),
    (⟨x, b⟩ : Σ y, E y) ∈ LinkedComponentsSpec.componentBlocks ts ⟨x, a⟩)

/-- Select the first used root that fails the retained seed query. -/
def findDeficient (F : ParameterFamily A)
    (oracle : ∀ s : Finset V, ExplicitCapOracle (fun x : s => D x.val))
    (ts : List (ExplicitTable D)) (b : F.space.Point) : Option V :=
  (Finset.univ.sort (· ≤ ·)).find? fun root =>
    uses ts root && !liftQuery (restrictFamily F (fun x : usedComponent ts root => x.val))
      (oracle _ (componentRows ts root)) b

/-- The grouped coordinates used to return a nonlinked component's equations. -/
def componentProduct (F : ParameterFamily A) (s : Finset V) :
    ProductPresentation (fun x : s => (F.quotients x.val).space) :=
  groupQuotients (fun x : s => (F.quotients x.val).space) F.space.validArity.1

def recoverNonlinked (F : ParameterFamily A) (s : Finset V)
    (cs : List (ExplicitTable (fun x : s => D x.val)))
    (oracle : (∀ x : s, Finset (D x.val)) → Bool) :
    Option (List (ProjectedEquation (componentProduct F s).space.toPrimeSpace)) :=
  reconstruct (fun p t => componentQuery cs oracle
    (scalarCaps (fun x : s => F.quotients x.val) (componentProduct F s) p t))

inductive RoundResult (F : ParameterFamily A) where
  | accept
  | reject
  | linked (equation : MembershipQuerySpec.RecoveredEquation F.space.toPrimeSpace)
  | nonlinked (s : Finset V)
      (rows : List (ProjectedEquation (componentProduct F s).space.toPrimeSpace))
  | noComponent

def nonlinkedResult (F : ParameterFamily A) (s : Finset V) :
    Option (List (ProjectedEquation (componentProduct F s).space.toPrimeSpace)) → RoundResult F
  | none => .reject
  | some rows => .nonlinked s rows

def runRound (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (componentOracle : ∀ s : Finset V, ExplicitCapOracle (fun x : s => D x.val))
    (termination : WellFounded (explicitWeakening order F oracle))
    (ts : List (ExplicitTable D)) : RoundResult F :=
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  if seeds.any (liftQuery F (oracle ts)) then .accept
  else if Fintype.card F.space.Coordinate = 0 then .reject
  else
    let js := runWeakening order F oracle termination ts
    match seeds.find? (fun b => !liftQuery F (oracle js) b) with
    | none => .noComponent
    | some b =>
      match findDeficient F componentOracle js b with
      | none => .noComponent
      | some root =>
        let s := usedComponent js root
        let cs := componentRows js root
        let G := restrictFamily F (fun x : s => x.val)
        if linkedTest cs then
          match ((MembershipQuerySpec.recoveryProgram F.space.toPrimeSpace).run
            (liftQuery G (componentOracle s cs))).1 with
          | none => .reject
          | some row => .linked row
        else
          nonlinkedResult F s (recoverNonlinked F s cs (componentOracle s cs))

def resultCorrect (F : ParameterFamily A) (I : TableInstance D) : RoundResult F → Prop
  | .accept => I.SolvableSpec
  | .reject => ¬ I.SolvableSpec
  | .linked row =>
    liftingSet F I ⊆ row.points ∧ isAffineOfCodimension row.points 1
  | .nonlinked s rows =>
    let G := restrictFamily F (fun x : s => x.val)
    let cut := nonlinkedCut G (componentProduct F s) (some rows)
    liftingSet F I ⊆ cut ∧
      (cut = ∅ ∨ ∃ E : AffineSubset F.space.toPrimeSpace, affinePoints E = cut ∧ 0 < codimension E)
  | .noComponent => False

def finiteRoundCorrect.{a, b} : Prop :=
  ∀ {V : Type b} {D : V → Type a} [Fintype V] [LinearOrder V]
    [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)] {m : ℕ}
    (ts : List (ExplicitTable D)) (f : DomainOperations D m) (order : TableEnumeration D)
    (F : ParameterFamily (domainAlgebras f)) (oracle : ExplicitCapOracle D)
    (componentOracle : ∀ s : Finset V, ExplicitCapOracle (fun x : s => D x.val))
    (termination : WellFounded (explicitWeakening order F oracle))
    (_hDom : ∀ x, Nonempty (D x)),
    letI : ∀ x, Finite (D x) := fun _ => inferInstance
    let I := explicitTableInstance ts
    let bound := maxDomain (D := D) fun _ => Finset.univ
    specialWNUFamily f →
    I.CompatibleSpec (domainAlgebras f) →
    I.CycleConsistentSpec →
    I.IrreducibleSpec →
    CrucialWeakeningSpec.normalized I →
    (∀ k : I.Index, (I.table k).rows.Nonempty) →
    (∀ x, NonlinearFree (f x)) →
    (∀ x, (F.quotients x).congruence = LeastLinearQuotientSpec.leastLinearCongruence (f x)) →
    (∀ x, Nontrivial (D x) → Nontrivial (F.quotients x).space.Point) →
    (∃ x, Nontrivial (D x)) →
    quotientImage F.quotients I ⊆ Set.range (fun b => F.parametrization b) →
    (allWeakened I f).SubdirectSolutionsSpec →
    explicitAnswersBelow bound oracle →
    (∀ s, explicitAnswersBelow bound (componentOracle s)) →
    resultCorrect F I (runRound f order F oracle componentOracle termination ts)

end FiniteRound

end TopicsUA.CSP.Affine.LearningSpec
