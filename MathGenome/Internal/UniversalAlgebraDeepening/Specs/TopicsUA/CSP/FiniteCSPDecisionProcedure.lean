import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LearnEquationsFromDeficiency
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.PairPropagation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.IrreducibilityQueries
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SafetyOfNonlinearRestrictions
import Mathlib.Data.List.Lex

namespace TopicsUA.CSP.FiniteDecisionSpec

open UniversalAlgebra WalksSpec
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open ExplicitCSPTablesSpec (explicitTableDecidableEq)
open scoped BigOperators

universe u v

variable {A : Type u} {m : ℕ} {w : (Fin m → A) → A}

/-- The finite lookup tables are prepared once for the fixed template. -/
structure FixedData [Fintype A] [DecidableEq A] (w : (Fin m → A) → A) where
  arityBound : ℕ
  validArity : 3 ≤ m
  nonlinear : List (Finset A × ExplicitCSPTablesSpec.Choice A)
  nonlinearExact : ∀ U c, (U, c) ∈ nonlinear ↔ ExplicitCSPTablesSpec.validChoice w U c
  quotient : QuotientDictionary m A
  quotientValid : ∀ (U : Finset A) (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w)
      (U : Set A)) entry, lookupQuotient quotient U = some entry →
        entry.Valid (domainOp w U hU)
  quotientComplete : ∀ (U : Finset A) (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w)
      (U : Set A)), U.Nonempty → OperationIdentitiesSpec.specialWNU (domainOp w U hU) →
      NonlinearFree (domainOp w U hU) → (lookupQuotient quotient U).isSome = true

abbrev Domains {V : Type v} (U : V → Finset A) := fun x => ↥(U x)

/-- A frame keeps actual domain lists, so a coordinate pin never adds a table. -/
structure Frame (w : (Fin m → A) → A) where
  Variable : Type v
  order : LinearOrder Variable
  finite : Fintype Variable
  domains : Variable → Finset A
  closed : ∀ x, IsSubuniverse (OperationIdentitiesSpec.algebra w) (domains x : Set A)
  tables : List (ExplicitTable (Domains domains))

attribute [instance] Frame.order Frame.finite

namespace Frame

abbrev D (S : Frame.{u,v} w) := Domains S.domains

def operations (S : Frame.{u,v} w) : DomainOperations S.D m :=
  fun x => domainOp w (S.domains x) (S.closed x)

def meaning (S : Frame.{u,v} w) : TableInstance S.D := explicitTableInstance S.tables

def totalSize (S : Frame.{u,v} w) : ℕ := ∑ x, (S.domains x).card

def maximumSize (S : Frame.{u,v} w) : ℕ := Finset.univ.sup fun x => (S.domains x).card

variable [Fintype A] [LinearOrder A]

def tableRank (arityBound : ℕ) (S : Frame.{u,v} w) : ℕ :=
  S.tables.foldr (fun T n => max (ExplicitCSPTablesSpec.rank (Fintype.card A) arityBound T) n) 0

def rank (arityBound : ℕ) (S : Frame.{u,v} w) : ℕ × ℕ :=
  (S.maximumSize, S.tableRank arityBound)

def normalize (S : Frame.{u,v} w) : Option (Frame.{u,v} w) :=
  (ExplicitCSPTablesSpec.normalizeInput S.tables).map fun ts => { S with tables := ts }

def baseCase (S : Frame.{u,v} w) : Option Bool :=
  if S.tables.isEmpty then some true
  else if S.maximumSize ≤ 1 then some (S.tables.all fun T => decide T.rows.Nonempty)
  else none

/-- Change the retained variables, with explicit occurrences on their new scopes. -/
def retained {V : Type v} [LinearOrder V] [Fintype V] (S : Frame.{u,v} w)
    (parent : V → S.Variable) (ts : List (ExplicitTable fun x => S.D (parent x))) :
    Frame.{u,v} w :=
  ⟨V, inferInstance, inferInstance, fun x => S.domains (parent x),
    fun x => S.closed (parent x), ts⟩

/-- Store a cap in the original template carrier. -/
def eraseSubtype {U : Finset A} (C : Finset ↥U) : Finset A := C.image Subtype.val

def retypeValue {U : Finset A} {C : Finset ↥U} (a : ↥C) : ↥(eraseSubtype C) :=
  ⟨a.val.val, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩

def cappedTable (S : Frame.{u,v} w) (C : ∀ x, Finset (S.D x))
    (T : ExplicitTable S.D) : ExplicitTable (fun x => ↥(eraseSubtype (C x))) :=
  let R := ExplicitCSPTablesSpec.cap T C
  ⟨R.scope, R.rows.image fun r i => retypeValue (r i)⟩

def operationClosed (U : Finset A) : Prop :=
  ∀ a : Fin m → ↥U, w (fun i => (a i).val) ∈ U

instance (U : Finset A) : Decidable (operationClosed (w := w) U) := by
  unfold operationClosed
  infer_instance

theorem operationClosed.subuniverse {U : Finset A} (h : operationClosed (w := w) U) :
    IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set A) := by
  intro _ a ha
  exact h (fun i => ⟨a i, ha i⟩)

def cap (S : Frame.{u,v} w) (C : ∀ x, Finset (S.D x)) : Option (Frame.{u,v} w) :=
  if h : ∀ x, operationClosed (w := w) (eraseSubtype (C x)) then
    some { S with
      domains := fun x => eraseSubtype (C x)
      closed := fun x => (h x).subuniverse
      tables := S.tables.map (S.cappedTable C) }
  else none

def vars (S : Frame.{u,v} w) : List S.Variable := Finset.univ.sort (· ≤ ·)

def values (S : Frame.{u,v} w) (x : S.Variable) : List (S.D x) :=
  Finset.univ.sort (· ≤ ·)

end Frame

/-- Order finite sets by injective keys so every scan has a deterministic list order. -/
def orderedBy {X Y : Type*} [LinearOrder Y] (key : X → Y) (inj : Function.Injective key)
    (s : Finset X) : List X :=
  letI := LinearOrder.lift' key inj
  s.sort (· ≤ ·)

theorem orderedBy_nodup {X Y : Type*} [LinearOrder Y] (key : X → Y)
    (inj : Function.Injective key) (s : Finset X) : (orderedBy key inj s).Nodup := by
  unfold orderedBy
  exact Finset.sort_nodup _ _

theorem mem_orderedBy {X Y : Type*} [LinearOrder Y] (key : X → Y)
    (inj : Function.Injective key) (s : Finset X) (x : X) :
    x ∈ orderedBy key inj s ↔ x ∈ s := by
  unfold orderedBy
  exact Finset.mem_sort _

section OrderedTables

variable [LinearOrder A] {V : Type v} [LinearOrder V] {U : V → Finset A}

def rowKey {s : Finset V} (r : ScopeTuple (Domains U) s) : List A :=
  ((Finset.univ : Finset s).sort (· ≤ ·)).map fun i => (r i).val

theorem rowKey_injective (s : Finset V) :
    Function.Injective (rowKey (U := U) (s := s)) := by
  intro r q h
  funext i
  apply Subtype.ext
  exact (List.map_inj_left.mp h) i ((Finset.mem_sort _).mpr (Finset.mem_univ i))

def tableKey (T : ExplicitTable (Domains U)) : List V ×ₗ List (List A) :=
  toLex (T.scope.sort (· ≤ ·), (T.rows.image rowKey).sort (· ≤ ·))

theorem tableKey_injective : Function.Injective (tableKey (U := U)) := by
  rintro ⟨s, R⟩ ⟨t, T⟩ h
  have hs : s = t := by
    have h' := congrArg (fun z => (ofLex z).1.toFinset) h
    simpa [tableKey] using h'
  subst t
  have ht : R.image rowKey = T.image rowKey := by
    have h' := congrArg (fun z => (ofLex z).2.toFinset) h
    simpa [tableKey] using h'
  congr 1
  ext r
  have hr : ∀ W : Finset (ScopeTuple (Domains U) s), rowKey r ∈ W.image rowKey ↔ r ∈ W := by
    intro W
    simp [Finset.mem_image, (rowKey_injective s).eq_iff]
  rw [← hr R, ← hr T, ht]

def occurrenceOrder [Fintype V] : LearningSpec.TableEnumeration (Domains U) :=
  ⟨orderedBy tableKey tableKey_injective, orderedBy_nodup _ _, mem_orderedBy _ _⟩

end OrderedTables

section Pins

variable [Fintype A] [LinearOrder A]
open IrreducibilityQueriesSpec (Label Run Query FailedPin preparePin starts)

def orderedSeeds (S : Frame.{u,v} w) (d : ℕ) : List (Run S.D d) :=
  S.vars.flatMap fun x =>
    (orderedBy (fun g : Label d (S.D x) => (S.values x).map g)
      (by
        intro g h he
        funext a
        exact List.map_inj_left.mp he a ((Finset.mem_sort _).mpr (Finset.mem_univ a)))
      (IrreducibilityQueriesSpec.maximalSeeds (d := d) (S.operations x))).map
      fun g => ⟨x, g⟩

def orderedPins (S : Frame.{u,v} w) (d : ℕ) : List (IrreducibilityQueriesSpec.Pin S.D d) :=
  (orderedSeeds S d).flatMap fun seed =>
    S.vars.flatMap fun x => (S.values x).map fun a => (seed, ⟨x, a⟩)

def Query.same (S : Frame.{u,v} w) (q r : Query S.D) : Bool :=
  if h : q.retained = r.retained then
    decide (h ▸ q.tables = r.tables) && decide (h ▸ q.caps = r.caps)
  else false

abbrev PinCache (S : Frame.{u,v} w) := List (Query S.D × Bool)

def cachedReply (S : Frame.{u,v} w) (oracle : Query S.D → Bool) (q : Query S.D)
    (seen : PinCache S) : Bool × PinCache S :=
  match seen.find? (fun e => Query.same S e.1 q) with
  | some e => (e.2, seen)
  | none =>
    let b := q.reply oracle
    (b, (q, b) :: seen)

def firstFailed (S : Frame.{u,v} w) (d : ℕ) (oracle : Query S.D → Bool) :
    List (IrreducibilityQueriesSpec.Pin S.D d) → PinCache S →
      Option (FailedPin S.D d × PinCache S)
  | [], _ => none
  | p :: ps, seen =>
    match preparePin S.vars S.tables p with
    | none => firstFailed S d oracle ps seen
    | some rec =>
      let (b, seen') := cachedReply S oracle (rec.repin rec.value) seen
      if b then firstFailed S d oracle ps seen' else some (rec, seen')

def completePin (S : Frame.{u,v} w) {d : ℕ} (rec : FailedPin S.D d)
    (oracle : Query S.D → Bool) (seen : PinCache S) : Finset (S.D rec.tested.val) :=
  ((S.values rec.tested.val).foldl (fun (allowed, cache) a =>
    let (success, cache') := cachedReply S oracle (rec.repin a) cache
    (if success then insert a allowed else allowed, cache')) (∅, seen)).1

/-- The tests precede the formation of restricted domains and induced tables. -/
def capAt (S : Frame.{u,v} w) (x : S.Variable) (C : Finset (S.D x)) :
    Option (Frame.{u,v} w) :=
  if C.Nonempty ∧ C ⊂ Finset.univ then
    S.cap fun y => if e : x = y then e ▸ C else Finset.univ
  else none

def pinAt (S : Frame.{u,v} w) (x : S.Variable) (a : S.D x) :
    Option (Frame.{u,v} w) :=
  S.cap fun y => if e : x = y then {e ▸ a} else Finset.univ

def queryFrame (S : Frame.{u,v} w) (q : Query S.D) : Option (Frame.{u,v} w) :=
  (S.retained (fun x : q.retained => x.val) q.tables).cap q.caps

def componentRoots (S : Frame.{u,v} w) : List S.Variable :=
  S.vars.filter fun root => LearningSpec.uses S.tables root &&
    ((LearningSpec.reachedScope S.tables root).sort (· ≤ ·)).head? == some root

def testComponent (S : Frame.{u,v} w) (root : S.Variable) : Frame.{u,v} w :=
  let U := LearningSpec.reachedScope S.tables root
  -- ZA03 keeps every projected occurrence. The V208 comparison discards
  -- the resulting full nullaries when interpreting its certificate.
  S.retained (fun x : U => x.val) (S.tables.map (IrreducibilityQueriesSpec.projectTable U))

def irreducibilityTest (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool) :
    Option (Option (Frame.{u,v} w)) :=
  (componentRoots S).findSome? fun root =>
      let C := testComponent S root
      let oracle := fun q => ((queryFrame C q).map call).getD false
      match firstFailed C (Fintype.card A) oracle (orderedPins C (Fintype.card A)) [] with
      | none => none
      | some (rec, seen) =>
        let allowed := completePin C rec oracle seen
        some (capAt S rec.tested.val.val allowed)

def allWeakened (S : Frame.{u,v} w) : Frame.{u,v} w :=
  { S with tables := ((occurrenceOrder (U := S.domains)).list
      (ExplicitCSPTablesSpec.replaceAll S.operations S.tables)) }

def subdirectTest (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool) :
    Option (Option (Frame.{u,v} w)) :=
  let J := allWeakened S
  S.vars.findSome? fun x =>
    let allowed := Finset.univ.filter fun a => ((pinAt J x a).map call).getD false
    if allowed = Finset.univ then none else some (capAt S x allowed)

end Pins

section Procedure

variable [Fintype A] [LinearOrder A]

open LearningSpec (ExplicitTermination ExplicitCapOracle RoundResult)
open MembershipQuerySpec (RecoveredEquation)

def FixedData.lookupChoice (data : FixedData w) (U : Finset A)
    (pc : Bool) : Option (ExplicitCSPTablesSpec.Choice A) :=
  (data.nonlinear.find? fun entry => (entry.1 == U) &&
    (match entry.2 with | .pc _ _ => pc | _ => !pc)).map Prod.snd

def nonlinearPin (data : FixedData w) (S : Frame.{u,v} w) (pc : Bool) :
    Option (Σ x : S.Variable, Finset (S.D x)) :=
  S.vars.findSome? fun x =>
    (data.lookupChoice (S.domains x) pc).map fun c =>
      let C := match c with | .ba C | .center C | .pc _ C => C
      ⟨x, Finset.univ.filter fun a => a.val ∈ C⟩

def getQuotients (data : FixedData w) (S : Frame.{u,v} w) :
    Option (∀ x, LinearQuotient (domainAlgebras S.operations x)) :=
  if h : ∀ x, (lookupQuotient data.quotient (S.domains x)).isSome = true then
    some fun x =>
      let l := lookupQuotient data.quotient (S.domains x)
      let Q := l.get (h x)
      Q.toLinearQuotient (S.operations x)
        (data.quotientValid (S.domains x) (S.closed x) Q (Option.some_get (h x)).symm)
  else none

/-- The nonconstant-row check also handles equations after affine pullback. -/
def makeEquation (P : PrimeSpace) (p : P.primes)
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (b : P.Scalar p) : Equation P :=
  match h : findPivot P Finset.univ p g with
  | none => if b = 0 then .identity else .contradiction
  | some i => .linear p g (by
      have hc := List.find?_some h
      intro he
      have hz : g (Pi.single i 1) = 0 := DFunLike.congr_fun he _
      simp [hz] at hc) b

def learnedRow {P : PrimeSpace} (e : RecoveredEquation P) : Equation P :=
  let g := rowFunctional e.prime e.coefficient
  makeEquation P e.prime g (1 + g e.anchor)

/-- Pull a row back along the given affine homomorphism. Its constant is
evaluated at zero and each coefficient is a single finite difference. -/
def pullRow {P Q : PrimeLinearSpace m} (φ : Hom P.algebraSpec Q.algebraSpec)
    (row : Equation Q.toPrimeSpace) : Equation P.toPrimeSpace :=
  match row with
  | .identity => .identity
  | .contradiction => .contradiction
  | .linear p g _ b =>
    let rhs := b - g (φ 0 p)
    if h : p.val ∈ P.primes then
      let q : P.primes := ⟨p.val, h⟩
      let coeff : P.Block q := fun i => g (φ (unit P.toPrimeSpace ⟨q, i⟩) p) - g (φ 0 p)
      makeEquation P.toPrimeSpace q (rowFunctional q coeff) rhs
    else if rhs = 0 then .identity else .contradiction

def refineFamily {V : Type v} {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (rows : List (Equation F.space.toPrimeSpace)) :
    Option (ParameterFamily B) :=
  (eliminate F.space.toPrimeSpace rows).map fun C =>
    ⟨selectLinear F.space C.free, F.quotients,
      F.parametrization.comp (chartHom F.space C)⟩

def familyDimension {V : Type v} {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) : ℕ := Fintype.card F.space.Coordinate

def affineRefinement {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) : RoundResult F → Option (ParameterFamily B)
  | .linked e => refineFamily F [learnedRow e]
  | .nonlinked s rows =>
    let G := LearningSpec.restrictFamily F (fun x : s => x.val)
    let P := groupQuotients (fun x => (G.quotients x).space) F.space.validArity.1
    let hom := P.coordinateIso.toHom.comp G.parametrization
    refineFamily F (rows.map fun e => pullRow hom (embedLearnedEquation e))
  | _ => none

/-- The affine inner loop terminates by the number of free scalar coordinates. -/
def affineLoop (terminate : ExplicitTermination.{u,v}) (S : Frame.{u,v} w)
    (hDom : ∀ x, Nonempty (S.D x)) (call : Frame.{u,v} w → Bool)
    (F : ParameterFamily (domainAlgebras S.operations)) : Bool :=
  let order := occurrenceOrder (U := S.domains)
  let oracle : ExplicitCapOracle S.D := fun ts C =>
    ((({S with tables := ts} : Frame.{u,v} w).cap C).map call).getD false
  let componentOracle : ∀ s : Finset S.Variable, ExplicitCapOracle (fun x : s => S.D x.val) :=
    fun s ts C => (((S.retained (fun x : s => x.val) ts).cap C).map call).getD false
  (measure familyDimension).wf.fix (fun current next =>
    let out := LearningSpec.runRound S.operations order current oracle componentOracle
      (terminate S.operations order current oracle hDom) S.tables
    match out with
    | .accept => true
    | .reject | .noComponent => false
    | .linked _ | .nonlinked _ _ =>
      match affineRefinement current out with
      | none => false
      | some smaller =>
        if h : familyDimension smaller < familyDimension current then next smaller h else false) F

def affineStage (terminate : ExplicitTermination.{u,v}) (data : FixedData w)
    (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool) : Bool :=
  if h : ∀ x, (S.domains x).Nonempty then
    let hDom : ∀ x, Nonempty (S.D x) := fun x => ⟨⟨(h x).choose, (h x).choose_spec⟩⟩
    match getQuotients data S with
    | none => false
    | some Q =>
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      match eliminate P.space.toPrimeSpace (initialRows Q P S.tables) with
      | none => false
      | some C => affineLoop terminate S hDom call (chartFamily Q P C)
  else false

inductive Action (w : (Fin m → A) → A) where
  | answer (result : Bool)
  | restart (next : Frame.{u,v} w)

def restart (candidate : Option (Frame.{u,v} w)) : Action.{u,v} w :=
  match candidate with
  | none => .answer false
  | some S => .restart S

/-- One pass through the tests on the current normalized domains.
The recursive oracle parameter is arbitrary. -/
def stage (terminate : ExplicitTermination.{u,v}) (data : FixedData w)
    (S : Frame.{u,v} w) (call : Frame.{u,v} w → Bool) : Action.{u,v} w :=
  match S.baseCase with
  | some b => .answer b
  | none =>
    match PairPropagation.Recipe.test S.tables with
    | .reject => .answer false
    | .restrict allowed =>
      restart (S.cap fun x => Finset.univ.filter fun a => (⟨x,a⟩ : PairPropagation.Value S.D) ∈ allowed)
    | .certify =>
      match irreducibilityTest S call with
      | some out => restart out
      | none =>
        match subdirectTest S call with
        | some out => restart out
        | none =>
          match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
          | some ⟨x, C⟩ => restart (capAt S x C)
          | none => .answer (affineStage terminate data S call)

def RankLess (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def RankLE (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance (a b : ℕ × ℕ) : Decidable (RankLess a b) := by unfold RankLess; infer_instance
instance (a b : ℕ × ℕ) : Decidable (RankLE a b) := by unfold RankLE; infer_instance

theorem rankLess_iff (a b : ℕ × ℕ) : RankLess a b ↔ Prod.Lex (· < ·) (· < ·) a b := by
  rcases a with ⟨a, c⟩
  rcases b with ⟨b, d⟩
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact Prod.Lex.left _ _ h
    · exact Prod.Lex.right _ h
  · intro h
    cases h with
    | left _ _ hlt => exact Or.inl hlt
    | right _ hlt => exact Or.inr ⟨rfl, hlt⟩

theorem rankLess_wf : WellFounded RankLess :=
  ((Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf).mono fun a b h => (rankLess_iff a b).mp h

def Edge (data : FixedData w) (T S : Frame.{u,v} w) : Prop :=
  RankLess (T.rank data.arityBound) (S.rank data.arityBound)

instance (data : FixedData w) (T S : Frame.{u,v} w) : Decidable (Edge data T S) :=
  inferInstanceAs (Decidable (RankLess (T.rank data.arityBound) (S.rank data.arityBound)))

theorem edge_wf (data : FixedData w) : WellFounded (Edge.{u,v} data) :=
  InvImage.wf (Frame.rank data.arityBound) rankLess_wf

/-- The entry rank is fixed throughout restarts in one invocation. Empty and
singleton query frames are decided locally before any recursive edge. -/
def callBelow (data : FixedData w) (entry : Frame.{u,v} w)
    (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool) (query : Frame.{u,v} w) : Bool :=
  match query.normalize with
  | none => false
  | some T =>
    match T.baseCase with
    | some b => b
    | none =>
      if h : Edge data T entry then recur T h else false

def invocation (terminate : ExplicitTermination.{u,v}) (data : FixedData w)
    (entry : Frame.{u,v} w) (recur : (T : Frame.{u,v} w) → Edge data T entry → Bool) : Bool :=
  (measure Frame.totalSize).wf.fix (fun current again =>
    match stage terminate data current (callBelow data entry recur) with
    | .answer b => b
    | .restart raw =>
      match raw.normalize with
      | none => false
      | some next =>
        if h : next.totalSize < current.totalSize then
          if RankLE (next.rank data.arityBound) (current.rank data.arityBound) then
            again next h
          else false
        else false) entry

def decideWith (terminate : ExplicitTermination.{u,v}) (data : FixedData w)
    (input : Frame.{u,v} w) : Bool :=
  match input.normalize with
  | none => false
  | some S => (edge_wf data).fix (invocation terminate data) S

/-- The input compiler already identifies repeated variables in each scope. -/
def templateFrame {L : Signature} (B : Template L) [Fintype B.Carrier] [LinearOrder B.Carrier]
    {n : ℕ} {w : (Fin n → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B) (I : Instance L) :
    Frame.{_,0} w :=
  ⟨Fin I.numVars, inferInstance, inferInstance, fun _ => Finset.univ,
    fun _ _ _ _ => Finset.mem_univ _,
    I.constraints.map fun c =>
      ExplicitCSPTablesSpec.cap (ExplicitCSPTablesSpec.occurrence B rel c) (fun _ => Finset.univ)⟩

end Procedure

end TopicsUA.CSP.FiniteDecisionSpec

namespace TopicsUA.CSP.FiniteDecisionSpec

open UniversalAlgebra WalksSpec
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open ExplicitCSPTablesSpec (explicitTableDecidableEq)
open scoped BigOperators

universe u v
variable {A : Type u} {m : ℕ} {w : (Fin m → A) → A}
variable [Fintype A] [LinearOrder A]

def arityBounded (k : ℕ) (S : Frame.{u,v} w) : Prop :=
  ∀ T ∈ S.tables, T.scope.card ≤ k

def subdirectTables (S : Frame.{u,v} w) : Prop :=
  ∀ T ∈ S.tables, T.toTable.SubdirectSpec

/-- An accepted restart strictly reduces the total size of the lists. Its
normalization preserves the bounds and does not increase either rank component. -/
def RestrictionSchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (k : ℕ) (S : Frame.{a,b} w) (C : ∀ x, Finset (S.D x)) (raw T : Frame.{a,b} w),
    arityBounded k S → S.cap C = some raw → raw.normalize = some T →
    arityBounded k T ∧ T.maximumSize ≤ S.maximumSize ∧ T.tableRank k ≤ S.tableRank k ∧
    ((∃ x, C x ⊂ Finset.univ) → T.totalSize < S.totalSize)

/-- All recursive pins used for the simultaneous weakening test have smaller
entry rank as soon as normalization leaves a nontrivial query. -/
def SimultaneousWeakeningSchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (data : FixedData w) (S : Frame.{a,b} w), arityBounded data.arityBound S →
    subdirectTables S → ∀ x (c : S.D x) (raw T : Frame.{a,b} w),
    pinAt (allWeakened S) x c = some raw → raw.normalize = some T →
    T.baseCase = none → Edge data T S

/-- The projected/capped query used for any value of a reached variable has
smaller maximum domain size. This includes all repins of a failed record. -/
def ProjectionSchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (S : Frame.{a,b} w) (root : S.Variable) (r : ℕ),
    let C := testComponent S root
    let d := Fintype.card A
    IrreducibilityQueriesSpec.ParentConditions C.vars C.tables C.operations d r →
    ∀ (p : IrreducibilityQueriesSpec.Pin C.D d) (rec : IrreducibilityQueriesSpec.FailedPin C.D d),
    p ∈ orderedPins C d → IrreducibilityQueriesSpec.preparePin C.vars C.tables p = some rec →
    ∀ (c : C.D rec.tested.val) (raw T : Frame.{a,b} w),
      queryFrame C (rec.repin c) = some raw → raw.normalize = some T →
      T.maximumSize < S.maximumSize

/-- A full-fibre membership query, even on a component with only singleton
domains, decreases the maximum domain size of its parent affine stage. -/
def FibreSchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (S : Frame.{a,b} w) (s : Finset S.Variable)
    (F : ParameterFamily (domainAlgebras S.operations)),
    1 < S.maximumSize →
    (∀ x, Nontrivial (S.D x) → Nontrivial (F.quotients x).space.Point) →
    ∀ (ts : List (ExplicitTable fun x : s => S.D x.val)) (b : F.space.Point)
      (raw T : Frame.{a,b} w),
    let C := S.retained (fun x : s => x.val) ts
    let G := LearningSpec.restrictFamily F (fun x : s => x.val)
    C.cap (fibers G b) = some raw → raw.normalize = some T →
    T.maximumSize < S.maximumSize

/-- An affine query fixing only selected quotient scalars runs separately
in the value components of a connected nonlinked scope component. -/
def ValueComponentSchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (S : Frame.{a,b} w) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun x : s => S.D x.val)),
    let C := S.retained (fun x : s => x.val) ts
    C.meaning.CycleConsistentSpec → C.meaning.ScopeConnectedSpec → ¬ C.meaning.LinkedSpec →
    ∀ (U : ∀ x, Finset (C.D x)) (root : Σ x, C.D x) (raw T : Frame.{a,b} w),
      C.cap (componentCaps C.tables U root) = some raw → raw.normalize = some T →
        T.maximumSize < S.maximumSize

def weight (d k : ℕ) {V : Type v} [LinearOrder V] {U : V → Finset A}
    (ts : List (ExplicitTable (Domains U))) : ℕ :=
  ∑ T ∈ ts.toFinset, (2 ^ (d ^ k) + 1) ^ ExplicitCSPTablesSpec.rank d k T

/-- The weighted table count decreases regardless of the replies to learning
queries. Here the tables, as in the weakening loop, are subdirect and deduplicated. -/
def WeakeningSchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (k : ℕ) (S : Frame.{a,b} w), 0 < Fintype.card A →
    arityBounded k S → subdirectTables S → S.tables.Nodup →
    ∀ (F : ParameterFamily (domainAlgebras S.operations))
      (oracle : LearningSpec.ExplicitCapOracle S.D) ts,
      LearningSpec.explicitWeakening (occurrenceOrder (U := S.domains)) F oracle ts S.tables →
      weight (Fintype.card A) k ts < weight (Fintype.card A) k S.tables

def refinementCut {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) : LearningSpec.RoundResult F → Set F.space.Point
  | .linked e => e.points
  | .nonlinked s rows =>
    let G := LearningSpec.restrictFamily F (fun x : s => x.val)
    let P := groupQuotients (fun x => (G.quotients x).space) F.space.validArity.1
    LearningSpec.nonlinkedCut G P (some rows)
  | _ => ∅

def AffineSchedule.{a,b} : Prop :=
  ∀ {V : Type b} [Fintype V] [LinearOrder V] {D : V → Type a} {m}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (out : LearningSpec.RoundResult F),
    (match out with | .linked _ | .nonlinked _ _ => True | _ => False) →
    refinementCut F out ≠ Set.univ →
    match affineRefinement F out with
    | none => refinementCut F out = ∅
    | some G => ∃ C : Chart F.space.toPrimeSpace,
        G = ⟨selectLinear F.space C.free, F.quotients, F.parametrization.comp (chartHom F.space C)⟩ ∧
        Set.range C.point = refinementCut F out ∧ familyDimension G < familyDimension F

def SupportedCertificate.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (S : Frame.{a,b} w), (∀ x, Nonempty (S.D x)) →
    (∀ T ∈ S.tables, T.rows.Nonempty) → S.meaning.IrreducibleSpec →
    CrucialInstanceSpec.supportedIncidenceIrreducible S.meaning

/-- Strict descent composes with any sequence of domain restarts in the same
invocation. The outer bound is the rank after normalization at entry. -/
def EntrySchedule.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (data : FixedData w) (entry current query : Frame.{a,b} w),
    RankLE (current.rank data.arityBound) (entry.rank data.arityBound) →
    Edge data query current → Edge data query entry

/-- The program is total for any input. These equations expose its entry
normalization and tie it to the concrete local schedule for correctness and
cost accounting. The caller supplies only fixed template data. -/
def DecisionProgram.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m} {w : (Fin m → A) → A}
    (data : FixedData w),
    ∃ solve : Frame.{a,b} w → Bool,
      (∀ h : LearningSpec.ExplicitTermination.{a,b}, solve = decideWith h data) ∧
      (∀ S, S.normalize = none → solve S = false) ∧
      (∀ S T, S.normalize = some T → ∀ b, T.baseCase = some b → solve S = b)

end TopicsUA.CSP.FiniteDecisionSpec
