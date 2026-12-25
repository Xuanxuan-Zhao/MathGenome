import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_02_Criterion

namespace Specs.JointGeometry.GEO02.ModuleBuchberger

open ModuleDefs ModuleDivision StandardTerms

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ} {o : TermOrder n r}

/-- The current ordered list and the queue of unprocessed ordered pairs. -/
structure State (k : Type*) [Field k] {n r : ℕ} (o : TermOrder n r) where
  size : ℕ
  basis : Fin size → FreeModule k n r
  nonzero : ∀ i, basis i ≠ 0
  monic : ∀ i, leadingCoefficient o (basis i) (nonzero i) = 1
  pending : Finset (Fin size × Fin size)

namespace State

def start {s : ℕ} (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1) :
    State k o :=
  ⟨s, G, hG, hm, Finset.univ⟩

def head (B : State k o) := heads o B.basis B.nonzero

def headSpan (B : State k o) : Submodule (Polynomial k n) (FreeModule k n r) :=
  generated (fun i => termVector (B.head i))

def pop (B : State k o) (i j : Fin B.size) : State k o :=
  {B with pending := B.pending.erase (i, j)}

theorem snoc_monic (B : State k o) (v : FreeModule k n r) (hv : isMonic o v) :
    ∀ i, isMonic o (Fin.snoc (α := fun _ => FreeModule k n r) B.basis v i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hv
  · simpa using (show isMonic o (B.basis j) from ⟨B.nonzero j, B.monic j⟩)

/-- Remove the processed pair and enqueue both orientations of every new pair. -/
def insert (B : State k o) (i j : Fin B.size) (v : FreeModule k n r)
    (hv : isMonic o v) : State k o :=
  ⟨B.size + 1, Fin.snoc (α := fun _ => FreeModule k n r) B.basis v, fun l => (B.snoc_monic v hv l).1,
    fun l => (B.snoc_monic v hv l).2,
    ((B.pending.erase (i, j)).image (fun p => (p.1.castSucc, p.2.castSucc))) ∪
      (Finset.univ.filter (fun p => p.1 = Fin.last B.size ∨ p.2 = Fin.last B.size))⟩

def critical (B : State k o) (i j : Fin B.size) (h : (B.head i).2 = (B.head j).2) :
    FreeModule k n r :=
  sVector o (B.basis i) (B.basis j) (B.nonzero i) (B.nonzero j) h

def normalized (v : FreeModule k n r) (hv : v ≠ 0) : FreeModule k n r :=
  (leadingCoefficient o v hv)⁻¹ • v

/-- Each pair already removed has a strict representation in the current list. -/
def Resolved (B : State k o) : Prop :=
  ∀ i j, (i, j) ∉ B.pending → ∀ h : (B.head i).2 = (B.head j).2,
    BoundedRepresentation o B.basis B.nonzero (B.critical i j h) (pairLCM B.head i j)

def Homogeneous (B : State k o) (shifts : Fin r → ℤ) : Prop :=
  ∀ i, ∃ d, isHomogeneous shifts d (B.basis i)

/-- A transition may use any legitimate sequence of division choices. -/
inductive Step : State k o → State k o → Prop
  | skip (B : State k o) (i j : Fin B.size) (hp : (i, j) ∈ B.pending)
      (h : (B.head i).2 ≠ (B.head j).2) : Step B (B.pop i j)
  | zero (B : State k o) (i j : Fin B.size) (hp : (i, j) ∈ B.pending)
      (h : (B.head i).2 = (B.head j).2) (es : List (Entry k n r B.size))
      (hrun : Runs o B.basis B.nonzero (B.critical i j h) es)
      (hz : remainder es = 0) : Step B (B.pop i j)
  | add (B : State k o) (i j : Fin B.size) (hp : (i, j) ∈ B.pending)
      (h : (B.head i).2 = (B.head j).2) (es : List (Entry k n r B.size))
      (hrun : Runs o B.basis B.nonzero (B.critical i j h) es)
      (hn : remainder es ≠ 0) (hm : isMonic o (normalized (o := o) (remainder es) hn)) :
      Step B (B.insert i j _ hm)

end State

/-- The same queue with finite polynomial codes as its stored generators. -/
structure CodedState (E : _root_.JointGeometry.EffectiveField k)
    (storage : _root_.JointGeometry.StorageOrder n) (o : TermOrder n r) where
  size : ℕ
  basis : Fin size → CodedVector E.toEffectiveRing storage r
  nonzero : ∀ i, (basis i).denote ≠ 0
  monic : ∀ i, leadingCoefficient o (basis i).denote (nonzero i) = 1
  pending : Finset (Fin size × Fin size)

def CodedState.denote {E : _root_.JointGeometry.EffectiveField k}
    {storage : _root_.JointGeometry.StorageOrder n} (B : CodedState E storage o) :
    State k o :=
  ⟨B.size, fun i => (B.basis i).denote, B.nonzero, B.monic, B.pending⟩

universe u

def normalizationType : Prop :=
  ∀ {k : Type u} [Field k] {n r : ℕ} (o : TermOrder n r)
    (v : FreeModule k n r) (hv : v ≠ 0), isMonic o (State.normalized (o := o) v hv)

def stepCorrectType : Prop :=
  ∀ {k : Type u} [Field k] {n r : ℕ} {o : TermOrder n r} {B C : State k o},
    State.Step B C →
    generated C.basis = generated B.basis ∧
    (B.headSpan < C.headSpan ∨ (B.headSpan = C.headSpan ∧ C.pending.card < B.pending.card)) ∧
    (B.Resolved → C.Resolved) ∧
    ∀ shifts, B.Homogeneous shifts → C.Homogeneous shifts

def terminationType : Prop :=
  ∀ {k : Type u} [Field k] {n r : ℕ} (o : TermOrder n r),
    WellFounded (fun C B : State k o => State.Step B C)

def completionType : Prop :=
  ∀ {k : Type u} [Field k] {n r s : ℕ} (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0)
    (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1),
    ∃ B : State k o, Relation.ReflTransGen State.Step (State.start G hG hm) B ∧
      B.pending = ∅ ∧ isGroebnerBasis o B.basis (generated G) ∧
      (∀ i, ∃ q : Fin s → Polynomial k n, B.basis i = ∑ j, q j • G j) ∧
      (∀ j, ∃ q : Fin B.size → Polynomial k n, G j = ∑ i, q i • B.basis i) ∧
      SamePositionPairs o B.basis B.nonzero (BoundedRepresentation o B.basis B.nonzero) ∧
      SamePositionPairs o B.basis B.nonzero (fun f _ =>
        ∃ es : List (Entry k n r B.size), Runs o B.basis B.nonzero f es ∧ remainder es = 0) ∧
      ∀ shifts, (∀ i, ∃ d, isHomogeneous shifts d (G i)) → B.Homogeneous shifts

def criterionType : Prop := divisionCriterionType.{u}

def codedCompletionType : Prop :=
  ∀ {k : Type u} [Field k] {n r s : ℕ}
    (E : _root_.JointGeometry.EffectiveField k) (storage : _root_.JointGeometry.StorageOrder n)
    (o : TermOrder n r) (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1),
    ∃ B : CodedState E storage o,
      Relation.ReflTransGen State.Step (State.start (fun i => (G i).denote) hG hm) B.denote ∧
      B.pending = ∅ ∧ isGroebnerBasis o B.denote.basis (generated (fun i => (G i).denote))

/-- A coefficient row expresses one vector in an ordered list of generators. -/
def evaluateRow (G : Fin s → FreeModule k n r) (q : FreeModule k n s) :
    FreeModule k n r :=
  ∑ i, q i • G i

/-- A final pair either has different head positions or carries a checked zero division. -/
inductive FinalPairDivision {E : _root_.JointGeometry.EffectiveField k}
    {storage : _root_.JointGeometry.StorageOrder n}
    (B : CodedState E storage o) (i j : Fin B.size) where
  | differentPosition (h : (B.denote.head i).2 ≠ (B.denote.head j).2)
  | zeroDivision (h : (B.denote.head i).2 = (B.denote.head j).2)
      (es : List (CodedEntry n r B.size))
      (valid : ∀ e ∈ es, e.Valid E.toScalarCoding)
      (runs : Runs o B.denote.basis B.denote.nonzero (B.denote.critical i j h)
        (es.map (CodedEntry.denote E.toScalarCoding)))
      (zero : remainder (es.map (CodedEntry.denote E.toScalarCoding)) = 0)

/-- Finite sparse coefficient rows in both directions and final division records. -/
structure CodedCertificate {s : ℕ} {E : _root_.JointGeometry.EffectiveField k}
    {storage : _root_.JointGeometry.StorageOrder n}
    (G : Fin s → CodedVector E.toEffectiveRing storage r) (B : CodedState E storage o) where
  outputInInput : Fin B.size → CodedVector E.toEffectiveRing storage s
  inputInOutput : Fin s → CodedVector E.toEffectiveRing storage B.size
  outputIdentity : ∀ i, evaluateRow (fun j => (G j).denote) (outputInInput i).denote =
    (B.basis i).denote
  inputIdentity : ∀ j, evaluateRow B.denote.basis (inputInOutput j).denote = (G j).denote
  divisions : ∀ i j, FinalPairDivision B i j

/-- Completion returns the basis and the certificate as data. -/
structure CertifiedCompletion {s : ℕ} {E : _root_.JointGeometry.EffectiveField k}
    {storage : _root_.JointGeometry.StorageOrder n}
    (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1) where
  state : CodedState E storage o
  certificate : CodedCertificate G state
  trace : Relation.ReflTransGen State.Step (State.start (fun i => (G i).denote) hG hm) state.denote
  finished : state.pending = ∅
  groebner : isGroebnerBasis o state.denote.basis (generated (fun i => (G i).denote))
  homogeneous : ∀ shifts, (∀ i, ∃ d, isHomogeneous shifts d (G i).denote) →
    state.denote.Homogeneous shifts

def certifiedCompletionType :=
  ∀ {k : Type u} [Field k] {n r s : ℕ}
    (E : _root_.JointGeometry.EffectiveField k) (storage : _root_.JointGeometry.StorageOrder n)
    (o : TermOrder n r) (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1),
    CertifiedCompletion G hG hm

end

end Specs.JointGeometry.GEO02.ModuleBuchberger
