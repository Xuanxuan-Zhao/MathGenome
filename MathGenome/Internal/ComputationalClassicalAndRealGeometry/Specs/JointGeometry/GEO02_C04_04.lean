import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_04_Step
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ResolutionDefs

namespace Specs.JointGeometry.GEO02.GradedResolution

open ModuleDefs ModuleDivision StandardTerms Schreyer ResolutionDefs ResolutionStep


variable {k : Type*} [Field k] {n r s : ℕ}

/-- A matrix whose columns are the listed vectors. -/
def columns (G : Fin s → FreeModule k n r) :
    Matrix (Fin r) (Fin s) (Polynomial k n) :=
  fun i j => G j i

open ModuleBuchberger

variable {E : _root_.JointGeometry.EffectiveField k} {storage : _root_.JointGeometry.StorageOrder n}
  {o : TermOrder n r}

/-- A retained ordered sublist, with witnesses that all old heads remain covered. -/
structure Pruning (B : CodedState E storage o) (key : Term n r → ℕ) where
  size : ℕ
  index : Fin size ↪ Fin B.size
  head : Fin size → Term n r
  head_correct : ∀ j, head j = B.denote.head (index j)
  cover : ∀ i, ∃ j, divides (B.denote.head (index j)) (B.denote.head i)
  incomparable : IncomparableHeads (fun j => B.denote.head (index j))
  ordered : Monotone (fun j => key (B.denote.head (index j)))

def Pruning.state {B : CodedState E storage o} {key} (P : Pruning B key) :
    CodedState E storage o :=
  ⟨P.size, B.basis ∘ P.index, fun i => B.nonzero (P.index i),
    fun i => B.monic (P.index i), ∅⟩

/-- The coefficient identities of a relation step, before pruning the lifted vectors. -/
structure PairLifts (B : CodedState E storage o) where
  head : Fin B.size → Term n r
  head_correct : head = B.denote.head
  order : TermOrder n B.size
  order_correct : order = schreyerOrder o head
  next : CodedState E storage order
  pairs : Fin next.size ≃ SamePositionPair B.denote.head
  division : (p : SamePositionPair B.denote.head) → List (CodedEntry n r B.size)
  valid : ∀ p e, e ∈ division p → e.Valid E.toScalarCoding
  runs : ∀ p, Runs o B.denote.basis B.nonzero (B.denote.critical p.val.1 p.val.2 p.property.2)
    ((division p).map (CodedEntry.denote E.toScalarCoding))
  remainder_zero : ∀ p, remainder ((division p).map (CodedEntry.denote E.toScalarCoding)) = 0
  identity : ∀ i, (next.basis i).denote =
    -liftVector B.denote.head (pairs i).val.1 (pairs i).val.2
      ((division (pairs i)).map (CodedEntry.denote E.toScalarCoding))
  leading : ∀ i, next.denote.head i = pairRight B.denote.head (pairs i).val.1 (pairs i).val.2
  basis : isGroebnerBasis order next.denote.basis
    (LinearMap.ker (relationMap B.denote.basis))
  homogeneous : ∀ (target : Fin r → ℤ) (shifts : Fin B.size → ℤ),
    (∀ i, isHomogeneous target (shifts i) (B.basis i).denote) →
    ∀ i, isHomogeneous shifts
      (termDegree target (commonHead B.denote.head (pairs i).val.1 (pairs i).val.2))
      (next.basis i).denote

/-- Starting with the completed Gröbner basis, record each prune and every
signed lift before reindexing the next kernel basis. -/
inductive SchreyerChain {k : Type*} [Field k] {n : ℕ}
    (E : _root_.JointGeometry.EffectiveField k) (storage : _root_.JointGeometry.StorageOrder n) :
    {r : ℕ} → {o : TermOrder n r} → CodedState E storage o → ℕ → Type _
  | last {r : ℕ} {o : TermOrder n r} {B : CodedState E storage o}
      (P : Pruning B (fun _ => 0)) (emptyPairs : IsEmpty (SamePositionPair P.state.denote.head))
      (kernelZero : LinearMap.ker (relationMap P.state.denote.basis) = ⊥) :
      SchreyerChain E storage B 1
  | next {r l : ℕ} {o : TermOrder n r} {B : CodedState E storage o}
      (a : Fin n) (P : Pruning B (fun t => t.1 a))
      (L : PairLifts P.state) (tail : SchreyerChain E storage L.next l) :
      SchreyerChain E storage B (l + 1)

def SchreyerChain.rankAbove :
    {r l : ℕ} → {o : TermOrder n r} → {B : CodedState E storage o} →
    SchreyerChain E storage B l → ℕ → ℕ
  | _, _, _, _, .last P _ _ => fun
    | 0 => P.size
    | _ + 1 => 0
  | _, _, _, _, .next _ P _ tail => fun
    | 0 => P.size
    | i + 1 => rankAbove tail i

/-- The actual ranks of the free modules recorded in a positive-variable run. -/
def SchreyerChain.rank {l : ℕ} {B : CodedState E storage o}
    (C : SchreyerChain E storage B l) : ℕ → ℕ
  | 0 => r
  | i + 1 => C.rankAbove i

/-- Columns of the resolution, represented by the computed sparse codes. -/
def SchreyerChain.codedColumns :
    {r l : ℕ} → {o : TermOrder n r} → {B : CodedState E storage o} →
    (C : SchreyerChain E storage B l) →
    (i : ℕ) → Fin (C.rank (i + 1)) → CodedVector E.toEffectiveRing storage (C.rank i)
  | _, _, _, _, .last P _ _ => fun
    | 0 => P.state.basis
    | _ + 1 => Fin.elim0
  | _, _, _, _, .next _ P _ tail => fun
    | 0 => P.state.basis
    | 1 => codedColumns tail 0
    | i + 2 => codedColumns tail (i + 1)

/-- The internal degree of a finite monomial, computed from its exponent vector. -/
def codedDegree (shifts : Fin r → ℤ) (t : Term n r) : ℤ :=
  (∑ a, t.1 a : ℕ) + shifts t.2

def SchreyerChain.shiftsAbove :
    {r l : ℕ} → {o : TermOrder n r} → {B : CodedState E storage o} →
    (C : SchreyerChain E storage B l) →
    (Fin r → ℤ) → (i : ℕ) → Fin (C.rankAbove i) → ℤ
  | _, _, _, _, .last P _ _, shifts => fun
    | 0, j => codedDegree shifts (P.head j)
    | _ + 1, j => Fin.elim0 j
  | _, _, _, _, .next _ P _ tail, shifts => fun
    | 0, j => codedDegree shifts (P.head j)
    | i + 1, j => shiftsAbove tail (fun j => codedDegree shifts (P.head j)) i j

/-- Each generator is shifted by the degree of its computed head term. -/
def SchreyerChain.shifts {l : ℕ} {B : CodedState E storage o}
    (C : SchreyerChain E storage B l) (target : Fin r → ℤ) :
    (i : ℕ) → Fin (C.rank i) → ℤ
  | 0 => target
  | i + 1 => C.shiftsAbove target i

/-- Nonzero input columns, made monic by a scalar factor. -/
structure NormalizedInput (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (o : TermOrder n r) where
  state : CodedState E storage o
  index : Fin state.size ↪ Fin s
  identity : ∀ i, ∃ h : (G (index i)).denote ≠ 0,
    (state.basis i).denote = State.normalized (o := o) (G (index i)).denote h
  span : generated state.denote.basis = generated (fun i => (G i).denote)

structure ConstantComplement (B : CodedState E storage o) where
  size : ℕ
  positions : Fin size ↪ Fin r
  describes : ∀ j, (∃ i, positions i = j) ↔ ∀ i, (B.denote.head i).2 ≠ j

/-- A zero-variable run returns the unpivoted coordinate vectors. -/
inductive ResolutionTrace {k : Type*} [Field k] {n r : ℕ}
    {E : _root_.JointGeometry.EffectiveField k} {storage : _root_.JointGeometry.StorageOrder n}
    {o : TermOrder n r} (B : CodedState E storage o) : Type _
  | constant (h : n = 0) (complement : ConstantComplement B)
  | positive (h : 0 < n) (chain : SchreyerChain E storage B n)

structure ResolutionComputation (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (o : TermOrder n r) where
  normalization : NormalizedInput G o
  completion : CertifiedCompletion normalization.state.basis normalization.state.nonzero
    normalization.state.monic
  trace : ResolutionTrace completion.state

def computeType :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (E : _root_.JointGeometry.EffectiveField k)
    (storage : _root_.JointGeometry.StorageOrder n) (o : TermOrder n r)
    (G : Fin s → CodedVector E.toEffectiveRing storage r), ResolutionComputation G o

/-- A resolution interprets the computed columns, or the degree-zero quotient
basis selected by elimination. -/
def Interprets {G : Fin s → CodedVector E.toEffectiveRing storage r}
    (A : ResolutionComputation G o) (shifts : Fin r → ℤ)
    (R : FiniteGradedFreeResolution shifts (generated (fun i => (G i).denote))) : Prop :=
  match A.trace with
  | .constant _ C =>
    R.length = 0 ∧ R.rank 0 = C.size ∧
      HEq (R.shifts 0) (shifts ∘ C.positions) ∧
      HEq R.augmentation
        ((generated (fun i => (G i).denote)).mkQ.comp
          (relationMap (fun i => termVector (k := k) (0, C.positions i))))
  | .positive _ C =>
    R.length = n ∧ R.rank = C.rank ∧
      HEq R.shifts (C.shifts shifts) ∧
      HEq R.augmentation (generated (fun i => (G i).denote)).mkQ ∧
      ∀ i, HEq (R.differential i) (columns (fun j => (C.codedColumns i j).denote))

def interpretationType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (E : _root_.JointGeometry.EffectiveField k)
    (storage : _root_.JointGeometry.StorageOrder n) (o : TermOrder n r)
    (G : Fin s → CodedVector E.toEffectiveRing storage r) (shifts : Fin r → ℤ)
    (degrees : Fin s → ℤ),
    (∀ i, isHomogeneous shifts (degrees i) (G i).denote) →
    ∀ A : ResolutionComputation G o,
    ∃ R : FiniteGradedFreeResolution shifts (generated (fun i => (G i).denote)),
      R.length ≤ n ∧ Interprets A shifts R

def resolutionType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (E : _root_.JointGeometry.EffectiveField k)
    (storage : _root_.JointGeometry.StorageOrder n) (o : TermOrder n r)
    (G : Fin s → CodedVector E.toEffectiveRing storage r) (shifts : Fin r → ℤ)
    (degrees : Fin s → ℤ),
    (∀ i, isHomogeneous shifts (degrees i) (G i).denote) →
    ∃ (A : ResolutionComputation G o)
      (R : FiniteGradedFreeResolution shifts (generated (fun i => (G i).denote))),
        R.length ≤ n ∧ Interprets A shifts R


end Specs.JointGeometry.GEO02.GradedResolution
