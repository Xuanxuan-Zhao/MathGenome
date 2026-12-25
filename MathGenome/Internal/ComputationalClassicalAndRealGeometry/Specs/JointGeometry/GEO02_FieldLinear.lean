import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IncrementalLinear
import Mathlib.LinearAlgebra.Matrix.Rank

namespace JointGeometry.GEO02.FieldLinear

open IncrementalLinear

variable {K : Type*} [Field K] {E : EffectiveField K} {D n r q : ℕ}

abbrev CodedMatrix (E : EffectiveField K) (D n : ℕ) := Fin n → Vector (Code E) D

def matrix (A : CodedMatrix E D n) : Matrix (Fin D) (Fin n) K :=
  fun i j => vectorValue (A j) i

/-- The partition records the original indices in acceptance and rejection order.
Each rejected index has one code vector for its column dependence. -/
structure Analysis (E : EffectiveField K) (D n : ℕ) where
  rank : ℕ
  nullity : ℕ
  state : State E D rank
  partition : Fin n ≃ Fin rank ⊕ Fin nullity
  relations : Fin nullity → Vector (Code E) n

def Analysis.accepted (a : Analysis E D n) (i : Fin a.rank) : Fin n :=
  a.partition.symm (.inl i)

def Analysis.rejected (a : Analysis E D n) (j : Fin a.nullity) : Fin n :=
  a.partition.symm (.inr j)

def appendAccepted (p : Fin n ≃ Fin r ⊕ Fin q) :
    Fin (n + 1) ≃ Fin (r + 1) ⊕ Fin q where
  toFun := Fin.lastCases (.inl (Fin.last r)) (Sum.map Fin.castSucc id ∘ p)
  invFun := Sum.elim (Fin.lastCases (Fin.last n) (Fin.castSucc ∘ p.symm ∘ Sum.inl))
    (Fin.castSucc ∘ p.symm ∘ Sum.inr)
  left_inv := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.lastCases_castSucc, Function.comp_apply]
      cases h : p j <;> simpa [h] using congrArg Fin.castSucc (p.symm_apply_apply j)
  right_inv := by
    intro i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · simp

def appendRejected (p : Fin n ≃ Fin r ⊕ Fin q) :
    Fin (n + 1) ≃ Fin r ⊕ Fin (q + 1) where
  toFun := Fin.lastCases (.inr (Fin.last q)) (Sum.map id Fin.castSucc ∘ p)
  invFun := Sum.elim (Fin.castSucc ∘ p.symm ∘ Sum.inl)
    (Fin.lastCases (Fin.last n) (Fin.castSucc ∘ p.symm ∘ Sum.inr))
  left_inv := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.lastCases_castSucc, Function.comp_apply]
      cases h : p j <;> simpa [h] using congrArg Fin.castSucc (p.symm_apply_apply j)
  right_inv := by
    intro i
    rcases i with i | i
    · simp
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def one (E : EffectiveField K) : Code E :=
  ⟨E.oneCode, 1, E.one_correct⟩

/-- Scatter accepted-column coefficients into the coordinates of the input matrix. -/
def scatter (a : Analysis E D n) (c : Vector (Code E) a.rank) :
    Vector (Code E) n :=
  Vector.ofFn fun i => Sum.elim (fun j => c[j]) (fun _ => zero E) (a.partition i)

def padRelation (v : Vector (Code E) n) : Vector (Code E) (n + 1) :=
  Vector.ofFn (Fin.lastCases (zero E) fun i => v[i])

/-- A rejected column minus its expression in previously accepted columns. -/
def newRelation (a : Analysis E D n) (c : Vector (Code E) a.rank) :
    Vector (Code E) (n + 1) :=
  let v := scatter a c
  Vector.ofFn (Fin.lastCases (one E) fun i => (neg v[i]).1)

def emptyAnalysis (E : EffectiveField K) (D : ℕ) : Analysis E D 0 :=
  ⟨0, 0, empty E D, (@finSumFinEquiv 0 0).symm, Fin.elim0⟩

def advance (a : Analysis E D n) : Result E D a.rank → Analysis E D (n + 1)
  | .inserted next =>
    ⟨a.rank + 1, a.nullity, next, appendAccepted a.partition, padRelation ∘ a.relations⟩
  | .dependent c =>
    ⟨a.rank, a.nullity + 1, a.state, appendRejected a.partition,
      Fin.lastCases (newRelation a c) (padRelation ∘ a.relations)⟩

/-- Process the columns from left to right using the verified incremental field operations. -/
def analyze : {n : ℕ} → CodedMatrix E D n → Analysis E D n
  | 0, _ => emptyAnalysis E D
  | n + 1, A =>
    let a := analyze (A ∘ Fin.castSucc)
    advance a (update a.state (A (Fin.last n))).1

def solveWith (a : Analysis E D n) (b : Vector (Code E) D) :
    Option (Vector (Code E) n) :=
  match (update a.state b).1 with
  | .dependent c => some (scatter a c)
  | .inserted _ => none

def solve (A : CodedMatrix E D n) (b : Vector (Code E) D) :
    Option (Vector (Code E) n) :=
  solveWith (analyze A) b

def analyzeType :=
  ∀ {K : Type*} [Field K] {E : EffectiveField K} {D n : ℕ},
    CodedMatrix E D n → Analysis E D n

def solveType :=
  ∀ {K : Type*} [Field K] {E : EffectiveField K} {D n : ℕ},
    CodedMatrix E D n → Vector (Code E) D → Option (Vector (Code E) n)

/-- Rank and both bases, with the rejected-coordinate identity certifying the
choice of one fundamental dependence for each rejected column. -/
def analyzeSpec : Prop :=
  ∀ {K : Type*} [Field K] {E : EffectiveField K} {D n : ℕ} (A : CodedMatrix E D n),
    let a := analyze A
    let cols := fun i => (matrix A).col (a.accepted i)
    let rels := vectorValue ∘ a.relations
    a.rank = (matrix A).rank ∧
    LinearIndependent K cols ∧
    Submodule.span K (Set.range cols) = LinearMap.range (matrix A).mulVecLin ∧
    LinearIndependent K rels ∧
    Submodule.span K (Set.range rels) = LinearMap.ker (matrix A).mulVecLin ∧
    ∀ i j, rels i (a.rejected j) = if i = j then 1 else 0

def solveSpec : Prop :=
  ∀ {K : Type*} [Field K] {E : EffectiveField K} {D n : ℕ}
    (A : CodedMatrix E D n) (b : Vector (Code E) D),
    match solve A b with
    | some x => (matrix A).mulVecLin (vectorValue x) = vectorValue b
    | none => ∀ x : Fin n → K, (matrix A).mulVecLin x ≠ vectorValue b

end JointGeometry.GEO02.FieldLinear
