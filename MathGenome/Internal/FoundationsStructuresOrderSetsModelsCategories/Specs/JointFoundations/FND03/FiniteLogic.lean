import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax
import Mathlib.Combinatorics.SimpleGraph.Metric

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03
open scoped Classical
noncomputable section

def quantifierRank_value {L : Language.{u,v}} {α : Type z} : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp p q => max (quantifierRank_value p) (quantifierRank_value q)
  | _, .all p => quantifierRank_value p + 1

def quantifierRank_type :=
  ∀ {L : Language.{u,v}} {α : Type z}, ∀ {n}, L.BoundedFormula α n → ℕ

def rankType_value (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] {m : ℕ} (q : ℕ) (a : Fin m → M) : Set (TupleFormula L m) :=
  {p | quantifierRank_value p ≤ q ∧ p.Realize a}

def rankType_type :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] {m : ℕ} (q : ℕ) (a : Fin m → M), Set (TupleFormula L m)

/-- All index maps are allowed, including the empty map for nullary symbols. -/
def tuplePartialIso_value (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N] {m : ℕ} (a : Fin m → M) (b : Fin m → N) : Prop :=
  (∀ i j, a i = a j ↔ b i = b j) ∧
  ∀ {k} (R : L.Relations k) (f : Fin k → Fin m),
    RelMap R (a ∘ f) ↔ RelMap R (b ∘ f)

def tuplePartialIso_type :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N] {m : ℕ} (a : Fin m → M) (b : Fin m → N), Prop

/-- The starting tuples include any named elements. Moves append to both tuples. -/
def efWin_value (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N] : ℕ → ∀ {m : ℕ}, (Fin m → M) → (Fin m → N) → Prop
  | 0, _, a, b => tuplePartialIso_value L a b
  | q+1, _, a, b =>
    (∀ x : M, ∃ y : N, efWin_value L q (Fin.snoc a x) (Fin.snoc b y)) ∧
    (∀ y : N, ∃ x : M, efWin_value L q (Fin.snoc a x) (Fin.snoc b y))

def efWin_type :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N], ℕ → ∀ {m : ℕ}, (Fin m → M) → (Fin m → N) → Prop

def gaifmanGraph_value (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)] (M : Type w) [L.Structure M] [Finite M] [Nonempty M] : SimpleGraph M :=
  { Adj := fun x y => x ≠ y ∧ ∃ (k : ℕ) (R : L.Relations k) (t : Fin k → M),
      RelMap R t ∧ (∃ i, t i = x) ∧ (∃ j, t j = y)
    symm := ⟨by
      rintro x y ⟨h,k,R,t,ht,hx,hy⟩
      exact ⟨h.symm,k,R,t,ht,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

def gaifmanGraph_type :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)] (M : Type w) [L.Structure M] [Finite M] [Nonempty M], SimpleGraph M

def gaifmanBall_value (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] (x : M) (r : ℕ) : Set M :=
  {y | (gaifmanGraph_value L M).edist x y ≤ (r : ℕ∞)}

def gaifmanBall_type :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] (x : M) (r : ℕ), Set M

/-- Traverse tuple coordinates from left to right in label order. -/
def tableRows (n : ℕ) : (k : ℕ) → List (Fin k → Fin n)
  | 0 => [Fin.elim0]
  | k+1 => (List.finRange n).flatMap fun i =>
      (tableRows n k).map fun t => Fin.cons i t

/-- Unary size with a terminator, followed by one truth table per symbol. -/
def relationCode_value (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) {n : ℕ} (label : Fin n ≃ M) : List Bool :=
  List.replicate n true ++ [false] ++
    (List.finRange d).flatMap fun i =>
      (tableRows n (symbols i).1).map fun t =>
        decide (RelMap (symbols i).2 (label ∘ t))

def relationCode_type :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) {n : ℕ} (label : Fin n ≃ M), List Bool

def labelInvariant_value (M : Type w) (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) (P : List Bool → Prop) : Prop :=
  ∀ [L.Structure M] [Finite M] [Nonempty M]
    {n : ℕ} (a b : Fin n ≃ M),
    P (relationCode_value L symbols a) ↔ P (relationCode_value L symbols b)

def labelInvariant_type :=
  ∀ (M : Type w) (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) (P : List Bool → Prop), Prop

def relationCode_length_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    
    {d : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) {n : ℕ} (label : Fin n ≃ M),
    n ≤ (relationCode_value L symbols label).length

def mem_gaifmanBall_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    (x y : M) (r : ℕ), y ∈ gaifmanBall_value L x r ↔
      ∃ p : (gaifmanGraph_value L M).Walk x y, p.length ≤ r

end
end Specs.JointFoundations.FND03
