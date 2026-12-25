import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_01_Matrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FieldLinear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01

namespace JointGeometry.BoundedIdeal.Coded

open MonomialCount
open GEO02.IncrementalLinear (Code value vectorValue)
open scoped Matrix


variable {k : Type*} [Field k] {n s : ℕ}

abbrev Input (E : EffectiveField k) (order : StorageOrder n) :=
  {p : SparseStorage n // p.Valid E.toScalarCoding order}

noncomputable def polynomial {E : EffectiveField k} {order : StorageOrder n}
    (p : Input E order) : Poly k n :=
  p.val.denote E.toScalarCoding

def degree (p : SparseStorage n) : ℕ :=
  p.foldr (fun e d => max (exponentDegree e.1) d) 0

def rowKeys (n B : ℕ) : List (Exponent n) :=
  (boxExponents (fun _ : Fin n => B)).filter fun a => decide (exponentDegree a ≤ B)

def generatorKeys (B d n : ℕ) : List (Exponent n) :=
  if d ≤ B then rowKeys n (B - d) else []

def columnKeys (B : ℕ) (f : Fin s → SparseStorage n) : List (Fin s × Exponent n) :=
  (List.finRange s).flatMap fun i => (generatorKeys B (degree (f i)) n).map (i, ·)

def coeffCode {E : EffectiveField k} {order : StorageOrder n}
    (p : Input E order) (a : Exponent n) : Code E :=
  ⟨_root_.Specs.GEO02.Arithmetic.coefficient E.toEffectiveRing a p.val, by
    unfold _root_.Specs.GEO02.Arithmetic.coefficient
    generalize hz : E.zeroCode = z
    have hv : E.toScalarCoding.Valid z := ⟨0, hz ▸ E.zero_correct⟩
    have h : ∀ e ∈ p.val, E.toScalarCoding.Valid e.2 := fun e he => (p.property.2 e he).1
    generalize p.val = xs at h
    induction xs with
    | nil => exact hv
    | cons e es ih =>
      rw [_root_.Specs.GEO02.Storage.coefficientCode]
      split
      · exact h _ (List.mem_cons_self)
      · exact ih (fun e he => h e (List.mem_cons_of_mem _ he))⟩

variable {E : EffectiveField k} {order : StorageOrder n}

abbrev Columns (B : ℕ) (f : Fin s → Input E order) :=
  Fin (columnKeys B (fun i => (f i).val)).length

abbrev Solution (B : ℕ) (f : Fin s → Input E order) :=
  Vector (Code E) (columnKeys B (fun i => (f i).val)).length

def matrix (B : ℕ) (f : Fin s → Input E order) :
    GEO02.FieldLinear.CodedMatrix E (rowKeys n B).length (columnKeys B (fun i => (f i).val)).length :=
  fun j => Vector.ofFn fun r =>
    let a := (rowKeys n B).get r
    let c := (columnKeys B (fun i => (f i).val)).get j
    if ∀ t, c.2 t ≤ a t then coeffCode (f c.1) (fun t => a t - c.2 t)
    else GEO02.IncrementalLinear.zero E

def target (B : ℕ) (h : Input E order) : Vector (Code E) (rowKeys n B).length :=
  Vector.ofFn fun r => coeffCode h ((rowKeys n B).get r)

/-- The result stores the multiplier coefficients in column order. -/
def solve (B : ℕ) (f : Fin s → Input E order) (h : Input E order) : Option (Solution B f) :=
  if degree h.val ≤ B then GEO02.FieldLinear.solve (matrix B f) (target B h) else none

/-- Extract the terms of an individual multiplier, retaining zero codes. -/
def multiplierTerms (B : ℕ) (f : Fin s → Input E order) (x : Solution B f) (i : Fin s) :
    List (Exponent n × Code E) :=
  let keys := columnKeys B (fun j => (f j).val)
  ((List.finRange keys.length).filter fun j => decide ((keys.get j).1 = i)).map
    fun j => ((keys.get j).2, x[j])

noncomputable def decode (B : ℕ) (f : Fin s → Input E order) (x : Solution B f)
    (i : Fin s) : Poly k n :=
  ((multiplierTerms B f x i).map fun e => MvPolynomial.monomial (exponent e.1) (value e.2)).sum

/-- Check the output's coefficients by dot products. The column indices enforce the
summand degree limits. The target must pass its own degree check. -/
def verify (B : ℕ) (f : Fin s → Input E order) (h : Input E order) (x : Solution B f) : Bool :=
  decide (degree h.val ≤ B) &&
    (List.finRange (rowKeys n B).length).all fun r =>
      let A := matrix B f
      let b := (target B h)[r]
      let c := (List.finRange (columnKeys B (fun i => (f i).val)).length).foldr
        (fun j acc => (GEO02.IncrementalLinear.add
          (GEO02.IncrementalLinear.mul (A j)[r] x[j]).1 acc).1)
        (GEO02.IncrementalLinear.zero E)
      (E.equal.run (c.val, b.val) ⟨c.property, b.property⟩).val

namespace Specs

def solveType := ∀ {k : Type*} [Field k] {n s : ℕ}
    {E : EffectiveField k} {order : StorageOrder n} (B : ℕ)
    (f : Fin s → Input E order), Input E order → Option (Solution B f)

def termsType := ∀ {k : Type*} [Field k] {n s : ℕ}
    {E : EffectiveField k} {order : StorageOrder n} (B : ℕ)
    (f : Fin s → Input E order), Solution B f → Fin s → List (Exponent n × Code E)

def verifyType := ∀ {k : Type*} [Field k] {n s : ℕ}
    {E : EffectiveField k} {order : StorageOrder n} (B : ℕ)
    (f : Fin s → Input E order), Input E order → Solution B f → Bool

def solveCorrect : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} {E : EffectiveField k} {order : StorageOrder n}
    (B : ℕ) (f : Fin s → Input E order) (h : Input E order),
    (∀ i, polynomial (f i) ≠ 0) →
    match solve B f h with
    | some x => IsWitness B (fun i => polynomial (f i)) (polynomial h) (decode B f x)
    | none => ¬ ∃ v, IsWitness B (fun i => polynomial (f i)) (polynomial h) v

def verifyCorrect : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} {E : EffectiveField k} {order : StorageOrder n}
    (B : ℕ) (f : Fin s → Input E order) (h : Input E order) (x : Solution B f),
    verify B f h x = true ↔
      IsWitness B (fun i => polynomial (f i)) (polynomial h) (decode B f x)

def counts : Prop :=
  (∀ n B, (rowKeys n B).length = Nat.choose (n + B) n) ∧
  ∀ {k : Type*} [Field k] {n s : ℕ} {E : EffectiveField k} {order : StorageOrder n}
    (B : ℕ) (f : Fin s → Input E order) (i : Fin s),
    let d := (polynomial (f i)).totalDegree
    ((columnKeys B (fun j => (f j).val)).filter fun c => decide (c.1 = i)).length =
      if d ≤ B then Nat.choose (n + (B - d)) n else 0

end Specs
end JointGeometry.BoundedIdeal.Coded
