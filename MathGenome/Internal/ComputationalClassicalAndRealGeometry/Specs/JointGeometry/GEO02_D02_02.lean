import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FieldLinear
import Mathlib.RingTheory.Trace.Defs

namespace JointGeometry.Specs.TraceNilradical

open JointGeometry.GEO02.IncrementalLinear
open JointGeometry.GEO02.FieldLinear (analyze)

universe u v

/-- The kernel of the multiplication trace pairing in the first variable. -/
def traceKernel : Prop :=
  ∀ (k : Type u) (T : Type v) [Field k] [CharZero k] [CommRing T] [Algebra k T]
    [Module.Finite k T],
    LinearMap.ker (Algebra.traceForm k T) = (nilradical T).restrictScalars k

/-- The entry at (i,j,l) is the coefficient of basis vector (l) in the product of
basis vectors (i) and (j). -/
abbrev Table {k : Type u} [Field k] (E : EffectiveField k) (n : ℕ) :=
  Fin n → Fin n → Fin n → Code E

def sumCodes {k : Type u} [Field k] (E : EffectiveField k) :
    {n : ℕ} → (Fin n → Code E) → Code E
  | 0, _ => zero E
  | _ + 1, f => (add (f 0) (sumCodes E (f ∘ Fin.succ))).1

/-- The column for basis vector (j) gives its trace pairings with all basis vectors. -/
def pairingMatrix {k : Type u} [Field k] {E : EffectiveField k} {n : ℕ}
    (c : Table E n) : JointGeometry.GEO02.FieldLinear.CodedMatrix E n n :=
  fun j => Vector.ofFn fun i =>
    sumCodes E fun l => (mul (c j i l) (sumCodes E fun r => c l r r)).1

/-- The returned vectors are expressed in the basis of the input multiplication table. -/
def basisProgram {k : Type u} [Field k] {E : EffectiveField k} {n : ℕ}
    (c : Table E n) : Σ q : ℕ, Fin q → Vector (Code E) n :=
  let a := analyze (pairingMatrix c)
  ⟨a.nullity, a.relations⟩

def basisProgramType :=
  ∀ {k : Type u} [Field k] {E : EffectiveField k} {n : ℕ},
    Table E n → (Σ q : ℕ, Fin q → Vector (Code E) n)

def basisCorrect : Prop :=
  ∀ {k : Type u} {T : Type v} [Field k] [CharZero k] [CommRing T] [Algebra k T]
    {E : EffectiveField k} {n : ℕ} (b : Module.Basis (Fin n) k T) (c : Table E n),
    (∀ i j l, value (c i j l) = b.repr (b i * b j) l) →
    let out := basisProgram c
    let vec := fun j => b.equivFun.symm (vectorValue (out.2 j))
    LinearIndependent k vec ∧
      Submodule.span k (Set.range vec) = (nilradical T).restrictScalars k

end JointGeometry.Specs.TraceNilradical
