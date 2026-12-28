import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace JointFoundations.FND03.Valued.Laws
open Polynomial
universe u v

def monic_root_mem : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K) (p : A[X]) (x : K),
    p.Monic → p.eval₂ A.subtype x = 0 → x ∈ A

def value_torsion : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) (g : Gamma B),
    ∃ n : ℕ, 0 < n ∧ ∃ a : Gamma A, n • g = valueMap h a

def residue_algebraic : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    letI := (residueMap h).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue B)

def value_divisible : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (g : Gamma A) (n : ℕ), 0 < n → ∃ a : Gamma A, n • a = g

def residue_isAlgClosed : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (A : ValuationSubring K),
    IsAlgClosed (Residue A)

end JointFoundations.FND03.Valued.Laws
