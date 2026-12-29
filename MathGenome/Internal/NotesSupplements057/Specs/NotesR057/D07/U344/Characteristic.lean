import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/- R057-D07-344, K07.15.kummer_converse, characteristic p boundary. -/
universe u v w

namespace Specs.NotesR057.D07.U344.Characteristic
open Polynomial
open scoped Classical

def algebraic_one_root : Prop :=
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
      (p : ℕ) [CharP K p], p.Prime → ∀ x : L, x ^ p ∈ (algebraMap K L).range →
      IsAlgebraic K x ∧
        ∀ (Ω : Type w) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω],
          ((minpoly K x).aroots Ω).toFinset.card = 1

def separable_mem_base : Prop :=
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
      (p : ℕ) [CharP K p], p.Prime → ∀ x : L, x ^ p ∈ (algebraMap K L).range →
      IsSeparable K x → x ∈ (algebraMap K L).range ∧
        IntermediateField.adjoin K ({x} : Set L) = ⊥

def no_radical_generator : Prop :=
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
      (p : ℕ) [CharP K p], p.Prime → 
      ∀ [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)],
        Module.finrank K L = p →
        ¬ ∃ x : L, x ^ p ∈ (algebraMap K L).range ∧
          IntermediateField.adjoin K ({x} : Set L) = ⊤

end Specs.NotesR057.D07.U344.Characteristic
