import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import MathGenome.Internal.D07.Ch20.PurelyInseparable

/- R057-D07-344, K07.15.kummer_converse, characteristic p boundary. -/
universe u v w

namespace NotesR057.D07.U344.Characteristic
open Polynomial
open scoped Classical

theorem algebraic_one_root :
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
      (p : ℕ) [CharP K p], p.Prime → ∀ x : L, x ^ p ∈ (algebraMap K L).range →
      IsAlgebraic K x ∧
        ∀ (Ω : Type w) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω],
          ((minpoly K x).aroots Ω).toFinset.card = 1 := by
  intro K L _ _ _ p _ hp x hx
  have ha : IsAlgebraic K x := by
    obtain ⟨a, h⟩ := hx
    refine ⟨X ^ p - C a, (monic_X_pow_sub_C a hp.ne_zero).ne_zero, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C, h, sub_self]
  refine ⟨ha, ?_⟩
  intro Ω _ _ _
  apply (D07.Ch20.PurelyInseparable.one_root_iff_power K L Ω p hp x ha).mpr
  exact ⟨1, by simpa only [pow_one] using hx⟩

theorem separable_mem_base :
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
      (p : ℕ) [CharP K p], p.Prime → ∀ x : L, x ^ p ∈ (algebraMap K L).range →
      IsSeparable K x → x ∈ (algebraMap K L).range ∧
        IntermediateField.adjoin K ({x} : Set L) = ⊥ := by
  intro K L _ _ _ p _ hp x hx hs
  have h := D07.Ch20.PurelyInseparable.separable_pure_element K L p hp x
    ⟨1, by simpa only [pow_one] using hx⟩ hs
  exact ⟨h, IntermediateField.adjoin_simple_eq_bot_iff.mpr h⟩

theorem no_radical_generator :
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
      (p : ℕ) [CharP K p], p.Prime → 
      ∀ [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)],
        Module.finrank K L = p →
        ¬ ∃ x : L, x ^ p ∈ (algebraMap K L).range ∧
          IntermediateField.adjoin K ({x} : Set L) = ⊤ := by
  intro K L _ _ _ p _ hp _ _ _ hdeg
  rintro ⟨x, hx, htop⟩
  have hbot := (separable_mem_base K L p hp x hx
    (Algebra.IsSeparable.isSeparable K x)).2
  rw [htop] at hbot
  apply hp.ne_one
  calc
    p = Module.finrank K L := hdeg.symm
    _ = Module.finrank K (⊤ : IntermediateField K L) := IntermediateField.finrank_top'.symm
    _ = Module.finrank K (⊥ : IntermediateField K L) := by rw [hbot]
    _ = 1 := IntermediateField.finrank_bot

end NotesR057.D07.U344.Characteristic
