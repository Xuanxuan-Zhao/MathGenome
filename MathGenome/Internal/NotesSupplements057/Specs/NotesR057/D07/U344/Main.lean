import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U344.Cubic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open scoped ComplexConjugate
open IntermediateField

/-- R057-D07-344. The characteristic-zero boundary of the Kummer converse. -/
def Specs.NotesR057.D07.U344.kummerCounterexample : Prop :=
  (∃ ζ : ℂ, IsPrimitiveRoot ζ 7) ∧
  (∀ ζ : ℂ, IsPrimitiveRoot ζ 7 →
    let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ∃ c : L ≃ₐ[ℚ] L,
      let E := fixedField (Subgroup.zpowers c)
      (∀ z : L, (c z : ℂ) = conj (z : ℂ)) ∧
      (∀ z : L, z ∈ E ↔ (z : ℂ).im = 0) ∧
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ Module.finrank ℚ E = 3 ∧
      IsCyclic (E ≃ₐ[ℚ] E) ∧
      ¬ ∃ u : E, IntermediateField.adjoin ℚ {u} = ⊤ ∧
        ∃ a : ℚ, u ^ 3 = algebraMap ℚ E a) ∧
  (3 : ℚ) ≠ 0 ∧
  ∃ ξ : AlgebraicClosure ℚ, ξ ^ 3 = 1 ∧
    ¬ ∃ a : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) a = ξ
