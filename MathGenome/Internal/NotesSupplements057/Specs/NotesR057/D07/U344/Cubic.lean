import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U344.Conjugation
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

open scoped ComplexConjugate
open IntermediateField

/-- R057-D07-344. The real fixed field of seventh-root conjugation is cyclic cubic. -/
def Specs.NotesR057.D07.U344.cubic : Prop :=
  ∀ (ζ : ℂ), IsPrimitiveRoot ζ 7 →
    let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ∃ c : L ≃ₐ[ℚ] L,
      let H := Subgroup.zpowers c
      let E := fixedField H
      (∀ z : L, (c z : ℂ) = conj (z : ℂ)) ∧
      Nat.card H = 2 ∧ H.Normal ∧
      (∀ z : L, z ∈ E ↔ (z : ℂ).im = 0) ∧
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ Module.finrank ℚ E = 3 ∧
      Nat.card (E ≃ₐ[ℚ] E) = 3 ∧ IsCyclic (E ≃ₐ[ℚ] E)
