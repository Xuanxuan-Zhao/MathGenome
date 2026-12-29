import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open scoped ComplexConjugate
open IntermediateField

/-- R057-D07-344. Conjugation inside the specified complex cyclotomic field. -/
def Specs.NotesR057.D07.U344.conjugation : Prop :=
  ∀ (ζ : ℂ), IsPrimitiveRoot ζ 7 →
    let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ‖ζ‖ = 1 ∧ conj ζ = ζ⁻¹ ∧ ζ⁻¹ ≠ ζ ∧
    (∀ z : ℂ, z ∈ L → conj z ∈ L) ∧
    ∃ c : L ≃ₐ[ℚ] L,
      (∀ z : L, (c z : ℂ) = conj (z : ℂ)) ∧
      c ^ 2 = 1 ∧ orderOf c = 2 ∧
      Nat.card (Subgroup.zpowers c) = 2 ∧
      ∀ z : L, z ∈ fixedField (Subgroup.zpowers c) ↔ (z : ℂ).im = 0
