import MathGenome.Internal.NotesSupplements057.NotesR057.D07.U344.Conjugation
import MathGenome.Internal.D07.Ch15.CyclotomicGalois
import MathGenome.Internal.D07.Ch14.DegreeIndex
import MathGenome.Internal.D07.Ch14.NormalQuotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

open D07.Ch15.CyclotomicGalois D07.Ch14
open scoped ComplexConjugate
open IntermediateField

/-- R057-D07-344. The real fixed field of seventh-root conjugation is cyclic cubic. -/
theorem NotesR057.D07.U344.cubic :
  ∀ (ζ : ℂ), IsPrimitiveRoot ζ 7 →
    let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ∃ c : L ≃ₐ[ℚ] L,
      let H := Subgroup.zpowers c
      let E := fixedField H
      (∀ z : L, (c z : ℂ) = conj (z : ℂ)) ∧
      Nat.card H = 2 ∧ H.Normal ∧
      (∀ z : L, z ∈ E ↔ (z : ℂ).im = 0) ∧
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ Module.finrank ℚ E = 3 ∧
      Nat.card (E ≃ₐ[ℚ] E) = 3 ∧ IsCyclic (E ≃ₐ[ℚ] E) := by
  intro ζ hζ L
  obtain ⟨_, _, _, _, c, hc, _, _, htwo, hreal⟩ := NotesR057.D07.U344.conjugation ζ hζ
  let H := Subgroup.zpowers c
  let E := fixedField H
  letI : FiniteDimensional ℚ L := (cyclotomic_degree ℂ 7 (by decide) ζ hζ).1
  letI : IsGalois ℚ L := (cyclotomic_splitting_galois ℂ 7 (by decide) ζ hζ).2.2
  have comm : ∀ σ τ : L ≃ₐ[ℚ] L, σ * τ = τ * σ :=
    cyclotomic_galois_abelian ℂ 7 (by decide) ζ hζ
  letI hn : H.Normal := by
    constructor
    intro x hx g
    rw [comm g x, mul_inv_cancel_right]
    exact hx
  have hsix : Nat.card (L ≃ₐ[ℚ] L) = 6 :=
    (cyclotomic_galois_order ℂ 7 (by decide) ζ hζ).2.trans
      (Nat.totient_prime (by decide : Nat.Prime 7))
  have hi : H.index = 3 := by
    have h := H.index_mul_card
    change Nat.card H = 2 at htwo
    rw [htwo, hsix] at h
    omega
  have hd : Module.finrank ℚ E = 3 :=
    (DegreeIndex.degree_index ℚ L H).2.1.trans hi
  have hg : IsGalois ℚ E := (NormalQuotient.galois_iff_normal ℚ L H).mpr hn
  obtain ⟨e, _⟩ := NormalQuotient.quotient_restriction ℚ L H
  have hcard : Nat.card (E ≃ₐ[ℚ] E) = 3 :=
    (Nat.card_congr e.symm.toEquiv).trans hi
  exact ⟨c, hc, htwo, hn, hreal, inferInstance, hg, hd, hcard, isCyclic_of_prime_card hcard⟩
