import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open scoped ComplexConjugate
open IntermediateField

/-- R057-D07-344. Conjugation inside the specified complex cyclotomic field. -/
theorem NotesR057.D07.U344.conjugation :
  ∀ (ζ : ℂ), IsPrimitiveRoot ζ 7 →
    let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ‖ζ‖ = 1 ∧ conj ζ = ζ⁻¹ ∧ ζ⁻¹ ≠ ζ ∧
    (∀ z : ℂ, z ∈ L → conj z ∈ L) ∧
    ∃ c : L ≃ₐ[ℚ] L,
      (∀ z : L, (c z : ℂ) = conj (z : ℂ)) ∧
      c ^ 2 = 1 ∧ orderOf c = 2 ∧
      Nat.card (Subgroup.zpowers c) = 2 ∧
      ∀ z : L, z ∈ fixedField (Subgroup.zpowers c) ↔ (z : ℂ).im = 0 := by
  intro ζ hζ L
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide)
  have hi : conj ζ = ζ⁻¹ := by
    simp [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  have hne : ζ⁻¹ ≠ ζ := by
    intro h
    apply hζ.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
    exact (pow_two ζ).trans ((congrArg (ζ * ·) h.symm).trans
      (mul_inv_cancel₀ (hζ.ne_zero (by decide))))
  have hz : ζ ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ)
  have hq (q : ℚ) : conj (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by simp
  have stable (z : ℂ) (hz' : z ∈ L) : conj z ∈ L := by
    refine IntermediateField.adjoin_induction ℚ (motive := fun x _ => conj x ∈ L)
      ?_ ?_ ?_ ?_ ?_ hz'
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx, hi]
      exact L.inv_mem hz
    · intro q
      rw [hq]
      exact L.algebraMap_mem q
    · intro x y _ _ hx hy
      rw [map_add]
      exact L.add_mem hx hy
    · intro x _ hx
      rw [map_inv₀]
      exact L.inv_mem hx
    · intro x y _ _ hx hy
      rw [map_mul]
      exact L.mul_mem hx hy
  let f : L → L := fun x => ⟨conj (x : ℂ), stable x x.property⟩
  have hf : Function.Involutive f := fun x => Subtype.ext (starRingEnd_self_apply _)
  let c : L ≃ₐ[ℚ] L :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_mul' := fun x y => Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
      map_add' := fun x y => Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))
      commutes' := fun q => Subtype.ext (hq q) }
  have hc : c ^ 2 = 1 := by
    rw [pow_two]
    exact AlgEquiv.ext hf
  have ho : orderOf c = 2 := by
    apply orderOf_eq_prime hc
    intro he
    apply hne
    rw [← hi]
    exact congrArg (fun e : L ≃ₐ[ℚ] L => (e ⟨ζ, hz⟩ : ℂ)) he
  refine ⟨hn, hi, hne, stable, c, fun _ => rfl, hc, ho, by rw [Nat.card_zpowers, ho], ?_⟩
  intro z
  rw [mem_fixedField_iff, ← Complex.conj_eq_iff_im]
  constructor
  · intro h
    exact congrArg Subtype.val (h c (Subgroup.mem_zpowers c))
  · intro h g hg
    have hs : Subgroup.zpowers c ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) z :=
      Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr (Subtype.ext h))
    exact MulAction.mem_stabilizer_iff.mp (hs hg)
