import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finite.Perm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantCalculations
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteLinearGroupOverTwo

/-! The column action of `GL₂(𝔽₂)` and its sign. -/

namespace KTheoryFoundations.FiniteLinearGroupOverTwo

open scoped Matrix commutatorElement
open Specs.FiniteLinearGroupOverTwo (NonzeroColumn)

private abbrev GL₂ := FiniteGL (ZMod 2) 2

theorem nonzeroColumnCard : Specs.FiniteLinearGroupOverTwo.NonzeroColumnCard := by
  change Nat.card {x : Fin 2 → ZMod 2 // ¬ x = 0} = 3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [ZMod.card]

theorem finiteGLCard : Specs.FiniteLinearGroupOverTwo.FiniteGLCard := by
  calc
    Nat.card GL₂ = ∏ i : Fin 2, (Fintype.card (ZMod 2) ^ 2 -
        Fintype.card (ZMod 2) ^ i.val) := Matrix.card_GL_field (𝔽 := ZMod 2) 2
    _ = 6 := by rw [ZMod.card]; decide

theorem signGroupCard : Specs.FiniteLinearGroupOverTwo.SignGroupCard :=
  Nat.card_eq_fintype_card.trans Fintype.card_units_int

private noncomputable def permuteColumns (A : GL₂) : Equiv.Perm NonzeroColumn :=
  let e := FiniteGL.columnEquiv (ZMod 2) 2 A
  e.toEquiv.subtypeEquiv (fun x => not_congr (e.map_eq_zero_iff (x := x)).symm)

private theorem permuteColumns_apply (A : GL₂) (x : NonzeroColumn) :
    (permuteColumns A x).val = A.val *ᵥ x.val :=
  FiniteGL.columnEquiv_apply (ZMod 2) 2 A x.val

private noncomputable def columnAction : GL₂ →* Equiv.Perm NonzeroColumn where
  toFun := permuteColumns
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (permuteColumns 1 x).val = x.val
    rw [permuteColumns_apply]
    exact Matrix.one_mulVec _
  map_mul' A B := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (permuteColumns (A * B) x).val =
      (permuteColumns A (permuteColumns B x)).val
    simp only [permuteColumns_apply, Units.val_mul, Matrix.mulVec_mulVec]

private theorem columnAction_injective : Function.Injective columnAction := by
  intro A B h
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : NonzeroColumn := ⟨Pi.single j 1, by
    intro hzero
    simpa using congrFun hzero j⟩
  have hx : (permuteColumns A x).val = (permuteColumns B x).val :=
    congrArg (fun p : Equiv.Perm NonzeroColumn => (p x).val) h
  simpa only [permuteColumns_apply] using hx

private noncomputable def columnActionEquiv : GL₂ ≃* Equiv.Perm NonzeroColumn :=
  MulEquiv.ofBijective columnAction <|
    (Nat.bijective_iff_injective_and_card _).mpr ⟨columnAction_injective, by
      rw [Nat.card_perm, show Nat.card NonzeroColumn = 3 from nonzeroColumnCard]
      exact finiteGLCard⟩

private noncomputable def columnSign : GL₂ →* ℤˣ :=
  Equiv.Perm.sign.comp columnActionEquiv.toMonoidHom

private theorem columnSign_surjective : Function.Surjective columnSign := by
  have : Nontrivial NonzeroColumn := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < Nat.card NonzeroColumn by
      rw [show Nat.card NonzeroColumn = 3 from nonzeroColumnCard]
      decide)
  exact (Equiv.Perm.sign_surjective NonzeroColumn).comp columnActionEquiv.surjective

private theorem exists_noncommuting : ∃ A B : GL₂, A * B ≠ B * A := by
  let columns : Fin 3 ≃ NonzeroColumn :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
      (show Nat.card NonzeroColumn = 3 from nonzeroColumnCard))).symm
  let e := columns.permCongrHom.trans columnActionEquiv.symm
  let p := Equiv.swap (0 : Fin 3) 1
  let q := Equiv.swap (1 : Fin 3) 2
  refine ⟨e p, e q, fun h => ?_⟩
  have hpq : p * q ≠ q * p := by decide
  exact hpq (e.injective (by simpa only [map_mul] using h))

private theorem commutator_eq_columnSign_ker : commutator GL₂ = columnSign.ker := by
  have hle := Abelianization.commutator_subset_ker columnSign
  have hker : Nat.card columnSign.ker = 3 := by
    have h := columnSign.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr columnSign_surjective,
      Subgroup.card_top, show Nat.card ℤˣ = 2 from signGroupCard,
      show Nat.card GL₂ = 6 from finiteGLCard] at h
    omega
  have hdvd : Nat.card (commutator GL₂) ∣ 3 :=
    hker ▸ Subgroup.card_dvd_of_le hle
  apply Subgroup.eq_of_le_of_card_ge hle
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
  · obtain ⟨A, B, hAB⟩ := exists_noncommuting
    have hm : ⁅A, B⁆ ∈ commutator GL₂ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top A) (Subgroup.mem_top B)
    have : Subsingleton (commutator GL₂) := (Nat.card_eq_one_iff_unique.mp h).1
    have hone : ⁅A, B⁆ = 1 :=
      congrArg Subtype.val (Subsingleton.elim (⟨⁅A, B⁆, hm⟩ : commutator GL₂) 1)
    exact (hAB (commutatorElement_eq_one_iff_mul_comm.mp hone)).elim
  · rw [hker, h]

theorem columnActionAndSign : Specs.FiniteLinearGroupOverTwo.ColumnActionAndSign := by
  refine ⟨columnActionEquiv, permuteColumns_apply, ?_⟩
  exact ⟨QuotientGroup.liftEquiv _ columnSign_surjective commutator_eq_columnSign_ker, fun _ => rfl⟩

theorem stableKOneTrivial : Specs.FiniteLinearGroupOverTwo.StableKOneTrivial := by
  constructor
  · exact DeterminantCalculations.fieldDeterminantEquivalence (ZMod 2)
  · apply DeterminantCalculations.twoElementFieldCalculation (ZMod 2)
    rw [Nat.card_eq_fintype_card, ZMod.card]

end KTheoryFoundations.FiniteLinearGroupOverTwo
