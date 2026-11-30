import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.NondistributiveGroup
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GroupCongruences
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Finite

universe s

namespace UniversalAlgebra

private abbrev KleinFour := ZMod 2 × ZMod 2

private def horizontal : AddSubgroup KleinFour :=
  (AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker

private def vertical : AddSubgroup KleinFour :=
  (AddMonoidHom.fst (ZMod 2) (ZMod 2)).ker

private def diagonal : AddSubgroup KleinFour :=
  (AddMonoidHom.fst (ZMod 2) (ZMod 2) - AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker

private theorem mem_horizontal (x : KleinFour) : x ∈ horizontal ↔ x.2 = 0 :=
  Iff.rfl

private theorem mem_vertical (x : KleinFour) : x ∈ vertical ↔ x.1 = 0 :=
  Iff.rfl

private theorem mem_diagonal (x : KleinFour) : x ∈ diagonal ↔ x.1 = x.2 := by
  change x.1 - x.2 = 0 ↔ x.1 = x.2
  exact sub_eq_zero

private theorem card_eq_two {A : Type*} (e : A ≃ ZMod 2) : Nat.card A = 2 := by
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private theorem horizontal_card : Nat.card horizontal = 2 :=
  card_eq_two
    { toFun := fun x => x.1.1
      invFun := fun x => ⟨(x, 0), (mem_horizontal _).2 rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl ((mem_horizontal _).1 x.2).symm)
      right_inv := fun _ => rfl }

private theorem vertical_card : Nat.card vertical = 2 :=
  card_eq_two
    { toFun := fun x => x.1.2
      invFun := fun x => ⟨(0, x), (mem_vertical _).2 rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext ((mem_vertical _).1 x.2).symm rfl)
      right_inv := fun _ => rfl }

private theorem diagonal_card : Nat.card diagonal = 2 :=
  card_eq_two
    { toFun := fun x => x.1.1
      invFun := fun x => ⟨(x, x), (mem_diagonal _).2 rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl ((mem_diagonal _).1 x.2))
      right_inv := fun _ => rfl }

private theorem horizontal_inf_vertical : horizontal ⊓ vertical = ⊥ := by
  ext x
  simp [AddSubgroup.mem_inf, AddSubgroup.mem_bot, Prod.ext_iff,
    mem_horizontal, mem_vertical, and_comm]

private theorem horizontal_inf_diagonal : horizontal ⊓ diagonal = ⊥ := by
  ext x
  simp [AddSubgroup.mem_inf, AddSubgroup.mem_bot, Prod.ext_iff,
    mem_horizontal, mem_diagonal, and_comm]
  intro h
  simp [h]

private theorem vertical_inf_diagonal : vertical ⊓ diagonal = ⊥ := by
  ext x
  simp [AddSubgroup.mem_inf, AddSubgroup.mem_bot, Prod.ext_iff,
    mem_vertical, mem_diagonal]
  intro h
  simp [h, eq_comm]

private theorem horizontal_sup_vertical : horizontal ⊔ vertical = ⊤ := by
  apply top_unique
  rintro ⟨x, y⟩ _
  exact AddSubgroup.mem_sup.mpr
    ⟨(x, 0), (mem_horizontal _).2 rfl, (0, y), (mem_vertical _).2 rfl, by simp⟩

private theorem horizontal_sup_diagonal : horizontal ⊔ diagonal = ⊤ := by
  apply top_unique
  rintro ⟨x, y⟩ _
  exact AddSubgroup.mem_sup.mpr
    ⟨(x - y, 0), (mem_horizontal _).2 rfl, (y, y), (mem_diagonal _).2 rfl, by simp⟩

private theorem vertical_sup_diagonal : vertical ⊔ diagonal = ⊤ := by
  apply top_unique
  rintro ⟨x, y⟩ _
  exact AddSubgroup.mem_sup.mpr
    ⟨(0, y - x), (mem_vertical _).2 rfl, (x, x), (mem_diagonal _).2 rfl, by simp⟩

private theorem ne_bot_of_card_two {U : AddSubgroup KleinFour} (h : Nat.card U = 2) :
    U ≠ ⊥ := by
  rintro rfl
  rw [AddSubgroup.card_bot] at h
  contradiction

/-- The two coordinate axes and the diagonal of the Klein four group give a
failure of distributivity in its congruence lattice. -/
theorem kleinFour_congruence_counterexample : NondistributiveGroupSpec.GroupCounterexample.{s} := by
  have hHorizontal := ne_bot_of_card_two horizontal_card
  have hVertical := ne_bot_of_card_two vertical_card
  have hHV : horizontal ≠ vertical := fun h =>
    hHorizontal (by simpa only [← h, inf_idem] using horizontal_inf_vertical)
  have hHD : horizontal ≠ diagonal := fun h =>
    hHorizontal (by simpa only [← h, inf_idem] using horizontal_inf_diagonal)
  have hVD : vertical ≠ diagonal := fun h =>
    hVertical (by simpa only [← h, inf_idem] using vertical_inf_diagonal)
  let e := abelianGroupCongruenceOrderIso.{s, 0} KleinFour
  have mapInf {U V : AddSubgroup KleinFour} (h : U ⊓ V = ⊥) :
      e.symm U ⊓ e.symm V = ⊥ := by
    rw [← e.symm.map_inf, h, e.symm.map_bot]
  have mapSup {U V : AddSubgroup KleinFour} (h : U ⊔ V = ⊤) :
      e.symm U ⊔ e.symm V = ⊤ := by
    rw [← e.symm.map_sup, h, e.symm.map_top]
  have hαβ := mapInf horizontal_inf_vertical
  have hαγ := mapInf horizontal_inf_diagonal
  have hβγ := mapSup vertical_sup_diagonal
  refine ⟨horizontal, vertical, diagonal, inferInstance, inferInstance, inferInstance,
    horizontal_card, vertical_card, diagonal_card, hHV, hHD, hVD,
    horizontal_inf_vertical, horizontal_inf_diagonal, vertical_inf_diagonal,
    horizontal_sup_vertical, horizontal_sup_diagonal, vertical_sup_diagonal, e,
    mem_abelianGroupCongruenceOrderIso, hαβ, hαγ, mapInf vertical_inf_diagonal,
    mapSup horizontal_sup_vertical, mapSup horizontal_sup_diagonal, hβγ, ?_⟩
  change e.symm horizontal ⊓ (e.symm vertical ⊔ e.symm diagonal) ≠
    (e.symm horizontal ⊓ e.symm vertical) ⊔ (e.symm horizontal ⊓ e.symm diagonal)
  rw [hβγ, hαβ, hαγ, inf_top_eq, sup_idem, ← e.symm.map_bot]
  exact fun h => hHorizontal (e.symm.injective h)

end UniversalAlgebra
