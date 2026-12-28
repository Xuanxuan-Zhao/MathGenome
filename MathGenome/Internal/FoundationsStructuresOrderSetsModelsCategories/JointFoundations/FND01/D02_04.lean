import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutImage
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutSum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutPositive
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D02_03

universe u

namespace JointFoundations.FND01.D02_04
open CutImage CutSum CutPositive

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem cutEquiv (ha : NaturalsUnbounded F) (hs : HasSuprema F) :
    ∃ e : F ≃ D, ∀ x, (e x).val = lowerCut x := by
  let c : F → D := fun x => ⟨lowerCut x, lowerCut_isRatCut ha x⟩
  have bij : Function.Bijective c := by
    constructor
    · intro x y h
      have eq : lowerCut x = lowerCut y := congrArg Subtype.val h
      exact le_antisymm ((lowerCut_subset_iff ha x y).mp eq.subset)
        ((lowerCut_subset_iff ha y x).mp eq.symm.subset)
    · intro A
      obtain ⟨x, hx, _⟩ := lowerCut_inverse hs A
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective c bij, fun _ => rfl⟩

theorem lowerCut_mul (ha : NaturalsUnbounded F) (x y : F) :
    lowerCut (x * y) = cutMul (lowerCut x) (lowerCut y) := by
  have nn (z : F) : cutZero ⊆ lowerCut z ↔ 0 ≤ z := by
    rw [← lowerCut_zero F, lowerCut_subset_iff ha]
  unfold cutMul
  split_ifs with hx hy hy
  · exact lowerCut_mul_nonneg ha ((nn _).mp hx) ((nn _).mp hy)
  · have hn := neg_nonneg.mpr (lt_of_not_ge (mt (nn y).mpr hy)).le
    rw [← lowerCut_neg ha, ← lowerCut_mul_nonneg ha ((nn _).mp hx) hn,
      ← lowerCut_neg ha, mul_neg, neg_neg]
  · have hn := neg_nonneg.mpr (lt_of_not_ge (mt (nn x).mpr hx)).le
    rw [← lowerCut_neg ha, ← lowerCut_mul_nonneg ha hn ((nn _).mp hy),
      ← lowerCut_neg ha, neg_mul, neg_neg]
  · have hn := neg_nonneg.mpr (lt_of_not_ge (mt (nn x).mpr hx)).le
    have hm := neg_nonneg.mpr (lt_of_not_ge (mt (nn y).mpr hy)).le
    rw [← lowerCut_neg ha, ← lowerCut_neg ha, ← lowerCut_mul_nonneg ha hn hm, neg_mul_neg]

theorem lowerCut_inv (ha : NaturalsUnbounded F) (x : F) :
    lowerCut x⁻¹ = cutInv (lowerCut x) := by
  have hp : cutZero ⊂ lowerCut x ↔ 0 < x := by
    rw [← lowerCut_zero F, Set.ssubset_def, lowerCut_subset_iff ha,
      lowerCut_subset_iff ha, lt_iff_le_not_ge]
  have ne (h : x ≠ 0) : lowerCut x ≠ cutZero := by
    rw [← lowerCut_zero F]
    intro e
    exact h (le_antisymm ((lowerCut_subset_iff ha _ _).mp e.subset)
      ((lowerCut_subset_iff ha _ _).mp e.symm.subset))
  unfold cutInv
  rcases lt_trichotomy x 0 with h|h|h
  · rw [ite_eq_right (ne h.ne), ite_eq_right (mt hp.mp h.not_gt), ← lowerCut_neg ha,
      ← lowerCut_one_div_pos ha (neg_pos.mpr h), ← lowerCut_neg ha, one_div, inv_neg, neg_neg]
  · simp [h, lowerCut_zero F]
  · rw [ite_eq_right (ne h.ne'), ite_eq_left (hp.mpr h), ← lowerCut_one_div_pos ha h, one_div]

private theorem comparison [Field D]
    (add : ∀ A B : D, (A + B).val = cutAdd A.val B.val)
    (mul : ∀ A B : D, (A * B).val = cutMul A.val B.val)
    (ha : NaturalsUnbounded F) (hs : HasSuprema F) :
    ∃ e : F ≃+*o D, ∀ x, (e x).val = lowerCut x := by
  obtain ⟨e, he⟩ := cutEquiv ha hs
  refine ⟨{ toEquiv := e, map_add' := ?_, map_mul' := ?_, map_le_map_iff' := ?_ }, he⟩
  · intro x y
    apply Subtype.ext
    change (e (x * y)).val = (e x * e y).val
    rw [he, mul, he, he, lowerCut_mul ha]
  · intro x y
    apply Subtype.ext
    change (e (x + y)).val = (e x + e y).val
    rw [he, add, he, he, lowerCut_add ha]
  · intro x y
    change (e x).val ⊆ (e y).val ↔ x ≤ y
    rw [he, he, lowerCut_subset_iff ha]

private noncomputable abbrev inclusionOrder : LinearOrder D where
  toPartialOrder := inferInstance
  le_total := CutOrder.cutInclusionLinear.total
  toDecidableLE := fun _ _ => Classical.propDecidable _

private theorem assemble [f : Field D] (E : ℝ ≃+* D)
    (he : ∀ x, (E x).val = lowerCut x) : Specs.dedekind_model.{u} := by
  let : LinearOrder D := inclusionOrder
  have ha := CauchyClasses.archimedean_field.2
  have leE {A B : D} : E.symm A ≤ E.symm B ↔ A ≤ B := by
    rw [← lowerCut_subset_iff ha, ← he, ← he, E.apply_symm_apply, E.apply_symm_apply]
    rfl
  have ltE {A B : D} : E.symm A < E.symm B ↔ A < B := by
    rw [lt_iff_le_not_ge, leE, leE, ← lt_iff_le_not_ge]
  let ord : IsStrictOrderedRing D :=
    Function.Injective.isStrictOrderedRing E.symm (map_zero _) (map_one _)
      (map_add _) (map_mul _) leE ltE
  have add (A B : D) : (A + B).val = cutAdd A.val B.val := by
    obtain ⟨x, rfl⟩ := E.surjective A
    obtain ⟨y, rfl⟩ := E.surjective B
    rw [← map_add, he, he, he, lowerCut_add ha]
  have mul (A B : D) : (A * B).val = cutMul A.val B.val := by
    obtain ⟨x, rfl⟩ := E.surjective A
    obtain ⟨y, rfl⟩ := E.surjective B
    rw [← map_mul, he, he, he, lowerCut_mul ha]
  refine ⟨f, inclusionOrder, ord, fun _ _ => Iff.rfl, ?_, CutOrder.cutUnionLUB,
    ?_, ?_, @Rat.cast_strictMono D f inclusionOrder ord, ?_, add, ?_, mul, ?_,
    comparison add mul ha D02_03.has_suprema, fun F _ _ _ => comparison add mul⟩
  · intro S hn hb
    obtain ⟨U, _, hU⟩ := CutOrder.cutUnionLUB S hn hb
    exact ⟨U, hU⟩
  · rw [← map_zero E, he, lowerCut_zero]
  · rw [← map_one E, he, lowerCut_one]
  · intro r
    rw [← map_ratCast E, he, lowerCut_rat]
  · intro A
    obtain ⟨x, rfl⟩ := E.surjective A
    rw [← map_neg, he, he, lowerCut_neg ha]
  · intro A
    obtain ⟨x, rfl⟩ := E.surjective A
    rw [← map_inv₀, he, he, lowerCut_inv ha]

theorem dedekind_model : Specs.dedekind_model.{u} := by
  obtain ⟨e, he⟩ := cutEquiv CauchyClasses.archimedean_field.2 D02_03.has_suprema
  let : Field D := e.symm.field
  exact assemble e.symm.ringEquiv.symm he

end JointFoundations.FND01.D02_04
