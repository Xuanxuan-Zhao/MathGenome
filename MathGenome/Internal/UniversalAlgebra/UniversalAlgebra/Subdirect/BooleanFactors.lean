import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanFactors
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BooleanSignature
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification
import Mathlib.Order.Atoms
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.LatticeIntervals

namespace UniversalAlgebra

universe u v

variable {A : Type u} [BooleanAlgebra A]

/-- The principal interval below an element of a Boolean algebra, with its
endpoint as top and the complement taken relative to that endpoint. -/
@[instance_reducible] private def intervalBooleanAlgebra (e : A) : BooleanAlgebra (Set.Iic e) where
  __ := (inferInstance : DistribLattice (Set.Iic e))
  __ := (inferInstance : BoundedOrder (Set.Iic e))
  compl x := ⟨e ⊓ (x : A)ᶜ, inf_le_left⟩
  inf_compl_le_bot x := by
    change (x : A) ⊓ (e ⊓ (x : A)ᶜ) ≤ ⊥
    rw [inf_left_comm, inf_compl_eq_bot, inf_bot_eq]
  top_le_sup_compl x := by
    change e ≤ (x : A) ⊔ (e ⊓ (x : A)ᶜ)
    apply le_of_eq
    calc
      e = e ⊓ ((x : A) ⊔ (x : A)ᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (x : A) ⊔ (e ⊓ (x : A)ᶜ) := by rw [inf_sup_left, inf_eq_right.mpr x.property]
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- An order isomorphism of Boolean algebras preserves all five primitive operations. -/
private def booleanIsoOfOrderIso {B : Type v} [BooleanAlgebra B] (f : A ≃o B) :
    AlgIso (booleanOperations A) (booleanOperations B) where
  toEquiv := f.toEquiv
  map_op' σ x := by
    cases σ
    · exact map_inf f _ _
    · exact map_sup f _ _
    · exact map_compl' f _
    · exact map_bot f
    · exact map_top f

/-- The order isomorphism given by the two complementary principal intervals. -/
private def splitBooleanOrderIso (a : A) : A ≃o Set.Iic a × Set.Iic aᶜ where
  toFun x := (⟨x ⊓ a, inf_le_right⟩, ⟨x ⊓ aᶜ, inf_le_right⟩)
  invFun p := (p.1 : A) ⊔ (p.2 : A)
  left_inv x := sup_inf_inf_compl
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change ((p.1 : A) ⊔ (p.2 : A)) ⊓ a = (p.1 : A)
      have h : (p.2 : A) ⊓ a = ⊥ := by
        simpa only [compl_compl] using (disjoint_compl_right_iff.2 p.2.property).eq_bot
      rw [inf_sup_right, inf_eq_left.mpr p.1.property, h, sup_bot_eq]
    · change ((p.1 : A) ⊔ (p.2 : A)) ⊓ aᶜ = (p.2 : A)
      have h : (p.1 : A) ⊓ aᶜ = ⊥ := (disjoint_compl_right_iff.2 p.1.property).eq_bot
      rw [inf_sup_right, h, inf_eq_left.mpr p.2.property, bot_sup_eq]
  map_rel_iff' := by
    intro x y
    change (x ⊓ a ≤ y ⊓ a ∧ x ⊓ aᶜ ≤ y ⊓ aᶜ) ↔ x ≤ y
    constructor
    · rintro ⟨h₁, h₂⟩
      simpa only [sup_inf_inf_compl] using sup_le_sup h₁ h₂
    · intro h
      exact ⟨inf_le_inf_right _ h, inf_le_inf_right _ h⟩

/-- Meet with an element and its complement decomposes a Boolean algebra into
the product of the two relative Boolean algebras. -/
private def splitBooleanAlgebraIso (a : A) :
    AlgIso (booleanOperations A)
      ((@booleanOperations (Set.Iic a) (intervalBooleanAlgebra a)).binaryProduct
        (@booleanOperations (Set.Iic aᶜ) (intervalBooleanAlgebra aᶜ))) := by
  letI := intervalBooleanAlgebra a
  letI := intervalBooleanAlgebra aᶜ
  have h : booleanOperations (Set.Iic a × Set.Iic aᶜ) =
      (booleanOperations (Set.Iic a)).binaryProduct (booleanOperations (Set.Iic aᶜ)) := by
    change Algebra.mk _ = Algebra.mk _
    congr 1
    funext σ x
    cases σ <;> rfl
  exact h ▸ booleanIsoOfOrderIso (splitBooleanOrderIso a)

/-- Every directly indecomposable Boolean algebra is isomorphic to the
two-element algebra in the Boolean signature. -/
theorem boolean_iso_bool_of_directlyIndecomposable
    (h : (booleanOperations A).IsDirectlyIndecomposable) :
    Nonempty (AlgIso (booleanOperations A) boolAlgebra) := by
  classical
  have simple : IsSimpleOrder A := {
    toNontrivial := h.1
    eq_bot_or_eq_top := by
      intro a
      by_contra hn
      obtain ⟨hnBot, hnTop⟩ := not_or.mp hn
      have ha : (⊥ : A) < a := bot_lt_iff_ne_bot.mpr hnBot
      have hc : (⊥ : A) < aᶜ := bot_lt_iff_ne_bot.mpr (by simpa using hnTop)
      have leftNontrivial : Nontrivial (Set.Iic a) := ⟨⟨⊥, ⊤, fun e =>
        (ne_of_lt ha) (congrArg Subtype.val e)⟩⟩
      have rightNontrivial : Nontrivial (Set.Iic aᶜ) := ⟨⟨⊥, ⊤, fun e =>
        (ne_of_lt hc) (congrArg Subtype.val e)⟩⟩
      exact @h.2 _ _ leftNontrivial rightNontrivial _ _ ⟨splitBooleanAlgebraIso a⟩ }
  exact ⟨booleanIsoOfOrderIso (@IsSimpleOrder.orderIsoBool A _ _ _ simple)⟩

end UniversalAlgebra
