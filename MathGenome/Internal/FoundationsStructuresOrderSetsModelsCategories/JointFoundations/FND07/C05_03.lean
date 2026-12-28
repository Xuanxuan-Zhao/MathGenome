import Mathlib.Algebra.Order.Group.PosPart

namespace JointFoundations.FND07

universe u

theorem latticeOrderedGroupIdentities :
  ∀ (G : Type u) [Lattice G] [AddCommGroup G] [AddLeftMono G],
    (∀ a b c : G, c + (a ⊓ b) = (c + a) ⊓ (c + b) ∧
      c + (a ⊔ b) = (c + a) ⊔ (c + b)) ∧
    (∀ a b : G, -(a ⊓ b) = (-a) ⊔ (-b) ∧ -(a ⊔ b) = (-a) ⊓ (-b)) ∧
    (∀ x : G, x = (x ⊔ 0) - ((-x) ⊔ 0) ∧ (x ⊔ 0) ⊓ ((-x) ⊔ 0) = 0) ∧
    (∀ a b : G, a + b = (a ⊔ b) + (a ⊓ b)) ∧
    (∀ a b t : G, 0 ≤ a → 0 ≤ b → 0 ≤ t → t ≤ a + b →
      ∃ t₁ t₂ : G, t = t₁ + t₂ ∧ 0 ≤ t₁ ∧ t₁ ≤ a ∧ 0 ≤ t₂ ∧ t₂ ≤ b) := by
  intro G _ _ _
  refine ⟨fun a b c => ⟨add_inf a b c, add_sup a b c⟩,
    fun a b => ⟨neg_inf a b, neg_sup a b⟩,
    fun x => ⟨(posPart_sub_negPart x).symm, posPart_inf_negPart_eq_zero x⟩,
    fun a b => (inf_add_sup a b).symm.trans (add_comm _ _), ?_⟩
  intro a b t ha hb ht h
  refine ⟨t ⊓ a, (t - a) ⊔ 0, ?_, le_inf ht ha, inf_le_right, le_sup_right,
    sup_le (sub_le_iff_le_add.mpr (h.trans_eq (add_comm a b))) hb⟩
  have rem : t - (t ⊓ a) = (t - a) ⊔ 0 := by
    rw [sub_inf, sub_self, sup_comm]
  rw [← rem, add_sub_cancel]

end JointFoundations.FND07
