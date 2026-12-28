import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticeAxioms
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic

universe u v
namespace JointFoundations.FND07

theorem allMeetsOfAllJoins {P : Type u} [PartialOrder P]
    (h : ∀ S : Set P, ∃ x, IsJoin S x) (A : Set P) :
    ∃ x, IsJoin (lowerBounds A) x ∧ IsMeet A x := by
  obtain ⟨x, hx⟩ := h (lowerBounds A)
  exact ⟨x, hx, isLUB_lowerBounds.mp hx⟩

theorem allJoinsOfAllMeets {P : Type u} [PartialOrder P]
    (h : ∀ S : Set P, ∃ x, IsMeet S x) (A : Set P) :
    ∃ x, IsMeet (upperBounds A) x ∧ IsJoin A x := by
  obtain ⟨x, hx⟩ := h (upperBounds A)
  exact ⟨x, hx, isGLB_upperBounds.mp hx⟩

theorem indexedLatticeBounds {L : Type u} [CompleteLattice L] {ι : Sort v} (f : ι → L) (b : L) :
    (iSup f ≤ b ↔ ∀ i, f i ≤ b) ∧ (b ≤ iInf f ↔ ∀ i, b ≤ f i) := by
  exact ⟨iSup_le_iff, le_iInf_iff⟩

theorem emptyLatticeBounds {L : Type u} [CompleteLattice L] :
    sSup (∅ : Set L) = ⊥ ∧ sInf (∅ : Set L) = ⊤ := by
  exact ⟨le_bot_iff.mp (sSup_le fun _ hx => hx.elim),
    top_le_iff.mp (le_sInf fun _ hx => hx.elim)⟩

theorem closedIntervalCompleteness {L : Type u} [CompleteLattice L] {a b : L} (hab : a ≤ b) :
    letI : Fact (a ≤ b) := ⟨hab⟩
    (∀ S : Set (Set.Icc a b), IsJoin S (sSup S) ∧ IsMeet S (sInf S)) ∧
    (∀ S : Set (Set.Icc a b), S.Nonempty →
      (sSup S).val = sSup (Subtype.val '' S) ∧
      (sInf S).val = sInf (Subtype.val '' S)) ∧
    (sSup (∅ : Set (Set.Icc a b))).val = a ∧
    (sInf (∅ : Set (Set.Icc a b))).val = b := by
  let : Fact (a ≤ b) := ⟨hab⟩
  obtain ⟨hbot, htop⟩ := emptyLatticeBounds (L := Set.Icc a b)
  exact ⟨fun S => ⟨isLUB_sSup S, isGLB_sInf S⟩,
    fun _ hS => ⟨Set.Icc.coe_sSup hab hS, Set.Icc.coe_sInf hab hS⟩,
    congrArg Subtype.val hbot, congrArg Subtype.val htop⟩

end JointFoundations.FND07
