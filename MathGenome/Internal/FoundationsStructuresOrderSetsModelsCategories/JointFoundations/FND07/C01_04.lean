import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.MacNeille
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CutExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_01

universe u v
namespace JointFoundations.FND07

theorem macNeille_completion :
  ∀ (P : Type u) [PartialOrder P],
    (∀ S : Set (MacNeille P), (sInf S).val = ⋂₀ (Subtype.val '' S) ∧
      (sSup S).val = cutClosure P (⋃₀ (Subtype.val '' S))) ∧
    (∀ p : P, (principalCut P p).val = principalLower p) ∧
    (∀ (A : Set P) (s : P),
      (IsJoin A s → IsJoin (principalCut P '' A) (principalCut P s)) ∧
      (IsMeet A s → IsMeet (principalCut P '' A) (principalCut P s))) ∧
    (∀ C : MacNeille P,
      sSup (principalCut P '' {p | principalCut P p ≤ C}) = C ∧
      sInf (principalCut P '' {p | C ≤ principalCut P p}) = C) := by
  intro P _
  exact ⟨fun S => ⟨cut_sInf S, cut_sSup S⟩, fun _ => rfl,
    fun _ _ => ⟨principalCut_join, principalCut_meet⟩,
    fun C => ⟨cut_join_dense C, cut_meet_dense C⟩⟩

variable {P : Type u} {K : Type v} [PartialOrder P] [CompleteLattice K]

private theorem principalCut_eq_closed (p : P) :
    principalCut P p = (cutClosure P).toCloseds (principalLower p) :=
  Subtype.ext (principalLower_fixed p).2.symm

theorem macNeille_extension (e : P ↪o K) :
    ∃ F : MacNeille P ↪o K,
      (∀ C, F C = sSup (e '' C.val)) ∧ (∀ p, F (principalCut P p) = e p) := by
  obtain ⟨F, hF, hp, _⟩ := exists_cutExtension e
  refine ⟨F, hF, fun p => ?_⟩
  rw [principalCut_eq_closed]
  exact hp p

theorem macNeille_iso_apply (e : P ↪o K) (G : MacNeille P ≃o K)
    (hG : ∀ p, G (principalCut P p) = e p) (C : MacNeille P) :
    G C = sSup (e '' C.val) := by
  have hj : IsJoin (principalCut P '' C.val) C := by
    have hs : C.val = {p | principalCut P p ≤ C} :=
      Set.ext fun p => (principalCut_le_iff C p).symm
    rw [hs]
    have h := isLUB_sSup (principalCut P '' {p | principalCut P p ≤ C})
    rw [cut_join_dense C] at h
    exact h
  have h := orderIso_image_isJoin G hj
  rw [Set.image_image, show (fun p => G (principalCut P p)) = ⇑e from funext hG] at h
  exact h.unique (isLUB_sSup _)

theorem macNeille_unique (e : P ↪o K)
    (hj : ∀ x : K, sSup (e '' {p | e p ≤ x}) = x)
    (hm : ∀ x : K, sInf (e '' {p | x ≤ e p}) = x) :
    ∃! F : MacNeille P ≃o K, ∀ p, F (principalCut P p) = e p := by
  obtain ⟨F, hF, hp, hd⟩ := exists_cutExtension e
  refine ⟨OrderIso.ofSurjective F (hd hj hm).1, ?_, ?_⟩
  · intro p
    rw [principalCut_eq_closed]
    exact hp p
  intro G hG
  apply OrderIso.ext
  funext C
  exact (macNeille_iso_apply e G hG C).trans (hF C).symm

end JointFoundations.FND07
