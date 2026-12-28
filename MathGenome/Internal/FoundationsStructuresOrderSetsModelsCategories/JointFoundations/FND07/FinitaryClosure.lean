import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ClosedElements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.WayBelow
import Mathlib.Data.Set.Finite.Basic

namespace JointFoundations.FND07
universe u
variable {X : Type u} (c : ClosureOperator (Set X))

private theorem finite_in_directed_union (D : Set c.Closeds) (hd : Dir D)
    (F : Set X) (hf : F.Finite) (hs : F ⊆ ⋃₀ (Subtype.val '' D)) :
    ∃ B ∈ D, F ⊆ B.val := by
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨B, hb⟩ := hd.1
    exact ⟨B, hb, Set.empty_subset _⟩
  | @insert x F _ _ ih =>
    obtain ⟨hx, hF⟩ := Set.insert_subset_iff.mp hs
    obtain ⟨_, ⟨A, ha, rfl⟩, hxa⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B, hb, hfb⟩ := ih hF
    obtain ⟨C, hc, hac, hbc⟩ := hd.2 A ha B hb
    exact ⟨C, hc, Set.insert_subset_iff.mpr ⟨hac hxa, fun _ hy => hbc (hfb hy)⟩⟩

private def finiteParts (C : c.Closeds) : Set c.Closeds :=
  {B | ∃ F : Set X, F.Finite ∧ F ⊆ C.val ∧ c.toCloseds F = B}

private theorem finiteParts_join (C : c.Closeds) :
    Dir (finiteParts c C) ∧ IsJoin (finiteParts c C) C := by
  constructor
  · refine ⟨⟨_, ∅, Set.finite_empty, Set.empty_subset _, rfl⟩, ?_⟩
    rintro _ ⟨F, hf, hfc, rfl⟩ _ ⟨G, hg, hgc, rfl⟩
    exact ⟨_, ⟨F ∪ G, hf.union hg, Set.union_subset hfc hgc, rfl⟩,
      c.monotone Set.subset_union_left, c.monotone Set.subset_union_right⟩
  · constructor
    · rintro _ ⟨F, _, hfc, rfl⟩
      exact (closureAdjunction c F C).mpr hfc
    · intro B hb x hx
      have h : c.toCloseds {x} ≤ B :=
        hb ⟨{x}, Set.finite_singleton x, Set.singleton_subset_iff.mpr hx, rfl⟩
      exact Set.singleton_subset_iff.mp ((closureAdjunction c _ B).mp h)

theorem finitaryClosure
    (hp : ∀ D : Set (Set X), Dir D → c (⋃₀ D) = ⋃₀ (c '' D)) :
    (∀ D : Set c.Closeds, Dir D → (sSup D).val = ⋃₀ (Subtype.val '' D)) ∧
    (∀ C : c.Closeds, OrderCompact C ↔ ∃ F : Set X, F.Finite ∧ c F = C.val) ∧
    IsAlgebraicDcpo c.Closeds := by
  have hu (D : Set c.Closeds) (hd : Dir D) :
      (sSup D).val = ⋃₀ (Subtype.val '' D) := by
    have hi : Dir (Subtype.val '' D) := by
      refine ⟨hd.1.image _, ?_⟩
      rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩
      obtain ⟨C, hc, hac, hbc⟩ := hd.2 A ha B hb
      exact ⟨_, ⟨C, hc, rfl⟩, hac, hbc⟩
    rw [closedSup]
    change c (⋃₀ (Subtype.val '' D)) = _
    rw [hp _ hi, Set.image_image]
    have he : (fun B : c.Closeds => c B.val) = Subtype.val :=
      funext fun B => c.isClosed_iff.mp B.property
    rw [he]
  have hk (C : c.Closeds) :
      OrderCompact C ↔ ∃ F : Set X, F.Finite ∧ c F = C.val := by
    constructor
    · intro h
      obtain ⟨hd, hj⟩ := finiteParts_join c C
      obtain ⟨B, hb, hcb⟩ := h _ hd C hj le_rfl
      have he := le_antisymm (hj.1 hb) hcb
      obtain ⟨F, hf, _, hF⟩ := hb
      exact ⟨F, hf, congrArg Subtype.val (hF.trans he)⟩
    · rintro ⟨F, hf, he⟩ D hd s hj hcs
      have hs : F ⊆ ⋃₀ (Subtype.val '' D) := by
        rw [← hu D hd, (isLUB_sSup D).unique hj]
        exact le_trans (c.le_closure F) (le_trans he.le hcs)
      obtain ⟨B, hb, hfb⟩ := finite_in_directed_union c D hd F hf hs
      exact ⟨B, hb, Set.Subset.trans he.ge (c.closure_min hfb B.property)⟩
  refine ⟨hu, hk, fun D _ => ⟨_, isLUB_sSup D⟩, ?_⟩
  intro C
  have he : compactBelow C = finiteParts c C := by
    ext B
    constructor
    · rintro ⟨hb, hbc⟩
      obtain ⟨F, hf, hF⟩ := (hk B).mp hb
      exact ⟨F, hf, le_trans (c.le_closure F) (le_trans hF.le hbc), Subtype.ext hF⟩
    · rintro ⟨F, hf, hfc, rfl⟩
      exact ⟨(hk _).mpr ⟨F, hf, rfl⟩, (closureAdjunction c F C).mpr hfc⟩
  change Dir (compactBelow C) ∧ IsJoin (compactBelow C) C
  rw [he]
  exact finiteParts_join c C

end JointFoundations.FND07
