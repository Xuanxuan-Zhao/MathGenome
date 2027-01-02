import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MaxModal

namespace PC2D1.FND04.Modal

open Formula
variable {E Γ : Set Formula}

theorem canonicalExtension (h : Consistent E Γ) :
    ∃ w : CanonicalWorld E, Γ ⊆ w.val := by
  obtain ⟨Δ, inc, hm⟩ := extendMaximal h
  exact ⟨⟨Δ, hm⟩, inc⟩

theorem canonicalNonempty (h : Consistent E ∅) : Nonempty (CanonicalWorld E) := by
  obtain ⟨w, _⟩ := canonicalExtension h
  exact ⟨w⟩

theorem box_of_contents (w : CanonicalWorld E) {A : Formula}
    (d : LocalProof E (boxContents w.val) A) : A.box ∈ w.val := by
  apply closed w.property
  apply (boxPremises d).weaken
  rintro _ ⟨B, hB, rfl⟩
  exact hB

theorem canonicalSuccessor (w : CanonicalWorld E) (A : Formula) (h : A.dia ∈ w.val) :
    ∃ v : CanonicalWorld E, canonicalRel w v ∧ A ∈ v.val := by
  have c : Consistent E (insert A (boxContents w.val)) := by
    intro bad
    have t : TheoremProof E (.imp (.imp A .bot) (.neg A)) :=
      .boolean (.imp (.imp (.atom 0) .bot) (.neg (.atom 0)))
        ⟨rfl, fun _ f x => f x⟩ (fun _ => A)
    exact (w.property.neg_mem A.neg.box).mp h
      (box_of_contents w (.mp (.thm t) (deduction.mp bad)))
  obtain ⟨v, inc⟩ := canonicalExtension c
  exact ⟨v, (Set.subset_insert _ _).trans inc, inc (Set.mem_insert _ _)⟩

theorem canonicalBox (w : CanonicalWorld E) (A : Formula) :
    A.box ∈ w.val ↔ ∀ v : CanonicalWorld E, canonicalRel w v → A ∈ v.val := by
  constructor
  · exact fun h _ r => r (show A ∈ boxContents w.val from h)
  intro all
  by_contra missing
  have dia : A.neg.dia ∈ w.val := by
    apply (w.property.neg_mem A.neg.neg.box).mpr
    intro dbl
    have t : TheoremProof E (.imp A.neg.neg A) :=
      .boolean (.imp (.neg (.neg (.atom 0))) (.atom 0))
        ⟨rfl, fun _ => Classical.byContradiction⟩ (fun _ => A)
    exact missing (box_of_contents w (.mp (.thm t) (.hyp dbl)))
  obtain ⟨v, r, n⟩ := canonicalSuccessor w A.neg dia
  exact (v.property.neg_mem A).mp n (all v r)

theorem canonicalTruth (hn : Nonempty (CanonicalWorld E)) (w : CanonicalWorld E)
    (A : Formula) : (canonicalModel E hn).Sat w A ↔ A ∈ w.val := by
  induction A generalizing w with
  | atom p => erw [Model.Sat]; exact Iff.rfl
  | bot => erw [Model.Sat]; exact iff_of_false id (booleanMembership w.property).1
  | top => erw [Model.Sat]; exact iff_of_true trivial (booleanMembership w.property).2.1
  | neg A i => erw [Model.Sat, w.property.neg_mem, i w]
  | conj A B i j => erw [Model.Sat, w.property.conj_mem, i w, j w]
  | disj A B i j => erw [Model.Sat, w.property.disj_mem, i w, j w]
  | imp A B i j => erw [Model.Sat, w.property.imp_mem, i w, j w]
  | iff A B i j => erw [Model.Sat, w.property.iff_mem, i w, j w]
  | box A i =>
    erw [Model.Sat, canonicalBox]
    exact ⟨fun h v r => (i v).mp (h v r), fun h v r => (i v).mpr (h v r)⟩

end PC2D1.FND04.Modal
