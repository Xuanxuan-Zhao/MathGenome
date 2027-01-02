import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelSyntax

namespace PC2D1.FND05.BorelSyntax.Impl
open SequenceTrees
noncomputable section

abbrev Label := @BorelSyntax.Label
abbrev dual := @BorelSyntax.dual
abbrev encode := @BorelSyntax.encode
abbrev SyntaxTree := @BorelSyntax.SyntaxTree
abbrev operation := @BorelSyntax.operation
abbrev LabelsRecursive := @BorelSyntax.LabelsRecursive
abbrev Valid := @BorelSyntax.Valid
abbrev Code := @BorelSyntax.Code
abbrev complement := @BorelSyntax.complement
abbrev rule := @BorelSyntax.rule
abbrev Assignment := @BorelSyntax.Assignment
abbrev denotes := @BorelSyntax.denotes

theorem validComplement : Expected.validComplement := by
  intro z C h
  obtain ⟨hr, hw, ht, ⟨b, e, he⟩, hop⟩ := h
  refine ⟨hr, hw, ht, ⟨!b, e, ?_⟩, ?_⟩
  · intro s hs
    have eq : BorelSyntax.encode (!b) (BorelSyntax.dual (C.label s)) =
        BorelSyntax.encode b (C.label s) := by cases b <;> cases C.label s <;> rfl
    change BorelSyntax.encode (!b) (BorelSyntax.dual (C.label s)) ∈ _
    rw [eq]
    exact he s hs
  · intro s i hi
    have h := hop s i hi
    change BorelSyntax.operation (BorelSyntax.dual (C.label s))
    revert h
    cases C.label s <;> exact id

theorem dualAssignment : Expected.dualAssignment := by
  rintro C x A ⟨_, ha⟩
  refine ⟨fun _ h => h.1, ?_⟩
  intro s hs
  change s ∈ C.tree.val \ A ↔ BorelSyntax.rule C.tree x (C.tree.val \ A) s
    (BorelSyntax.dual (C.label s))
  change s ∈ C.tree.val at hs
  rw [Set.mem_sdiff, and_iff_right hs, ha s hs]
  cases C.label s <;> simp [BorelSyntax.dual, BorelSyntax.rule]
  all_goals grind

theorem emptyOps : Expected.emptyOps := by
  intro T x A s h
  exact ⟨fun ⟨i, hi, _⟩ => h i hi, fun i hi => (h i hi).elim⟩

end
end PC2D1.FND05.BorelSyntax.Impl
