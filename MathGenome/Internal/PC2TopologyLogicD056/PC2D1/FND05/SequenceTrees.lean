import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND05.SequenceTrees
universe u v

/- Transparent bindings to the shared definitions. Downstream modules can use
the canonical names directly from Specs. -/
namespace Realization
abbrev Word := @PC2D1.FND05.SequenceTrees.Word.{u}
abbrev Stream := @PC2D1.FND05.SequenceTrees.Stream.{u}
abbrev Baire := @PC2D1.FND05.SequenceTrees.Baire
abbrev Cantor := @PC2D1.FND05.SequenceTrees.Cantor
abbrev initial := @PC2D1.FND05.SequenceTrees.initial.{u}
abbrev cylinder := @PC2D1.FND05.SequenceTrees.cylinder.{u}
abbrev IsTree := @PC2D1.FND05.SequenceTrees.IsTree.{u}
abbrev Tree := @PC2D1.FND05.SequenceTrees.Tree.{u}
abbrev body := @PC2D1.FND05.SequenceTrees.body.{u}
abbrev sync := @PC2D1.FND05.SequenceTrees.sync.{u, v}
abbrev projection := @PC2D1.FND05.SequenceTrees.projection.{u, v}
end Realization

@[simp] theorem length_initial {α : Type u} (x : Stream α) (n : ℕ) :
    (initial x n).length = n := List.length_ofFn

theorem cylinder_initial {α : Type u} (x : Stream α) (n : ℕ) :
    cylinder (initial x n) = PiNat.cylinder x n := by
  ext y
  change initial y (initial x n).length = initial x n ↔ _
  rw [length_initial, PiNat.mem_cylinder_iff]
  unfold initial
  rw [List.ofFn_inj]
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.isLt⟩

theorem mem_projection {α : Type u} {β : Type v} (T : Tree (α × β)) (x : Stream α) :
    x ∈ projection T ↔ ∃ y : Stream β, ∀ n : ℕ,
      (List.ofFn fun i : Fin n => (x i.val, y i.val)) ∈ T.val :=
  Iff.rfl

end PC2D1.FND05.SequenceTrees
