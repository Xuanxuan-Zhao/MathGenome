import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.WayBelow
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Directed

universe u

namespace JointFoundations.FND07

variable {P : Type u} [PartialOrder P]

theorem le_of_wayBelow (_hP : IsDcpo P) {a x : P} (h : WayBelow a x) : a ≤ x := by
  have hd : Dir ({x} : Set P) := ⟨Set.singleton_nonempty x, directedOn_singleton x⟩
  obtain ⟨d, hdmem, had⟩ := h {x} hd x isLUB_singleton le_rfl
  exact (Set.mem_singleton_iff.mp hdmem) ▸ had

theorem wayBelow_mono (_hP : IsDcpo P) {l a x v : P}
    (hla : l ≤ a) (h : WayBelow a x) (hxv : x ≤ v) : WayBelow l v := by
  intro D hD s hs hvs
  obtain ⟨d, hd, had⟩ := h D hD s hs (hxv.trans hvs)
  exact ⟨d, hd, hla.trans had⟩

end JointFoundations.FND07
