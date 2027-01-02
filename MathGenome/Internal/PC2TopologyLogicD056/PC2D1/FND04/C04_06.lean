import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SmallFamily

universe u
namespace PC2D1.FND04.C04_06
open SetFamilies SetTrees ZFSet

theorem finiteData : Expected.finiteData.{u} := by
  intro κ h U one
  obtain ⟨_, he, _, ops⟩ := SmallFamily.closure κ h
  have single : ∀ x ∈ U, ({x} : ZFSet) ∈ U :=
    fun x hx => ((ops x hx).2.2.2.2 _ he).1
  have ho : one ∈ U := single _ he
  refine ⟨ho, ?_, ?_⟩
  · intro A ha D hd
    have hl := ((ops one ho).2.2.2.2 A ha).2.2.2
    have hr := ((ops _ (single _ ho)).2.2.2.2 D hd).2.2.2
    exact ((ops _ hl).2.2.2.2 _ hr).2.1
  · intro A _ a b
    split
    · exact ho
    · exact he

theorem trees : Expected.trees.{u} := by
  intro κ h U A ha B hb words
  obtain ⟨_, _, hn, ops⟩ := SmallFamily.closure κ h
  have he := (SmallFamily.families κ h A ha B hb).2.2.2.1
  have bound : ∀ x ∈ U, ∀ y ∈ U, powerset (prod x y) ∈ U :=
    fun x hx y hy => (ops _ (((ops x hx).2.2.2.2 y hy).2.2.2)).2.1
  have hw : words ⊆ powerset (prod Ordinal.omega0.toZFSet (extend B)) := by
    intro z hz
    obtain ⟨w, rfl⟩ := ZFSet.mem_range.mp hz
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp
    exact pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Ordinal.natCast_lt_omega0 i.val), (w.get i).property⟩
  have hwords := mem_vonNeumann_of_subset hw (bound _ hn _ he)
  have ht : W B ⊆ powerset (prod words A) := by
    intro z hz
    obtain ⟨t, rfl⟩ := ZFSet.mem_range.mp hz
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hp
    exact pair_mem_prod.mpr ⟨mem_range_self (f := wordCode B) q.val.1, q.val.2.property⟩
  exact ⟨hw, hwords, ht, mem_vonNeumann_of_subset ht (bound _ hwords _ ha)⟩

theorem rankClosure : Expected.rankClosure.{u} :=
  ⟨SmallFamily.closure, SmallFamily.families, finiteData, trees⟩

end PC2D1.FND04.C04_06
