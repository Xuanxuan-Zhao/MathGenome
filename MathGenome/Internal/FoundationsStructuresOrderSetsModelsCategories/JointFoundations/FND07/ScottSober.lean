import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Sobriety

namespace JointFoundations.FND07

universe u

variable {P : Type u} [PartialOrder P]

/-- The union of the sets of approximants of points of F has a join generating F. -/
theorem scottIrreducibleJoin (hP : IsContinuousDcpo P) (F : Set P)
    (hF : @IsIrreducibleClosed P (Topology.scott P Set.univ) F) :
    let D := {a : P | ∃ y ∈ F, a ∈ wayBelowSet y}
    Dir D ∧ D ⊆ F ∧ ∃ z ∈ F, IsJoin D z ∧ F = principalLower z := by
  let := Topology.scott P Set.univ
  intro D
  obtain ⟨lower, closed⟩ := (scottClosed_iff hP.1 F).mp hF.1
  have sub : D ⊆ F := by
    rintro a ⟨y, hy, ha⟩
    exact lower ((hP.2 y).2.1 ha) hy
  have dir : Dir D := by
    constructor
    · obtain ⟨y, hy⟩ := hF.2.1
      obtain ⟨a, ha⟩ := (hP.2 y).1.1
      exact ⟨a, y, hy, ha⟩
    · rintro a ⟨x, hx, ha⟩ b ⟨w, hw, hb⟩
      obtain ⟨y, hy, hay, hby⟩ := hF.2.2 _ _
        (isOpen_wayAboveSet hP a) (isOpen_wayAboveSet hP b)
        ⟨x, hx, ha⟩ ⟨w, hw, hb⟩
      obtain ⟨c, hc, hac, hbc⟩ := (hP.2 y).1.2 a hay b hby
      exact ⟨c, ⟨y, hy, hc⟩, hac, hbc⟩
  obtain ⟨z, hz⟩ := hP.1 D dir
  have hzF := closed D sub dir z hz
  refine ⟨dir, sub, z, hzF, hz, Set.Subset.antisymm ?_ (lower.Iic_subset hzF)⟩
  intro y hy
  exact (hP.2 y).2.2 (show z ∈ upperBounds (wayBelowSet y) from
    fun _ ha => hz.1 ⟨y, hy, ha⟩)

theorem scottSober (hP : IsContinuousDcpo P) :
    @IsSober P (Topology.scott P Set.univ) := by
  let := Topology.scott P Set.univ
  intro F hF
  obtain ⟨_, _, z, _, _, he⟩ := scottIrreducibleJoin hP F hF
  refine ⟨z, (scottClosure_singleton hP.1 z).trans he.symm, ?_⟩
  intro x hx
  have eq : Set.Iic x = Set.Iic z := (scottClosure_singleton hP.1 x).symm.trans (hx.trans he)
  exact Set.Iic_injective eq

end JointFoundations.FND07
