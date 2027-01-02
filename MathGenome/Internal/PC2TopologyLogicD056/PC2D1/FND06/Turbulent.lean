import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Turbulent

namespace PC2D1.FND06.Turbulent
universe u v

namespace Realization
abbrev localOrbit := @PC2D1.FND06.Turbulent.localOrbit.{u,v}
abbrev IsTurbulent := @PC2D1.FND06.Turbulent.IsTurbulent.{u,v}
end Realization

variable {G : Type u} {X : Type v} [Group G] [MulAction G X]
  {x y : X} {U : Set X} {V : Set G}

theorem self_mem_localOrbit (hx : x ∈ U) : x ∈ localOrbit x U V :=
  ⟨hx, .refl⟩

theorem smul_mem_localOrbit (hy : y ∈ localOrbit x U V) {g : G}
    (hg : g ∈ V) (hu : g • y ∈ U) : g • y ∈ localOrbit x U V :=
  ⟨hy.1, hy.2.tail ⟨hu, g, hg, rfl⟩⟩

theorem localOrbit_subset : localOrbit x U V ⊆ U := by
  rintro z ⟨hx, h⟩
  cases h with
  | refl => exact hx
  | tail _ step => exact step.1

end PC2D1.FND06.Turbulent
