import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_1

universe u

namespace PC2D1.TOP01

variable {X : Type u}

theorem ultraFamily_extension (A : Set (Set X)) (hA : hasFIP A) :
    ∃ F : Set (Set X), ultraFamily F ∧ A ⊆ F := by
  obtain ⟨U, hU, hAU⟩ :=
    D10Topology.Ch05.fip_ultrafilter_extension A ((hasFIP_iff A).mp hA)
  exact ⟨U.sets, (ultraFamily_sets U).mpr hU, hAU⟩

theorem ultraFamily_decision (F : Set (Set X)) (hF : ultraFamily F) (A : Set X) :
    (A ∈ F ∨ Aᶜ ∈ F) ∧ ¬ (A ∈ F ∧ Aᶜ ∈ F) := by
  obtain ⟨U, ⟨rfl, hU⟩, _⟩ := (properFamily_iff_filter F).mp hF.1
  exact (D10Topology.Ch05.ultrafilter_alternative U hU).mp ((ultraFamily_sets U).mp hF) A

end PC2D1.TOP01
