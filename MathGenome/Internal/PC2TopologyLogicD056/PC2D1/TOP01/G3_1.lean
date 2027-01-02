import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_1

universe u

namespace PC2D1.TOP01.G3_1

abbrev Continuum (X : Type u) [TopologicalSpace X] : Prop := PC2D1.TOP01.Continuum X

abbrev Peano (X : Type u) [TopologicalSpace X] : Prop := PC2D1.TOP01.Peano X

theorem locallyConnectedSpace_iff_connectedOpenBasis (X : Type u) [TopologicalSpace X] :
    LocallyConnectedSpace X ↔
      TopologicalSpace.IsTopologicalBasis {s : Set X | IsOpen s ∧ IsConnected s} := by
  rw [locallyConnectedSpace_iff_hasBasis_isOpen_isConnected]
  constructor
  · intro h
    apply TopologicalSpace.IsTopologicalBasis.of_hasBasis_nhds
    intro x
    exact (h x).congr (by intro s; exact ⟨fun ⟨o, m, c⟩ => ⟨⟨o, c⟩, m⟩,
      fun ⟨⟨o, c⟩, m⟩ => ⟨o, m, c⟩⟩) (fun _ _ => rfl)
  · intro h x
    exact (h.nhds_hasBasis (a := x)).congr (by intro s; exact
      ⟨fun ⟨⟨o, c⟩, m⟩ => ⟨o, m, c⟩, fun ⟨o, m, c⟩ => ⟨⟨o, c⟩, m⟩⟩) (fun _ _ => rfl)

theorem path_iff {X : Type u} [TopologicalSpace X] (a b : X) (f : unitInterval → X) :
    (∃ γ : Path a b, (γ : unitInterval → X) = f) ↔
      Continuous f ∧ f 0 = a ∧ f 1 = b := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.continuous, γ.source, γ.target⟩
  · rintro ⟨hf, ha, hb⟩
    exact ⟨⟨⟨f, hf⟩, ha, hb⟩, rfl⟩

end PC2D1.TOP01.G3_1
