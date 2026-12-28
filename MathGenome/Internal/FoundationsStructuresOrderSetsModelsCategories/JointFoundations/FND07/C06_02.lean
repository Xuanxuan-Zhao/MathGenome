import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottData

namespace JointFoundations.FND07

universe u v
variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

theorem dir_image_of_monotone {f : P → Q} (hf : Monotone f)
    {D : Set P} (hD : Dir D) : Dir (f '' D) :=
  ⟨hD.1.image f, directedOn_image.mpr (hD.2.mono @hf)⟩

/-- Directed joins are expressed by their universal property, without choosing
a supremum operation on arbitrary subsets of a dcpo. -/
theorem continuous_scott_iff (_hP : IsDcpo P) (hQ : IsDcpo Q) (f : P → Q) :
    @Continuous P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) f ↔
      Monotone f ∧ ∀ D : Set P, Dir D →
        ∀ x : P, IsJoin D x → ∀ y : Q, IsJoin (f '' D) y → f x = y := by
  let := Topology.scott P Set.univ
  let := Topology.scott Q Set.univ
  let : Topology.IsScott P Set.univ := ⟨rfl⟩
  let : Topology.IsScott Q Set.univ := ⟨rfl⟩
  have bridge : ScottContinuous f ↔ Continuous f :=
    scottContinuousOn_univ.symm.trans
      (Topology.IsScott.scottContinuousOn_iff_continuous (D := Set.univ)
        (fun _ _ _ => Set.mem_univ _))
  refine bridge.symm.trans ?_
  constructor
  · intro hf
    exact ⟨hf.monotone, fun _ hD _ hx _ hy => (hf hD.1 hD.2 hx).unique hy⟩
  · rintro ⟨hm, heq⟩ D hn hd x hx
    have hD : Dir D := ⟨hn, hd⟩
    obtain ⟨y, hy⟩ := hQ _ (dir_image_of_monotone hm hD)
    rw [heq D hD x hx y hy]
    exact hy

end JointFoundations.FND07
