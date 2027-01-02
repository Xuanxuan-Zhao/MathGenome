import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G4_2
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Separation
open scoped Uniformity Topology
universe u
namespace PC2D1.TOP01.G4_2

theorem mem_relComp :
  ∀ {Y : Type u} [UniformSpace Y] (D E : Set (Y × Y)) (x z : Y),
    (x, z) ∈ relComp D E ↔ ∃ y, (x, y) ∈ D ∧ (y, z) ∈ E := by
  intros
  rfl

theorem symmetric_square :
  ∀ {Y : Type u} [UniformSpace Y] {E : Set (Y × Y)}, E ∈ 𝓤 Y →
    ∃ D ∈ 𝓤 Y, SetRel.IsSymm D ∧ relComp D D ⊆ E := by
  intro Y _ E hE
  exact comp_symm_mem_uniformity_sets hE

theorem symmetric_cube :
  ∀ {Y : Type u} [UniformSpace Y] {E : Set (Y × Y)}, E ∈ 𝓤 Y →
    ∃ D ∈ 𝓤 Y, SetRel.IsSymm D ∧ relComp (relComp D D) D ⊆ E := by
  intro Y _ E hE
  exact comp_comp_symm_mem_uniformity_sets hE

theorem mem_nhds_iff_relBall :
  ∀ {Y : Type u} [UniformSpace Y] (y : Y) (S : Set Y),
    S ∈ 𝓝 y ↔ ∃ E ∈ 𝓤 Y, relBall E y ⊆ S := by
  intro Y _ y S
  exact UniformSpace.mem_nhds_iff

theorem relBall_mem_nhds :
  ∀ {Y : Type u} [UniformSpace Y] (y : Y) {E : Set (Y × Y)},
    E ∈ 𝓤 Y → relBall E y ∈ 𝓝 y := by
  intro Y _ y E hE
  exact UniformSpace.ball_mem_nhds y hE

theorem isOpen_iff_relBall :
  ∀ {Y : Type u} [UniformSpace Y] (O : Set Y),
    IsOpen O ↔ ∀ y ∈ O, ∃ E ∈ 𝓤 Y, relBall E y ⊆ O := by
  intro Y _ O
  exact isOpen_iff_ball_subset

theorem t2_iff_diagonal :
  ∀ {Y : Type u} [UniformSpace Y],
    T2Space Y ↔ ⋂₀ (𝓤 Y).sets = Set.diagonal Y := by
  intro Y _
  constructor
  · intro h
    exact t0Space_iff_ker_uniformity.mp (inferInstance : T0Space Y)
  · intro h
    letI : T0Space Y := t0Space_iff_ker_uniformity.mpr h
    infer_instance

theorem closure_subset_cube :
  ∀ {Y : Type u} [UniformSpace Y] {V : Set (Y × Y)},
    V ∈ 𝓤 Y → SetRel.IsSymm V → closure V ⊆ relComp (relComp V V) V := by
  intro Y _ V hV hs
  rw [closure_eq_uniformity]
  exact Set.iInter_subset_of_subset V (Set.iInter_subset _ ⟨hV, hs⟩)

theorem compact_tube :
  ∀ {Y : Type u} [UniformSpace Y] {L O : Set Y},
    IsCompact L → IsOpen O → L ⊆ O → ∃ D ∈ 𝓤 Y, SetRel.IsSymm D ∧ relImage D L ⊆ O := by
  intro Y _ L O hL hO hLO
  obtain ⟨D, ⟨hD, hs⟩, hsub⟩ :=
    (hL.nhdsSet_basis_uniformity UniformSpace.hasBasis_symmetric).mem_iff.mp
      (hO.mem_nhdsSet.mpr hLO)
  exact ⟨D, hD, hs, hsub⟩

end PC2D1.TOP01.G4_2
