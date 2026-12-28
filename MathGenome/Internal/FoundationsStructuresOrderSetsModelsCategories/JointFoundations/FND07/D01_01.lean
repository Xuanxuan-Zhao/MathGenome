import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Interpolation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottData
import Mathlib.Topology.Bases

universe u

namespace JointFoundations.FND07

variable {P : Type u} [PartialOrder P]

theorem d01_wayBelow_le (hP : IsDcpo P) {a x : P} (ha : WayBelow a x) : a ≤ x :=
  le_of_wayBelow hP ha

theorem d01_wayBelow_mono (hP : IsDcpo P) {l a x v : P}
    (hl : l ≤ a) (ha : WayBelow a x) (hv : x ≤ v) : WayBelow l v :=
  wayBelow_mono hP hl ha hv

theorem d01_interpolate (hP : IsContinuousDcpo P) {a x : P} (ha : WayBelow a x) :
    ∃ y, WayBelow a y ∧ WayBelow y x :=
  wayBelow_interpolate hP ha

theorem d01_finite {B : Set P} (hB : IsDcpoBasis B) {x : P} {n : ℕ}
    (a : Fin n → P) (ha : ∀ i, WayBelow (a i) x) :
    ∃ b ∈ basisBelow B x, ∀ i, WayBelow (a i) b :=
  basisBelow_interpolate_finite hB a ha

theorem isOpen_wayAboveSet (hP : IsContinuousDcpo P) (a : P) :
    @IsOpen P (Topology.scott P Set.univ) (wayAboveSet a) := by
  apply (scottOpen_iff _).2
  constructor
  · intro x y hxy hx
    exact wayBelow_mono hP.1 le_rfl hx hxy
  · intro D hD x hj hx
    obtain ⟨y, hay, hyx⟩ := wayBelow_interpolate hP (a := a) (x := x) hx
    obtain ⟨d, hd, hyd⟩ := hyx D hD x hj le_rfl
    exact ⟨d, hd, wayBelow_mono hP.1 le_rfl hay hyd⟩

theorem scottBasis_of_dcpoBasis {B : Set P} (hB : IsDcpoBasis B) :
    @TopologicalSpace.IsTopologicalBasis P (Topology.scott P Set.univ) (wayAboveSet '' B) := by
  let := Topology.scott P Set.univ
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨b, _, rfl⟩
    exact isOpen_wayAboveSet hB.1 b
  · intro x U hx hU
    obtain ⟨upper, inacc⟩ := (scottOpen_iff U).1 hU
    obtain ⟨hd, hj⟩ := hB.2 x
    obtain ⟨b, ⟨hb, hbx⟩, hbu⟩ := inacc _ hd x hj hx
    refine ⟨wayAboveSet b, ⟨b, hb, rfl⟩, hbx, ?_⟩
    intro y hy
    exact upper (le_of_wayBelow hB.1.1 (a := b) (x := y) hy) hbu

end JointFoundations.FND07
