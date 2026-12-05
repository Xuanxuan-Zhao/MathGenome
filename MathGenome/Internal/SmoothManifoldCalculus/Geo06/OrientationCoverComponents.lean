import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientationCoverComponents
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientationDoubleCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldTopology

/-! Classification and open components of the canonical orientation cover. -/

set_option autoImplicit false

namespace Geo06.OrientationCoverComponents

open _root_.SmoothManifolds _root_.SmoothManifolds.OrientationCoverData
  _root_.SmoothManifolds.CoveringData Set
open _root_.Specs.Geo06.OrientationCoverComponents

universe u

theorem connected_classification : connected_classificationType.{u} := by
  intro n a M _ _ S
  obtain ⟨_, _, T, _, hT, _⟩ := Geo06.OrientationDoubleCover.construction S
  have orientable_of_disconnected := OrientationCover.orientation_of_not_connected T hT
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    exact orientable_of_disconnected (OrientationCover.not_connected_of_two_components h)
  · rintro ⟨o⟩
    exact OrientationCover.components_two_of_orientation o
  · rintro h ⟨o⟩
    exact OrientationCover.not_connected_of_two_components
      (OrientationCover.components_two_of_orientation o) h
  · intro h
    by_contra hn
    exact h (orientable_of_disconnected hn)

theorem oriented_decomposition : oriented_decompositionType.{u} :=
  OrientationCover.oriented_decomposition

private theorem projection_injOn_component
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n a M} {T : SmoothManifold n a (Space S)}
    (hT : IsSmoothCovering T S (projection S)) (hn : ¬ ConnectedSpace (Space S))
    (z : Space S) : InjOn (projection S) (connectedComponent z) := by
  classical
  obtain ⟨o⟩ := OrientationCover.orientation_of_not_connected T hT hn
  obtain ⟨_, _, hsection, _, _, _, hopen, hopen_neg, _⟩ :=
    OrientationCover.oriented_decomposition S T hT o
  have hinj {s : M → Space S} (hs : projection S ∘ s = id) :
      InjOn (projection S) (range s) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
    exact congrArg s ((congrFun hs p).symm.trans (hpq.trans (congrFun hs q)))
  have hclopen : IsClopen (range (sectionOf o)) := by
    refine ⟨?_, hopen⟩
    rw [← isOpen_compl_iff, OrientationCover.section_ranges_compl o]
    exact hopen_neg
  by_cases hz : z ∈ range (sectionOf o)
  · exact (hinj hsection).mono (hclopen.connectedComponent_subset hz)
  · have hsubset := hclopen.compl.connectedComponent_subset hz
    rw [OrientationCover.section_ranges_compl o] at hsubset
    exact (hinj (s := deck S ∘ sectionOf o) rfl).mono hsubset

theorem components_over_base : components_over_baseType.{u} := by
  classical
  intro n a M _ _ S T hT
  let := Geo06.ManifoldTopology.locallyPathConnectedSpace S.topologicalManifold
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hsurj (z : Space S) :
      Function.Surjective (fun x : connectedComponent z => projection S x.val) := by
    intro p
    obtain ⟨x, hx⟩ := hT.1.comp_subtypeVal_pathComponent_surjective z p
    exact ⟨⟨x.val, pathComponent_subset_component z x.property⟩, hx⟩
  refine ⟨hsurj, ?_⟩
  intro hn z
  have : Nonempty (Space S) := ⟨z⟩
  have hopen := Geo06.ManifoldTopology.isOpen_connectedComponent T.topologicalManifold z
  have hbij : BijOn (projection S) (connectedComponent z) univ := by
    refine ⟨mapsTo_univ _ _, projection_injOn_component hT hn z, ?_⟩
    intro p _
    obtain ⟨x, hx⟩ := hsurj z p
    exact ⟨x.val, x.property, hx⟩
  let e := hbij.toPartialEquiv (projection S) (connectedComponent z) univ
  let q := OpenPartialHomeomorph.ofContinuousOpen e
    hT.1.continuous.continuousOn hT.1.isOpenMap hopen
  have hq : EqOn q (projection S) q.source := fun _ _ => rfl
  obtain ⟨hsmooth, hinv⟩ := CoveringStructure.smooth_branch T S (projection S) hT q hq
  have htarget : ∀ p : M, p ∈ q.target := mem_univ
  refine ⟨q, rfl, rfl, hq, hsmooth, fun p => hinv p (htarget p), ?_⟩
  funext p
  exact (hq (q.map_target (htarget p))).symm.trans (q.right_inv (htarget p))

end Geo06.OrientationCoverComponents
