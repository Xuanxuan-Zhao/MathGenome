import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopClassTransport
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopOrientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover
import Mathlib.Topology.Homotopy.Lifting

namespace Geo0701.LoopOrientation

open FreeLoops
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.OrientationData
open SmoothManifolds.OrientationCoverData
open SmoothManifolds.OrientationCover (continuous_deck continuous_section
  deck_fixedPointFree fiber_eq_or_deck isCovering_projection)
open scoped unitInterval

universe u

abbrev Reversing : Specs.ReversingType.{u} := Specs.Reversing

theorem reversing_iff_lift_from : Specs.reversing_iff_lift_fromType.{u} := by
  intro n M _ S α z hz
  constructor
  · rintro ⟨L, hL, hEnd⟩
    have hFiber : projection S z = projection S (L 0) :=
      hz.trans ((hL 0).trans α.2.source).symm
    rcases fiber_eq_or_deck z (L 0) hFiber with hs | hs
    · exact ⟨L, hL, hs.symm, hEnd.trans (congrArg (deck S) hs.symm)⟩
    · let D : C(Space S, Space S) := ⟨deck S, continuous_deck⟩
      refine ⟨D.comp L, hL, hs.symm, ?_⟩
      change deck S (L 1) = deck S z
      exact congrArg (deck S) (hEnd.trans hs.symm)
  · rintro ⟨L, hL, hStart, hEnd⟩
    exact ⟨L, hL, hEnd.trans (congrArg (deck S) hStart.symm)⟩

private theorem reversing_of_freelyHomotopic
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {α β : Loop M} (h : freelyHomotopic α β) (hα : Reversing S α) : Reversing S β := by
  obtain ⟨H, h0, h1, hClosed⟩ := h
  obtain ⟨L, hL, hEnd⟩ := hα
  have cov := isCovering_projection (S := S)
  have hInitial : ∀ t : I, H (0, t) = projection S (L t) :=
    fun t => (h0 t).trans (hL t).symm
  let K := cov.liftHomotopy H L hInitial
  have hProj (s t : I) : projection S (K (s, t)) = H (s, t) :=
    congr_fun (cov.liftHomotopy_lifts H L hInitial) (s, t)
  -- The terminal side and the deck translate of the initial side lift the
  -- same basepoint trace. They agree at homotopy time zero.
  have hSides : (fun s : I => K (s, 1)) = fun s : I => deck S (K (s, 0)) := by
    refine cov.eq_of_comp_eq
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_deck.comp (K.continuous.comp (continuous_id.prodMk continuous_const)))
      ?_ (0 : I) ?_
    · funext s
      change projection S (K (s, 1)) = projection S (K (s, 0))
      exact (hProj s 1).trans ((hClosed s).symm.trans (hProj s 0).symm)
    · rw [cov.liftHomotopy_zero H L hInitial 1, cov.liftHomotopy_zero H L hInitial 0]
      exact hEnd
  exact ⟨⟨fun t => K (1, t), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun t => (hProj 1 t).trans (h1 t), congr_fun hSides 1⟩

theorem reversing_iff_of_freelyHomotopic : Specs.reversing_iff_of_freelyHomotopicType.{u} := by
  intro n M _ S α β h
  exact ⟨reversing_of_freelyHomotopic h,
    reversing_of_freelyHomotopic (LoopClassTransport.freelyHomotopicEquivalence.symm h)⟩

theorem nontrivial_of_reversing : Specs.nontrivial_of_reversingType.{u} := by
  intro n M _ S α hα
  rintro ⟨x, hx⟩
  obtain ⟨L, hL, hEnd⟩ := (reversing_iff_of_freelyHomotopic hx).mp hα
  have hConstant (t : I) : projection S (L t) = x := hL t
  have hEq := (isCovering_projection (S := S)).const_of_comp L.continuous
    (fun s t => (hConstant s).trans (hConstant t).symm) 1 0
  exact deck_fixedPointFree (L 0) (hEnd.symm.trans hEq)

theorem not_reversing_of_orientable : Specs.not_reversing_of_orientableType.{u} := by
  intro n M _ S hOrient α hα
  obtain ⟨o⟩ := hOrient
  obtain ⟨_, _, T, _, hT, _⟩ := SmoothManifolds.OrientationCover.construction S
  obtain ⟨_, _, hSection, _⟩ :=
    SmoothManifolds.OrientationCover.oriented_decomposition S T hT o
  have hz := congr_fun hSection α.1
  obtain ⟨L, hL, hStart, hEnd⟩ :=
    (reversing_iff_lift_from α (sectionOf o α.1) hz).mp hα
  have hEq : (fun t : I => L t) = fun t => sectionOf o (α.2 t) := by
    refine hT.1.eq_of_comp_eq L.continuous (continuous_section o |>.comp α.2.continuous)
      ?_ (0 : I) ?_
    · funext t
      exact (hL t).trans (congr_fun hSection (α.2 t)).symm
    · exact hStart.trans (congrArg (sectionOf o) α.2.source).symm
  have hClosed : L 1 = sectionOf o α.1 :=
    (congr_fun hEq 1).trans (congrArg (sectionOf o) α.2.target)
  exact deck_fixedPointFree (sectionOf o α.1) (hEnd.symm.trans hClosed)

theorem exists_reversing_of_nonorientable : Specs.exists_reversing_of_nonorientableType.{u} := by
  classical
  intro n M _ _ S hOrient
  have : ConnectedSpace (Space S) :=
    (SmoothManifolds.OrientationCover.connected_classification S).2.mpr hOrient
  obtain ⟨_, _, T, _, _, _⟩ := SmoothManifolds.OrientationCover.construction S
  let A := T.topologicalManifold
  let : ChartedSpace (ModelSpace n .euclidean) (Space S) :=
    { atlas := A.atlas
      chartAt := fun z => (A.covers z).choose
      mem_chart_source := fun z => (A.covers z).choose_spec.2
      chart_mem_atlas := fun z => (A.covers z).choose_spec.1 }
  let : LocallyPathConnectedSpace (ModelSpace n .euclidean) :=
    IsOpen.locallyPathConnectedSpace isOpen_univ
  let : LocallyPathConnectedSpace (Space S) :=
    ChartedSpace.locallyPathConnectedSpace (ModelSpace n .euclidean) (Space S)
  let : PathConnectedSpace (Space S) := PathConnectedSpace.of_locallyPathConnectedSpace
  let z : Space S := Classical.choice inferInstance
  let L := PathConnectedSpace.somePath z (deck S z)
  let p : C(Space S, M) := ⟨projection S, (isCovering_projection (S := S)).continuous⟩
  let α : Loop M := ⟨p z,
    { toContinuousMap := p.comp L.toContinuousMap
      source' := congrArg p L.source
      target' := (congrArg p L.target).trans (show p (deck S z) = p z from rfl) }⟩
  exact ⟨α, L.toContinuousMap, fun _ => rfl,
    L.target.trans (congrArg (deck S) L.source).symm⟩

end Geo0701.LoopOrientation
