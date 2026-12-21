import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.ConnectedCovers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ConnectedTorusLift

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TorusCoverLie
open scoped ContDiff Manifold
open Function Set
open GeoElevenSpecs.D02
open Specs.GeoEleven

namespace GeoEleven.D03.ConnectedTorusLift

private theorem factorThroughConnectedCover
    {C G D : Type*} [Group C] [Group G] [Group D]
    [TopologicalSpace C] [TopologicalSpace G] [TopologicalSpace D]
    [IsTopologicalGroup C] [IsTopologicalGroup D] [LocallyPathConnectedSpace G]
    [ConnectedSpace D]
    (p : C →* G) (hp : BasedUniversalCover p 1 1) (hcentral : p.ker ≤ Subgroup.center C)
    (r : D →* G) (hr : BasedCover r 1 1) :
    ∃ q : C →* D, Continuous q ∧ Surjective q ∧ r.comp q = p := by
  obtain ⟨Γ, hΓ, _⟩ := GeoEleven.D02.classifyConnectedBasedCover p hp hcentral r 1 hr
  let := Γ.1.normal_of_le_center (Γ.2.trans hcentral)
  let : SimplyConnectedSpace C := hp.2
  let : ConnectedSpace (C ⧸ Γ.1) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  obtain ⟨H, hOne, hOver⟩ := hΓ
  let pΓ := QuotientGroup.lift Γ.1 p Γ.2
  let π := QuotientGroup.mk' Γ.1
  let f : (C ⧸ Γ.1) →* D :=
    { toFun := H
      map_one' := hOne
      map_mul' := GeoEleven.D02.coverEquivMapMul pΓ r hr.1 H hOne hOver }
  refine ⟨f.comp π, H.continuous.comp QuotientGroup.continuous_mk,
    H.surjective.comp QuotientGroup.mk_surjective, ?_⟩
  exact MonoidHom.ext fun x => hOver (π x)

set_option linter.overlappingInstances false in
private theorem differentialOnLift
    {V D E G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group D] [TopologicalSpace D] [T2Space D] [SecondCountableTopology D]
    [ChartedSpace V D] [IsManifold 𝓘(ℝ, V) ∞ D] [LieGroup 𝓘(ℝ, V) ∞ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (r : D →* G) (hr : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (r : D → G))
    (T : Subgroup G) :
    Set.BijOn (LieGroups.groupHomDifferentialValue (E := V) (F := E) r)
      (ClosedDirections.directionsValue (E := V) (T.comap r))
      (ClosedDirections.directionsValue (E := E) T) := by
  let dr := LieGroups.groupHomDifferentialValue (E := V) (F := E) r
  let A := (hr 1).mfderivToContinuousLinearEquiv (by simp)
  let B := tangentSpaceCast 𝓘(ℝ, E) (r 1) 1
  have heq (v : GroupLieAlgebra 𝓘(ℝ, V) D) : dr v = B (A v) :=
    GeoEleven.groupHomDifferential_apply r v
  have hbij : Bijective dr := by
    rw [show (dr : _ → _) = B ∘ A from funext heq]
    exact B.bijective.comp A.bijective
  have hmem (v : GroupLieAlgebra 𝓘(ℝ, V) D) :
      v ∈ ClosedDirections.directionsValue (E := V) (T.comap r) ↔
        dr v ∈ ClosedDirections.directionsValue (E := E) T := by
    change (∀ t : ℝ, r (Specs.GeoEleven.Exponential.expValue (E := V) (t • v)) ∈ T) ↔
      (∀ t : ℝ, Specs.GeoEleven.Exponential.expValue (E := E) (t • dr v) ∈ T)
    have ht (t : ℝ) : r (Specs.GeoEleven.Exponential.expValue (E := V) (t • v)) =
        Specs.GeoEleven.Exponential.expValue (E := E) (t • dr v) := by
      rw [GeoEleven.Exponential.map_exp r hr.contMDiff]
      change Specs.GeoEleven.Exponential.expValue (E := E) (dr (t • v)) = _
      rw [map_smul]
    simp only [ht]
  refine ⟨fun v hv => (hmem v).mp hv, hbij.1.injOn, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hbij.2 y
  exact ⟨x, (hmem x).mpr hy, rfl⟩

set_option maxHeartbeats 500000 in
theorem connectedTorusLift_conditional.{u, v, e, d}
    (universalLift : Specs.GeoEleven.D02.TorusCoverLie.exists_compactUniversalCover_torusLiftType.{u, v}) :
    Specs.GeoEleven.D03.ConnectedTorusLift.connectedTorusLiftType.{u, v, e, d} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ V D _ _ _ _ _ _ _ _ _ _ _
    r hr hrLocal T hT L Z S A
  let := TangentLie.tangentLieRingValue (E := E) (G := G)
  let := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  let : FiniteDimensional ℝ Z :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap
      Subtype.val_injective finiteL
  let normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
  let : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
  let : TopologicalSpace Z :=
    normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨_, _, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK, compactK,
    chartK, manifoldK, lieK, m, hK, hCover⟩ :=
    universalLift (E := E) (G := G)
  obtain ⟨p, hp, hpLocal, _, hcentral, _, hTorus⟩ := hCover
  obtain ⟨t, TK, ht, _, _, _, hTK, hDirections, hpre, hU, hMap, _⟩ := hTorus T hT
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  let : IsTopologicalGroup D := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
  let : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace E G
  obtain ⟨q, hq, hsurj, hcomp⟩ := factorThroughConnectedCover (C := A × K) p hp hcentral r hr
  let U := (⊤ : Subgroup A).prod TK
  have hpreimage : T.comap p = U := hpre
  have hLift : T.comap r = U.map q := by
    rw [← hpreimage, ← hcomp, ← Subgroup.comap_comap,
      Subgroup.map_comap_eq_self_of_surjective hsurj]
  have hConnected : IsConnected (T.comap r : Set D) := by
    rw [hLift, Subgroup.coe_map]
    exact hU.image q hq.continuousOn
  let : ConnectedSpace (T.comap r) := isConnected_iff_connectedSpace.mp hConnected
  have hClosed : IsClosed (T.comap r : Set D) :=
    hT.1.1.isClosed.preimage hr.1.continuous
  have hKernel : r.ker ≤ T.comap r := by
    intro x hx
    change r x ∈ T
    rw [MonoidHom.mem_ker.mp hx]
    exact T.one_mem
  have hCenter : r.ker ≤ Subgroup.center D := by
    intro x hx
    obtain ⟨a, rfl⟩ := hsurj x
    have ha : a ∈ p.ker := by
      rw [← hcomp]
      exact hx
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hcentral ha) b]
  refine ⟨F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK, compactK,
    chartK, manifoldK, lieK, m, hK, p, q, TK, t,
    hp, hpLocal, hq, hsurj, hcomp, hTK, ht, hDirections, hpre, hLift,
    hClosed, hConnected, PreconnectedSpace.connectedComponent_eq_univ (1 : T.comap r),
    ?_, hKernel, hCenter, ?_⟩
  · rw [hLift, Subgroup.map_map, hcomp]
    exact hMap
  · rw [ht]
    exact differentialOnLift r hrLocal T

end GeoEleven.D03.ConnectedTorusLift

universe v8_closure_a643fc3b80bb2cf9_u0 v8_closure_a643fc3b80bb2cf9_u1 v8_closure_a643fc3b80bb2cf9_u2 v8_closure_a643fc3b80bb2cf9_u3
theorem _root_.«GeoEleven».«D03».«ConnectedTorusLift».«connectedTorusLift» : _root_.«Specs».«GeoEleven».«D03».«ConnectedTorusLift».«connectedTorusLiftType».{v8_closure_a643fc3b80bb2cf9_u0, v8_closure_a643fc3b80bb2cf9_u1, v8_closure_a643fc3b80bb2cf9_u2, v8_closure_a643fc3b80bb2cf9_u3} :=
  @_root_.«GeoEleven».«D03».«ConnectedTorusLift».«connectedTorusLift_conditional».{v8_closure_a643fc3b80bb2cf9_u0, v8_closure_a643fc3b80bb2cf9_u1, v8_closure_a643fc3b80bb2cf9_u2, v8_closure_a643fc3b80bb2cf9_u3} (@_root_.«GeoEleven».«D02».«TorusCoverLie».«exists_compactUniversalCover_torusLift».{v8_closure_a643fc3b80bb2cf9_u0, v8_closure_a643fc3b80bb2cf9_u1})
