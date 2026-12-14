import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MovingMinimizers
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BoundedPhases
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

import MathGenome.Internal.RiemannianGeometry01.Geo0701.BoundedPhases
import MathGenome.Internal.RiemannianGeometry01.Geo0701.EndpointInverse
set_option autoImplicit false

namespace Geo0701.MovingMinimizers

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CompletenessData P202.CompleteExponentialData P202.CutCriterionData
  P202.ExponentialData P202.ConvexNormalData P202.ExponentialJacobiData
open P202.Geometry
open Set Filter
open scoped Topology

universe u

private theorem mem_exponentialDomain_of_complete
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}
    (hC : IsLeviCivita g C) (hF : IsMaximalFamily S C F)
    (hc : LengthMetricComplete g) (w : Phase S) :
    w ∈ exponentialDomain F := by
  rcases w with ⟨x, z⟩
  exact HopfRinow.full_exponential_of_geodesicallyComplete C
    ((C0301.hopfRinow S g C hC).1.mp hc) F hF x z

theorem eventuallyMinimizersMem_conditional
    (hbounded : Geo0701Specs.BoundedPhases.boundedPhasesCompactType.{u}) :
    Geo0701Specs.MovingMinimizers.eventuallyMinimizersMemType.{u} := by
  intro n M _ _ S g C F hC hF hc p q v _ _ huniq _ O hO
  let : T2Space M := S.topologicalManifold.hausdorff
  let : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  obtain ⟨V, hVO, hV, hvV⟩ := mem_nhds_iff.mp hO
  obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
  let d : M × M → ℝ := fun xy => lengthDistance g xy.1 xy.2
  let B : ℝ := max 0 (d (p, q) + 1)
  have hd : Continuous d := C0101.lengthDistance_continuous g
  have hE : Continuous (endpointMap S F) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact
      (SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) w).1.prodMk
        ((ExponentialNormalCoordinates.exponential_smooth C F hF)
          w (mem_exponentialDomain_of_complete hC hF hc w)).1
  let N : Phase S → ℝ := fun w => tangentNorm g w.1 w.2
  let D : Set (Phase S) := {w | w.1 ∈ K ∧ N w ≤ B}
  let A : Set (Phase S) := (D \ V) ∩ {w | N w = d (endpointMap S F w)}
  -- Phases that could be counterexamples form a compact set after imposing
  -- the minimizing equality at their own endpoints.
  have hD : IsCompact D := hbounded g hK B (le_max_left _ _)
  have hA : IsCompact A := (hD.diff hV).inter_right
    (isClosed_eq (ConvexNormalNeighborhoods.phaseNorm_continuous g) (hd.comp hE))
  have hclosed : IsClosed (endpointMap S F '' A) := (hA.image hE).isClosed
  have hpq : (p, q) ∉ endpointMap S F '' A := by
    rintro ⟨⟨x, z⟩, hzA, hzE⟩
    have hxp : x = p := congrArg Prod.fst hzE
    subst x
    have hmin : MinimizingInitialVector g F p q z := by
      refine ⟨congrArg Prod.snd hzE, ?_⟩
      change N ⟨p, z⟩ = d (p, q)
      rw [← hzE]
      exact hzA.2
    exact hzA.1.2 (huniq z hmin ▸ hvV)
  have hbase : ∀ᶠ xy : M × M in 𝓝 (p, q), xy.1 ∈ K :=
    continuous_fst.continuousAt.preimage_mem_nhds hpK
  have hdist : ∀ᶠ xy : M × M in 𝓝 (p, q), d xy < B :=
    (isOpen_lt hd continuous_const).mem_nhds
      ((lt_add_of_pos_right (d (p, q)) zero_lt_one).trans_le (le_max_right _ _))
  have havoid : ∀ᶠ xy : M × M in 𝓝 (p, q), xy ∉ endpointMap S F '' A :=
    hclosed.isOpen_compl.mem_nhds hpq
  filter_upwards [hbase, hdist, havoid] with xy hxyK hxyB hxyA
  intro z hz
  apply hVO
  by_contra hzV
  have hend : endpointMap S F ⟨xy.1, z⟩ = xy := Prod.ext rfl hz.1
  have hnorm : N ⟨xy.1, z⟩ = d xy := hz.2
  exact hxyA ⟨⟨xy.1, z⟩, ⟨⟨⟨hxyK, hnorm.trans_le hxyB.le⟩, hzV⟩,
    hnorm.trans (congrArg d hend).symm⟩, hend⟩

theorem localMinimizingInverse_conditional
    (hbounded : Geo0701Specs.BoundedPhases.boundedPhasesCompactType.{u})
    (hinverse : Specs.Geo0701.EndpointInverse.localInverse.{u}) :
    Geo0701Specs.MovingMinimizers.localMinimizingInverseType.{u} := by
  intro n M _ _ S g C F hC hF hc p q v hpq hv huniq hreg
  obtain ⟨h, hvS, hh⟩ := hinverse S g C F hC hF ⟨p, v⟩
    (mem_exponentialDomain_of_complete hC hF hc ⟨p, v⟩) hreg
  have hEq := hh.2.1
  have hvE : h (⟨p, v⟩ : Phase S) = (p, q) :=
    (hEq hvS).trans (Prod.ext rfl hv.1)
  have hpqT : (p, q) ∈ h.target := hvE ▸ h.map_source hvS
  have hnear := eventuallyMinimizersMem_conditional hbounded S g C F hC hF hc
    p q v hpq hv huniq hreg h.source (h.open_source.mem_nhds hvS)
  obtain ⟨V, hVsub, hV, hpqV⟩ := mem_nhds_iff.mp hnear
  refine ⟨h, V ∩ h.target, hvS, hh, hV.inter h.open_target, ⟨hpqV, hpqT⟩,
    inter_subset_right, ?_⟩
  intro xy hxy
  have heq (z : TangentSpace S xy.1) (hz : MinimizingInitialVector g F xy.1 xy.2 z) :
      (⟨xy.1, z⟩ : Phase S) = h.symm xy := by
    have hzs : (⟨xy.1, z⟩ : Phase S) ∈ h.source := hVsub hxy.1 z hz
    have hzy : h (⟨xy.1, z⟩ : Phase S) = xy :=
      (hEq hzs).trans (Prod.ext rfl hz.1)
    exact (h.left_inv hzs).symm.trans (congrArg (fun y => h.symm y) hzy)
  intro z
  refine ⟨heq z, fun hz => ?_⟩
  obtain ⟨w, hw⟩ := C0301.minimizingInitialVectorExists g C hC hc F hF xy.1 xy.2
  have hzw : (⟨xy.1, z⟩ : Phase S) = ⟨xy.1, w⟩ := hz.trans (heq w hw).symm
  have hvec : z = w := eq_of_heq (Sigma.mk.inj_iff.mp hzw).2
  exact hvec.symm ▸ hw

end Geo0701.MovingMinimizers

universe v8_closure_1646c358fc814fd6_u0
theorem _root_.«Geo0701».«MovingMinimizers».«eventuallyMinimizersMem» : _root_.«Geo0701Specs».«MovingMinimizers».«eventuallyMinimizersMemType».{v8_closure_1646c358fc814fd6_u0} :=
  @_root_.«Geo0701».«MovingMinimizers».«eventuallyMinimizersMem_conditional».{v8_closure_1646c358fc814fd6_u0} (@_root_.«Geo0701».«isCompact_boundedPhases».{v8_closure_1646c358fc814fd6_u0})
theorem _root_.«Geo0701».«MovingMinimizers».«localMinimizingInverse» : _root_.«Geo0701Specs».«MovingMinimizers».«localMinimizingInverseType».{v8_closure_1646c358fc814fd6_u0} :=
  @_root_.«Geo0701».«MovingMinimizers».«localMinimizingInverse_conditional».{v8_closure_1646c358fc814fd6_u0} (@_root_.«Geo0701».«isCompact_boundedPhases».{v8_closure_1646c358fc814fd6_u0}) (@_root_.«Geo0701».«EndpointInverse».«local_inverse».{v8_closure_1646c358fc814fd6_u0})
