import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCenterImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold Topology
open Set Function

namespace GeoEleven.D02.CompactCenterImage

open _root_.Specs.GeoEleven.D02.CompactCenterImage
open _root_.Specs.GeoEleven.InfinitesimalAdjoint (adValue)
open private adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

attribute [local instance 100] LieRing.ofAssociativeRing

set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

set_option backward.isDefEq.respectTransparency false in
/-- The Lie algebra of the center consists of the vectors annihilated by `ad`. -/
theorem centerDirections : centerDirectionsType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ L
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, E →L[ℝ] E)
  let R := 𝓘(ℝ, ℝ)
  let a := adValue (E := E) (G := G)
  have hker : a.ker = LieAlgebra.center ℝ L :=
    (LieAlgebra.ad_ker_eq_self_module_ker ℝ L).trans (LieAlgebra.self_module_ker_eq_center ℝ L)
  refine ⟨hker, ?_⟩
  ext X
  change (∀ t : ℝ, Exponential.exp (t • X) ∈ Subgroup.center G) ↔
    X ∈ LieAlgebra.center ℝ L
  rw [← hker, LieHom.mem_ker]
  constructor
  · intro hX
    let γ := Exponential.gamma X
    let B := adjointLinear (E := E) (G := G)
    have hγ := Exponential.gamma_hasInitialVelocity X
    have hconst : B ∘ γ = fun _ : ℝ => (1 : E →L[ℝ] E) := by
      funext t
      have hmem : γ t ∈ (adjoint (E := E) (G := G)).ker := by
        rw [AdKernel.adjoint_ker]
        change Exponential.gamma X t ∈ Subgroup.center G
        rw [Exponential.gamma_eq_exp_smul]
        exact hX t
      exact (adjoint_val (E := E) (γ t)).symm.trans (congrArg Units.val hmem)
    have hchain := mfderiv_comp_apply_of_eq (I := R) (I' := I) (I'' := J) (0 : ℝ)
      ((contMDiff_adjointLinear (E := E) (G := G)).mdifferentiableAt (by simp))
      (hγ.1.mdifferentiableAt (by simp)) hγ.2.1 (1 : ℝ)
    change mfderiv R J (B ∘ γ) 0 (1 : ℝ) =
      mfderiv I J B (1 : G) (mfderiv R I (Exponential.gamma X) 0 (1 : ℝ)) at hchain
    rw [hconst, mfderiv_const, zero_apply, hγ.2.2.2] at hchain
    apply LinearMap.ext
    intro Y
    exact (adjointLinear_differential X Y).symm.trans
      (congrArg (fun D : E →L[ℝ] E => D Y) hchain.symm)
  · intro hX t
    rw [← AdKernel.adjoint_ker (E := E), MonoidHom.mem_ker]
    apply Units.ext
    change _root_.Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
      (_root_.Specs.GeoEleven.Exponential.expValue (E := E) (t • X)) = _
    have ha : a (t • X) = 0 := by rw [map_smul, hX, smul_zero]
    have hop : adOperator (E := E) (G := G) (t • X) = 0 := by
      ext Y
      exact DFunLike.congr_fun ha Y
    rw [adjoint_exp, show _root_.Specs.GeoEleven.AdExp.adOperatorValue (E := E) (G := G)
      (t • X) = 0 from hop, NormedSpace.exp_zero]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem range_eq_centerComponent
    {E G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group A] [TopologicalSpace A] [ConnectedSpace A]
    (q : A →* G) (hq : Continuous q)
    (hrange : (q.range : Set G) =
      Exponential.exp (E := E) '' _root_.Specs.GeoEleven.ClosedDirections.directionsValue
        (E := E) (Subgroup.center G)) :
    q.range = centerComponent (E := E) ∧ _root_.Specs.GeoEleven.TorusDefs.IsTorusValue q.range := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let C := Subgroup.center G
  have hClosed : IsClosed (C : Set G) := by
    change IsClosed (Subgroup.center G : Set G)
    rw [← AdKernel.adjoint_ker (E := E)]
    exact isClosed_singleton.preimage (contMDiff_adjoint (E := E) (G := G)).continuous
  have hsub : q.range ≤ C := by
    intro g hg
    change g ∈ (q.range : Set G) at hg
    rw [hrange] at hg
    obtain ⟨X, hX, rfl⟩ := hg
    simpa only [one_smul] using hX (1 : ℝ)
  let qC : A →* C := q.codRestrict C (fun x => hsub ⟨x, rfl⟩)
  have hqC : Continuous qC := hq.subtype_mk _
  have hConnected : IsConnected (qC.range : Set C) :=
    isConnected_range hqC
  have hle : qC.range ≤ Subgroup.connectedComponentOfOne C :=
    hConnected.subset_connectedComponent (qC.range.one_mem)

  -- The local logarithm of the embedded center gives a neighborhood in the range.
  obtain ⟨L, hL, c, hm, hg, hemb, ⟨d, hd⟩, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) C hClosed
  let B : Submodule ℝ E := L.toSubmodule
  letI : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : ChartedSpace B C := c
  letI : IsManifold 𝓘(ℝ, B) ∞ C := hm
  letI : LieGroup 𝓘(ℝ, B) ∞ C := hg
  obtain ⟨l, _, hOne, _, _, hRight, _⟩ := ExpLocal.exists_localLog (E := B) (G := C)
  have hLocal : l.target ⊆ (qC.range : Set C) := by
    intro y hy
    let v : GroupLieAlgebra 𝓘(ℝ, B) C := l.symm y
    have hExp : Exponential.exp v = y := hRight hy
    have hMap := Exponential.map_exp (E := B) (F := E) C.subtype hemb.1.1 v
    change C.subtype (Exponential.exp v) =
      Exponential.exp (_root_.Specs.GeoEleven.LieGroups.groupHomDifferentialValue C.subtype v) at hMap
    rw [hExp, ← hd v] at hMap
    have hmem : (y : G) ∈ (q.range : Set G) := by
      rw [hrange]
      refine ⟨d v, ?_, hMap.symm⟩
      rw [← hL]
      exact (d v).property
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, Subtype.ext hx⟩
  have hopen := qC.range.isOpen_of_mem_nhds
    (Filter.mem_of_superset (l.open_target.mem_nhds hOne) hLocal)
  have hclopen : IsClopen (qC.range : Set C) := ⟨qC.range.isClosed_of_isOpen hopen, hopen⟩
  have heq : qC.range = Subgroup.connectedComponentOfOne C :=
    le_antisymm hle (hclopen.connectedComponent_subset qC.range.one_mem)
  have hmap : qC.range.map C.subtype = q.range := by
    rw [← MonoidHom.range_comp]
    rfl
  have hcomponent : q.range = centerComponent (E := E) :=
    hmap.symm.trans (congrArg (Subgroup.map C.subtype) heq)
  refine ⟨hcomponent, ?_, isConnected_range hq, ?_⟩
  · rw [hcomponent]
    exact (hClosed.isClosedMap_subtype_val _
      isClosed_connectedComponent).isCompact
  · intro x y
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp (hsub y.property)) x

set_option backward.isDefEq.respectTransparency false in
/-- The central factor of a marked product cover maps onto the central torus. -/
theorem centralFactorImage : centralFactorImageType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ L Z S
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ Z :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
  intro F K _ _ _ _ _ _ _ _ _ _ m A p hp hD
  letI normZ : NormedAddCommGroup Z := _root_.Specs.GeoEleven.VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := _root_.Specs.GeoEleven.VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Z A := _root_.Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
  let I := 𝓘(ℝ, Z)
  let J := 𝓘(ℝ, F)
  let P := 𝓘(ℝ, Z × F)
  letI : IsManifold I ∞ A := VectorGroup.isManifold
  letI : LieGroup I ∞ A := VectorGroup.lieGroup
  letI : T2Space A := (VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology A := (VectorGroup.topology (E := Z)).2
  letI : SimplyConnectedSpace A := (VectorGroup.simplyConnected (E := Z)).2
  letI : IsManifold P ∞ (A × K) := by
    change IsManifold 𝓘(ℝ, Z × F) ∞ (A × K)
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := I) (I' := J) A K
  letI : LieGroup P ∞ (A × K) := by
    change LieGroup 𝓘(ℝ, Z × F) ∞ (A × K)
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := I) (I' := J)
  let i := MonoidHom.inl A K
  let q := p.comp i
  have hi : ContMDiff I P ∞ i := by
    change ContMDiff I 𝓘(ℝ, Z × F) ∞ (fun x : A => (x, (1 : K)))
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hq : ContMDiff I 𝓘(ℝ, E) ∞ q := hp.contMDiff.comp hi
  let c := VectorGroup.tangentCoordinates (1 : A)
  -- The first factor restricts the marked differential to the central summand.
  have hqD (v : GroupLieAlgebra I A) :
      groupHomDifferential (E := Z) (F := E) q v = (c v : L) := by
    let w := groupHomDifferential (E := Z) (F := Z × F) i v
    have hfst : ContMDiff P I ∞ (MonoidHom.fst A K) := by
      change ContMDiff 𝓘(ℝ, Z × F) I ∞ (Prod.fst : A × K → A)
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hsnd : ContMDiff P J ∞ (MonoidHom.snd A K) := by
      change ContMDiff 𝓘(ℝ, Z × F) J ∞ (Prod.snd : A × K → K)
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    have hw₁ : groupHomDifferential (E := Z × F) (F := Z) (MonoidHom.fst A K) w = v := by
      have h := groupHomDifferential_comp i (MonoidHom.fst A K) hi hfst
      rw [MonoidHom.fst_comp_inl, groupHomDifferential_id] at h
      exact (DFunLike.congr_fun h v).symm
    have hw₂ : groupHomDifferential (E := Z × F) (F := F) (MonoidHom.snd A K) w = 0 := by
      have h := groupHomDifferential_comp i (MonoidHom.snd A K) hi hsnd
      rw [MonoidHom.snd_comp_inl] at h
      have hzero : groupHomDifferential (E := Z) (F := F) (1 : A →* K) v = 0 := by
        rw [groupHomDifferential_apply]
        change tangentSpaceCast J (1 : K) 1 (mfderiv I J (fun _ : A => (1 : K)) 1 v) = 0
        rw [mfderiv_const, zero_apply, map_zero]
      exact (DFunLike.congr_fun h v).symm.trans hzero
    have h := DFunLike.congr_fun (groupHomDifferential_comp i p hi hp.contMDiff) v
    change groupHomDifferential (E := Z) (F := E) q v =
      groupHomDifferential (E := Z × F) (F := E) p w at h
    rw [h]
    have hm := hD w
    change groupHomDifferential (E := Z × F) (F := E) p w =
      (c (groupHomDifferential (E := Z × F) (F := Z) (MonoidHom.fst A K) w) : L) +
      (m (groupHomDifferential (E := Z × F) (F := F) (MonoidHom.snd A K) w) : L) at hm
    simpa only [hw₁, hw₂, map_zero, ZeroMemClass.coe_zero, add_zero] using hm
  have hExp (z : Z) : q (Multiplicative.ofAdd z) = Exponential.exp (E := E) (z : L) := by
    have h := Exponential.map_exp q hq (c.symm z)
    change q (Exponential.exp (c.symm z)) =
      Exponential.exp (groupHomDifferential (E := Z) (F := E) q (c.symm z)) at h
    have hA : Exponential.exp (E := Z) (G := A) (c.symm z) = Multiplicative.ofAdd z :=
      (VectorGroup.exp_eq (E := Z) (c.symm z)).trans
        (congrArg Multiplicative.ofAdd (c.apply_symm_apply z))
    exact (congrArg q hA).symm.trans
      (h.trans (congrArg (Exponential.exp (E := E) (G := G))
        ((hqD (c.symm z)).trans (congrArg Subtype.val (c.apply_symm_apply z)))))
  apply range_eq_centerComponent q hq.continuous
  rw [centerDirections (E := E) (G := G) |>.2]
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.toAdd.val, a.toAdd.property, (hExp a.toAdd).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Multiplicative.ofAdd ⟨z, hz⟩, hExp ⟨z, hz⟩⟩

end GeoEleven.D02.CompactCenterImage
