import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ElementInTorus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLieCentralizer

open Set
open scoped ContDiff Manifold

namespace GeoEleven.C05

open Specs.GeoEleven.TorusCentralizer

private theorem torus_comap_subtype {G : Type*} [Group G] [TopologicalSpace G]
    {S K : Subgroup G} (hS : IsTorus S) (hSK : S ≤ K) :
    IsTorus (S.comap K.subtype) := by
  have himage : (Subtype.val : K → G) '' (S.comap K.subtype : Set K) = (S : Set G) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨x, hSK hx⟩, hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Subtype.isCompact_iff, himage]
    exact hS.1
  · refine ⟨⟨1, (S.comap K.subtype).one_mem⟩, ?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected ((Subtype.val : K → G) '' (S.comap K.subtype : Set K))
    rw [himage]
    exact hS.2.1.isPreconnected
  · intro x y
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : S => (z : G)) (hS.2.2 ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)

private theorem torus_map_subtype {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} {S : Subgroup K} (hS : IsTorus S) :
    IsTorus (S.map K.subtype) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hS.1.image continuous_subtype_val
  · rw [Subgroup.coe_map]
    exact hS.2.1.image _ continuous_subtype_val.continuousOn
  · rintro ⟨_, hx⟩ ⟨_, hy⟩
    obtain ⟨x, hxS, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨y, hyS, rfl⟩ := Subgroup.mem_map.mp hy
    apply Subtype.ext
    exact congrArg (fun z : S => (z.1 : G)) (hS.2.2 ⟨x, hxS⟩ ⟨y, hyS⟩)

private theorem torus_le_centralizer {G : Type*} [Group G] [TopologicalSpace G]
    {S U : Subgroup G} (hU : IsTorus U) (hSU : S ≤ U) :
    U ≤ Subgroup.centralizer (S : Set G) := by
  intro x hx
  exact Subgroup.mem_centralizer_iff.mpr fun s hs =>
    congrArg Subtype.val (hU.2.2 ⟨s, hSU hs⟩ ⟨x, hx⟩)

set_option linter.overlappingInstances false in
private theorem torus_and_element_le_torus {E : Type u} {G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (S : Subgroup G) (hS : IsTorus S)
    (c : G) (hc : c ∈ Subgroup.centralizer (S : Set G)) :
    ∃ V : Subgroup G, IsTorus V ∧ S ≤ V ∧ c ∈ V := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  -- Realize the identity component of the element centralizer inside G.
  let H := Subgroup.centralizer ({c} : Set G)
  let H₀ := Subgroup.connectedComponentOfOne H
  let K := H₀.map H.subtype
  have hH : IsClosed (H : Set G) := Set.isClosed_centralizer {c}
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hKcompact : IsCompact (K : Set G) := by
    rw [Subgroup.coe_map]
    exact (isClosed_connectedComponent (x := (1 : H))).isCompact.image continuous_subtype_val
  have hKconnected : IsConnected (K : Set G) := by
    rw [Subgroup.coe_map]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have le_component {W : Subgroup G} (hW : IsTorus W) (hWH : W ≤ H) : W ≤ K := by
    have hW₀ := torus_comap_subtype hW hWH
    intro w hw
    let wH : H := ⟨w, hWH hw⟩
    exact ⟨wH, hW₀.2.1.subset_connectedComponent
      ((W.comap H.subtype).one_mem) (show wH ∈ W.comap H.subtype from hw), rfl⟩
  have hSK : S ≤ K := le_component hS fun s hs =>
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hc s hs)
  obtain ⟨U, hU, hcU⟩ := exists_torus_containing_element (E := E) c
  have hUK : U ≤ K := le_component hU fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (hU.2.2 ⟨x, hx⟩ ⟨c, hcU⟩))
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, _, charts, manifold, group, _⟩ :=
    closedSubgroup.{u, v, 0, 0, 0} (E := E) K hKcompact.isClosed
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A K := charts
  let : IsManifold 𝓘(ℝ, A) ∞ K := manifold
  let : LieGroup 𝓘(ℝ, A) ∞ K := group
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hKconnected
  let : SecondCountableTopology K := by
    change SecondCountableTopology (↥(K : Set G))
    infer_instance
  obtain ⟨S', hSS', hS'⟩ := exists_maximalTorus_containing (E := A)
    (S.comap K.subtype) (torus_comap_subtype hS hSK)
  obtain ⟨U', hUU', hU'⟩ := exists_maximalTorus_containing (E := A)
    (U.comap K.subtype) (torus_comap_subtype hU hUK)
  -- The conjugation carries U' to S' and fixes c in the ambient group.
  obtain ⟨h, hh⟩ := maximalToriConjugate (E := A) U' S' hU' hS'
  let cK : K := ⟨c, hUK hcU⟩
  have hfix : MulAut.conj h cK = cK := by
    apply Subtype.ext
    have hhH : (h : G) ∈ H := by
      obtain ⟨x, _, hx⟩ := Subgroup.mem_map.mp h.property
      exact hx ▸ x.property
    change (h : G) * c * (h : G)⁻¹ = c
    rw [Subgroup.mem_centralizer_singleton_iff.mp hhH, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨S'.map K.subtype, torus_map_subtype hS'.1, ?_, ?_⟩
  · intro s hs
    exact ⟨⟨s, hSK hs⟩, hSS' (show (⟨s, hSK hs⟩ : K) ∈ S.comap K.subtype from hs), rfl⟩
  · refine ⟨cK, ?_, rfl⟩
    rw [← hh]
    exact ⟨cK, hUU' (show cK ∈ U.comap K.subtype from hcU), hfix⟩

theorem maximalTori_conjugate : Specs.GeoEleven.MaximalToriConjugate.maximalToriConjugateType :=
  @maximalToriConjugate

theorem torusCentralizer_connected : torusCentralizer_connectedType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ S hS
  let C := Subgroup.centralizer (S : Set G)
  have hC : (C : Set G) = ⋃ (V : {V : Subgroup G // IsTorus V ∧ S ≤ V}), (V.1 : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨V, hV, hSV, hxV⟩ := torus_and_element_le_torus (E := E) S hS x hx
      exact mem_iUnion.mpr ⟨⟨V, hV, hSV⟩, hxV⟩
    · intro hx
      obtain ⟨V, hxV⟩ := mem_iUnion.mp hx
      exact torus_le_centralizer V.2.1 V.2.2 hxV
  change IsConnected (C : Set G)
  rw [hC]
  refine ⟨⟨1, mem_iUnion.mpr ⟨⟨S, hS, le_rfl⟩, S.one_mem⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨1, mem_iInter.mpr fun V => V.1.one_mem⟩
    (fun V => V.2.1.2.1.isPreconnected)

theorem maximalTorus_centralizer_eq : maximalTorus_centralizer_eqType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  apply le_antisymm _ (torus_le_centralizer hT.1 le_rfl)
  intro c hc
  obtain ⟨V, hV, hTV, hcV⟩ := torus_and_element_le_torus (E := E) T hT.1 c hc
  exact hT.2 V hV hTV ▸ hcV

theorem maximalTorus_centralizer_lie : maximalTorus_centralizer_lieType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  obtain ⟨L, hL, _⟩ := maximalTorus_lieCentralizer (E := E) T hT
  exact ⟨L, hL, by rwa [maximalTorus_centralizer_eq (E := E) T hT]⟩

end GeoEleven.C05
