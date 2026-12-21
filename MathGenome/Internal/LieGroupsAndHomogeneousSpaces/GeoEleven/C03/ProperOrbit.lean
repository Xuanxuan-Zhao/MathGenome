import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ProperOrbit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitImmersion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RankForms
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.ProperOrbit

private theorem isCompact_leftOrbitMap_preimage
    {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M]
    (ha : ProperLeftActionValue G M) (x : M) {K : Set M} (hK : IsCompact K) :
    IsCompact (leftOrbitMapValue (G := G) x ⁻¹' K) := by
  let p : G × M → M × M := fun z ↦ (z.1 • z.2, z.2)
  have hp : IsProperMap p := ha.isProperMap_smul_pair
  have h := (hp.isCompact_preimage (hK.prod (isCompact_singleton (x := x)))).image
    (continuous_fst : Continuous (Prod.fst : G × M → G))
  convert h using 1
  ext g
  constructor
  · intro hg
    exact ⟨(g, x), ⟨hg, rfl⟩, rfl⟩
  · rintro ⟨⟨a, y⟩, ⟨hy, hyx⟩, rfl⟩
    change y = x at hyx
    subst y
    exact hy

theorem properLeftStabilizer_isCompact : properLeftStabilizer_isCompactType := by
  intro G M _ _ _ _ ha x
  exact isCompact_leftOrbitMap_preimage ha x isCompact_singleton

private theorem closedImmersion_range_chart
    {E F N M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace E N]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F) ∞ M]
    {j : N → M} (hj : SmoothImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) j)
    (hinj : Injective j) (hclosed : IsClosedMap j) (q : N) :
    let r := Module.finrank ℝ E
    let C := RankCoordinates r (Module.finrank ℝ F - r)
    ∃ (b : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, C) M C ∞) (V : Set M),
      IsOpen V ∧ j q ∈ V ∧ V ⊆ b.source ∧ b (j q) = 0 ∧
      ∀ y ∈ V, y ∈ range j ↔ (b y).2 = 0 := by
  obtain ⟨_, a, b, hqa, ha0, hqb, hb0, hmaps, hab⟩ := immersionNormalForm hj.1 (hj.2 q)
  let P (y : M) : RankCoordinates (Module.finrank ℝ E)
      (Module.finrank ℝ E - Module.finrank ℝ E) := ((b y).1, 0)
  let W := b.source ∩ P ⁻¹' a.target
  -- Exclude orbit points coming from outside the immersion chart.
  let V := W ∩ (j '' a.sourceᶜ)ᶜ
  have hc : ContinuousOn P b.source :=
    (continuous_fst.prodMk continuous_const).comp_continuousOn b.contMDiffOn.continuousOn
  have hW : IsOpen W := hc.isOpen_inter_preimage b.open_source a.open_target
  have hqW : j q ∈ W := by
    refine ⟨hqb, ?_⟩
    change ((b (j q)).1, 0) ∈ a.target
    rw [hb0]
    change (0 : RankCoordinates _ _) ∈ a.target
    exact ha0 ▸ a.map_source hqa
  have hqV : j q ∈ V := by
    refine ⟨hqW, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hz (hinj he ▸ hqa)
  refine ⟨b, V, hW.inter (hclosed _ a.open_source.isClosed_compl).isOpen_compl,
    hqV, fun _ hy ↦ hy.1.1, hb0, ?_⟩
  intro y hy
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ∈ a.source := by
      by_contra hz
      exact hy.2 ⟨z, hz, rfl⟩
    rw [hab z hz]
  · intro hy0
    have htarget : ((b y).1, 0) ∈ a.target := hy.1.2
    let z := a.symm ((b y).1, 0)
    have hz : z ∈ a.source := a.map_target htarget
    have haz : a z = ((b y).1, 0) := a.right_inv htarget
    refine ⟨z, b.injOn (hmaps hz) hy.1.1 ?_⟩
    rw [hab z hz, haz]
    exact Prod.ext rfl hy0.symm

theorem exists_properLeftOrbitEmbedding : exists_properLeftOrbitEmbeddingType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs ha x
  let H := leftStabilizerValue (G := G) x
  let π : G → G ⧸ H := QuotientGroup.mk
  obtain ⟨t, s, A, B, hA, hAB, c, m, hp, j, hjπ, hinj, hj, heq, hr⟩ :=
    exists_leftOrbitImmersion hs x
  let := t
  let := s
  let := c
  let := m
  have hsurj : Surjective π := QuotientGroup.mk_surjective
  have hproper : IsProperMap j := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hj.1.continuous, fun {K} hK ↦ ?_⟩
    have hc := (isCompact_leftOrbitMap_preimage ha x hK).image
      (QuotientGroup.continuous_mk : Continuous π)
    rw [← hjπ, preimage_comp, image_preimage_eq _ hsurj] at hc
    exact hc
  have hclosed := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hproper.continuous hinj hproper.isClosedMap
  have horbit : range j = MulAction.orbit G x := by
    change range j = range (leftOrbitMapValue x)
    rw [← hjπ, range_comp, hsurj.range_eq, image_univ]
  exact ⟨t, s, A, B, hA, hAB, c, m, hp, j, hjπ, ⟨hj, hclosed.isEmbedding⟩, hproper,
    hproper.isClosed_range, horbit, heq, closedImmersion_range_chart hj hinj hproper.isClosedMap, hr⟩

end GeoEleven
