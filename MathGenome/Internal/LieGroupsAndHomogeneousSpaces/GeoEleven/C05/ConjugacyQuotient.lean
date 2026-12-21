import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ConjugacyQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ElementInTorus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Subgroup

open Set Topology
open scoped ContDiff Manifold

namespace GeoEleven.C05

open Specs.GeoEleven.ConjugacyQuotient

private theorem isTorus_map_iff {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B]
    (S : Subgroup A) (f : A →* B) (hf : IsEmbedding f) :
    IsTorus (S.map f) ↔ IsTorus S := by
  have hcompact := hf.isCompact_iff (s := (S : Set A))
  have hconnected := hf.isInducing.isPreconnected_image (s := (S : Set A))
  constructor
  · intro h
    refine ⟨hcompact.mpr h.1, ⟨⟨1, S.one_mem⟩, hconnected.mp h.2.1.2⟩, ?_⟩
    intro x y
    apply Subtype.ext
    apply hf.injective
    change f ((x : A) * (y : A)) = f ((y : A) * (x : A))
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (h.2.2 (f.subgroupMap S x) (f.subgroupMap S y))
  · intro h
    refine ⟨hcompact.mp h.1, h.2.1.image f hf.continuous.continuousOn, ?_⟩
    intro x y
    obtain ⟨a, rfl⟩ := f.subgroupMap_surjective S x
    obtain ⟨b, rfl⟩ := f.subgroupMap_surjective S y
    simpa only [map_mul] using congrArg (f.subgroupMap S) (h.2.2 a b)

private theorem maximalTorus_map_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {T : Subgroup G} (hT : IsMaximalTorus T) (g : G) :
    IsMaximalTorus (T.map (MulAut.conj g).toMonoidHom) := by
  let e : G ≃* G := MulAut.conj g
  let H : G ≃ₜ G :=
    { e.toEquiv with
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := by
        change Continuous (fun x => g⁻¹ * x * g)
        simpa only [inv_inv] using IsTopologicalGroup.continuous_conj g⁻¹ }
  change IsMaximalTorus (e.mapSubgroup T)
  refine ⟨(isTorus_map_iff T e.toMonoidHom H.isEmbedding).mpr hT.1, ?_⟩
  intro U hU hle
  have hp : IsTorus (e.mapSubgroup.symm U) :=
    (isTorus_map_iff U e.symm.toMonoidHom H.symm.isEmbedding).mpr hU
  have heq := hT.2 _ hp (e.mapSubgroup.le_symm_apply.mpr hle)
  exact (e.mapSubgroup.apply_symm_apply U).symm.trans (congrArg e.mapSubgroup heq)

private theorem maximalTorus_subgroupOf {G : Type*} [Group G] [TopologicalSpace G]
    {S K : Subgroup G} (hS : IsMaximalTorus S) (hSK : S ≤ K) :
    IsMaximalTorus (S.subgroupOf K) := by
  have hm := Subgroup.map_subgroupOf_eq_of_le hSK
  have htorus (U : Subgroup K) : IsTorus (U.map K.subtype) ↔ IsTorus U :=
    isTorus_map_iff U K.subtype IsEmbedding.subtypeVal
  refine ⟨(htorus _).mp (hm.symm ▸ hS.1), ?_⟩
  intro U hU hle
  have hle' := Subgroup.map_mono (f := K.subtype) hle
  rw [hm] at hle'
  have heq := (hS.2 _ ((htorus U).mpr hU) hle').trans hm.symm
  exact (Subgroup.map_injective (f := K.subtype) K.subtype_injective) heq

private abbrev centralizerComponent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (t : G) : Subgroup G :=
  let C := Subgroup.centralizer ({t} : Set G)
  (Subgroup.connectedComponentOfOne C).map C.subtype

private theorem le_centralizerComponent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S : Subgroup G} {t : G}
    (hS : IsConnected (S : Set G)) (hle : S ≤ Subgroup.centralizer ({t} : Set G)) :
    S ≤ centralizerComponent t := by
  let C := Subgroup.centralizer ({t} : Set G)
  have hm := Subgroup.map_subgroupOf_eq_of_le hle
  have hp : IsPreconnected (S.subgroupOf C : Set C) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected (((S.subgroupOf C).map C.subtype : Subgroup G) : Set G)
    rw [hm]
    exact hS.2
  rw [← hm]
  exact Subgroup.map_mono (hp.subset_connectedComponent ((S.subgroupOf C).one_mem))

theorem conjugateIntoMaximalTorus : conjugateIntoMaximalTorusType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT x
  obtain ⟨S, hS, hx⟩ := exists_maximalTorus_containing_element (E := E) x
  obtain ⟨g, hg⟩ := maximalToriConjugate (E := E) S T hS hT
  refine ⟨⟨g * x * g⁻¹, ?_⟩, isConj_iff.mpr ⟨g, rfl⟩⟩
  rw [← hg]
  exact ⟨x, hx, rfl⟩

/-- A conjugator of two points of the torus can be adjusted inside the
identity component of the target point's centralizer. -/
theorem isConj_iff_weylOrbit : isConj_iff_weylOrbitType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT s t
  change IsMaximalTorus T at hT
  change IsConj (s : G) (t : G) ↔ ∃ w : WeylGroup T, weylTorusAction hT.1 w s = t
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  constructor
  · intro hst
    obtain ⟨g, hg⟩ := isConj_iff.mp hst
    let f := (MulAut.conj g).toMonoidHom
    let S := T.map f
    have hS : IsMaximalTorus S := maximalTorus_map_conj hT g
    let C := Subgroup.centralizer ({(t : G)} : Set G)
    let K := centralizerComponent (t : G)
    have hKC : K ≤ C := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
    have hC : IsClosed (C : Set G) := Set.isClosed_centralizer _
    have hK : IsClosed (K : Set G) := hC.isClosedMap_subtype_val _ isClosed_connectedComponent
    let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    have hKconn : IsConnected (K : Set G) :=
      isConnected_connectedComponent.image (C.subtype : C → G) continuous_subtype_val.continuousOn
    let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hKconn
    have le_cent {U : Subgroup G} (hU : IsTorus U) (ht : (t : G) ∈ U) : U ≤ C := by
      intro x hx
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact congrArg Subtype.val (hU.2.2 ⟨x, hx⟩ ⟨t, ht⟩)
    have hTK : T ≤ K := le_centralizerComponent hT.1.2.1 (le_cent hT.1 t.property)
    have htS : (t : G) ∈ S := ⟨s, s.property, hg⟩
    have hSK : S ≤ K := le_centralizerComponent hS.1.2.1 (le_cent hS.1 htS)
    let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
    let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    obtain ⟨L, _, c, m, l, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E) K hK
    let A : Submodule ℝ E := L.toSubmodule
    let : ChartedSpace A K := c
    let : IsManifold 𝓘(ℝ, A) ∞ K := m
    let : LieGroup 𝓘(ℝ, A) ∞ K := l
    obtain ⟨h, hh⟩ := maximalToriConjugate (E := A) (S.subgroupOf K) (T.subgroupOf K)
      (maximalTorus_subgroupOf hS hSK) (maximalTorus_subgroupOf hT hTK)
    have hcomp : K.subtype.comp (MulAut.conj h).toMonoidHom =
        (MulAut.conj (h : G)).toMonoidHom.comp K.subtype := by
      ext x
      rfl
    have hmap := congrArg (Subgroup.map K.subtype) hh
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hSK,
      Subgroup.map_subgroupOf_eq_of_le hTK] at hmap
    have hnorm : (h : G) * g ∈ Subgroup.normalizer (T : Set G) := by
      apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      have hconj : (MulAut.conj ((h : G) * g)).toMonoidHom =
          (MulAut.conj (h : G)).toMonoidHom.comp f := by
        ext x
        change ((h : G) * g) * x * ((h : G) * g)⁻¹ =
          (h : G) * (g * x * g⁻¹) * (h : G)⁻¹
        simp only [mul_inv_rev, mul_assoc]
      change T.map (MulAut.conj ((h : G) * g)).toMonoidHom = T
      rw [hconj, ← Subgroup.map_map]
      exact hmap
    let n : Subgroup.normalizer (T : Set G) := ⟨(h : G) * g, hnorm⟩
    refine ⟨weylGroupMk T n, Subtype.ext ?_⟩
    rw [weylTorusAction_mk]
    change ((h : G) * g) * (s : G) * ((h : G) * g)⁻¹ = t
    calc
      _ = (h : G) * (g * (s : G) * g⁻¹) * (h : G)⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      _ = (t : G) := by
        have hc := Subgroup.mem_centralizer_singleton_iff.mp (hKC h.property)
        rw [hg, hc, mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨w, hw⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    refine isConj_iff.mpr ⟨n, ?_⟩
    have hv := congrArg Subtype.val hw
    change ((weylTorusAction hT.1 (weylGroupMk T n) s : T) : G) = (t : G) at hv
    rwa [weylTorusAction_mk] at hv

private theorem conjugacyQuotient_t2 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    T2Space (ConjugacyQuotient G) := by
  have hopen : IsOpenQuotientMap (conjugacyProjection (G := G)) :=
    MulAction.isOpenQuotientMap_quotientMk
  apply (t2Space_iff_of_isOpenQuotientMap hopen).mpr
  let f : G × G → G × G := fun p => (p.2, p.1 * p.2 * p.1⁻¹)
  have hf : Continuous f :=
    continuous_snd.prodMk ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)
  have hr : {p : G × G | conjugacyProjection p.1 = conjugacyProjection p.2} =
      range f := by
    ext ⟨x, y⟩
    change (Quotient.mk _ x = Quotient.mk _ y) ↔ ∃ p, f p = (x, y)
    rw [Quotient.eq, ConjAct.orbitRel_conjAct, isConj_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g, x), Prod.ext rfl hg⟩
    · rintro ⟨⟨g, z⟩, hp⟩
      obtain rfl : z = x := congrArg Prod.fst hp
      exact ⟨g, congrArg Prod.snd hp⟩
  rw [hr]
  exact (isCompact_range hf).isClosed

theorem conjugacyQuotient_homeomorph : conjugacyQuotient_homeomorphType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MulAction (WeylGroup T) T := MulAction.compHom T (weylTorusAction hT.1)
  let R := MulAction.orbitRel (WeylGroup T) T
  have hrel (s t : T) : R s t ↔ conjugacyProjection (s : G) = conjugacyProjection (t : G) := by
    change R s t ↔ Quotient.mk _ (s : G) = Quotient.mk _ (t : G)
    rw [Quotient.eq, ConjAct.orbitRel_conjAct, isConj_comm, isConj_iff_weylOrbit (E := E) hT t s]
    exact MulAction.mem_orbit_iff
  let f : WeylOrbitQuotient hT.1 → ConjugacyQuotient G :=
    Quotient.lift (fun t : T => conjugacyProjection (t : G)) (fun s t h => (hrel s t).mp h)
  have hf : Continuous f :=
    (conjugacyProjection_isQuotientMap.continuous.comp continuous_subtype_val).quotient_lift _
  have hi : Function.Injective f := by
    intro x y
    obtain ⟨s, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨t, rfl⟩ := Quotient.mk_surjective y
    exact fun h => Quotient.sound ((hrel s t).mpr h)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨t, ht⟩ := conjugateIntoMaximalTorus (E := E) T hT x
    refine ⟨weylOrbitProjection hT.1 t, Quotient.sound ?_⟩
    change MulAction.orbitRel (ConjAct G) G (t : G) x
    rw [ConjAct.orbitRel_conjAct]
    exact ht.symm
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  let : CompactSpace (WeylOrbitQuotient hT.1) :=
    (weylOrbitProjection_isQuotientMap hT.1).surjective.compactSpace
      (weylOrbitProjection_isQuotientMap hT.1).continuous
  let : T2Space (ConjugacyQuotient G) := conjugacyQuotient_t2
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  exact ⟨(show Continuous e from hf).homeoOfEquivCompactToT2, fun _ => rfl⟩

end GeoEleven.C05
