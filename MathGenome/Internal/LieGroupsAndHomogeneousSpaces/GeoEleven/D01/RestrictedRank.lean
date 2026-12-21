import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanConjugacy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRank

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanFlats
open Set
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.D01.RestrictedRank

open Specs.GeoEleven
open Specs.GeoEleven.D01.CartanData
open Specs.GeoEleven.D01.AdjointPolar
open Specs.GeoEleven.D01.CartanConjugacy
open Specs.GeoEleven.D01.CartanFlats
open Specs.GeoEleven.D01.RestrictedRootDefs
open Specs.GeoEleven.D01.RestrictedRank
open AutomorphismLie

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

universe u v

private theorem expRange_subset_iff {P N : Type*} [AddCommGroup P] [Module ℝ P]
    {f : P → N} (hf : Function.Injective f) (b c : Submodule ℝ P) :
    range (fun x : b => f x.val) ⊆ range (fun x : c => f x.val) ↔ b ≤ c := by
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h (mem_range_self (f := fun z : b => f z.val) ⟨x, hx⟩)
    have hyx : y.val = x := hf hy
    exact hyx ▸ y.property
  · rintro h _ ⟨x, rfl⟩
    exact ⟨⟨x.val, h x.property⟩, rfl⟩

private theorem maximal_abelian_map_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (d : Data L) (b : Submodule ℝ (pValue L d)) :
    isMaximalAbelianValue L d (b.map (pValue L d).subtype) ↔
      isAbelianSubspaceValue L (b.map (pValue L d).subtype) ∧
      ∀ c : Submodule ℝ (pValue L d),
        isAbelianSubspaceValue L (c.map (pValue L d).subtype) → b ≤ c → c ≤ b := by
  let P := pValue L d
  constructor
  · intro hb
    refine ⟨hb.2.1, fun c hc hbc => ?_⟩
    exact (Submodule.map_le_map_iff_of_injective P.subtype_injective c b).mp
      (hb.2.2 _ (Submodule.map_subtype_le _ _) hc (Submodule.map_mono hbc))
  · rintro ⟨hb, hmax⟩
    refine ⟨Submodule.map_subtype_le _ _, hb, fun c hc hcComm hbc => ?_⟩
    let c' := c.comap P.subtype
    have hc' : c'.map P.subtype = c := (Submodule.map_comap_subtype P c).trans (inf_eq_right.mpr hc)
    have hle : b ≤ c' := Submodule.map_le_iff_le_comap.mp hbc
    have hcb := Submodule.map_mono (f := P.subtype) (hmax c' (hc' ▸ hcComm) hle)
    rwa [hc'] at hcb

set_option maxHeartbeats 1500000 in
/-- The restricted decomposition and rank theorem conditional on the Cartan
classification of connected complete totally geodesic flats. -/
theorem restrictedRank_conditional (flats : cartanFlatsType.{u,v}) : restrictedRankType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I L
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hcenter a ha
  let P : Submodule ℝ E := pValue L d
  let H := identityComponentValue L
  let Kbar := (compactSubgroupValue d).comap H.subtype
  obtain ⟨A, hA, t2, sc, F, c, m, hs, e, g, C, R, he, hg, hLC, hRC, hforward, hback⟩ :=
    flats (E := E) (G := G) d hcenter
  let K := Kbar.comap A
  let q : G → G ⧸ K := QuotientGroup.mk
  let o := q 1
  letI := t2
  letI := sc
  letI := c
  letI := m
  let J := 𝓘(ℝ, F)
  let expAtOrigin := fun x : P => q (Exponential.expValue (E := E) (G := G) x.val)
  have hExp : Function.Injective expAtOrigin := by
    obtain ⟨A', hA', hquot⟩ := CartanQuotient.cartanQuotient (E := E) (G := G) d hcenter
    have hAA' : A' = A := by
      apply MonoidHom.ext
      intro s
      apply Subtype.ext
      apply Units.ext
      let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
      intro x
      exact (hA' s x).trans (hA s x).symm
    subst A'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨polar, hpolar⟩, _⟩ := hquot
    intro x y hxy
    exact polar.injective ((hpolar x).trans (hxy.trans (hpolar y).symm))
  have hconjugate (b : Submodule ℝ L) (hb : isMaximalAbelianValue L d b) :
      ∃ k : K, b.map (adjointMap k.val) = a := by
    obtain ⟨k, hk, hmap⟩ := CartanConjugacy.subspace_conjugacy (E := E) (G := G) d hcenter a b ha hb
    refine ⟨⟨k, ?_⟩, hmap⟩
    change (A k).val ∈ compactSubgroupValue d
    refine ⟨(A k).property, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro T hT
    obtain rfl : T = thetaUnit d := mem_singleton_iff.mp hT
    apply Units.ext
    let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
    intro x
    change d.theta ((A k).val.val x) = (A k).val.val (d.theta x)
    rw [hA, hA]
    exact hk x
  refine ⟨A, hA, RestrictedRoots.rootSpace_directSum L d a ha,
    RestrictedRoots.finite_restrictedRoots L d a ha,
    (RestrictedRoots.zero_rootSpace L d a ha).2,
    RestrictedRoots.theta_rootSpace L d a ha, RestrictedRoots.bracket_rootSpace L d a ha,
    hconjugate, t2, sc, F, c, m, hs, e, g, C, he, hg, hLC, ?_⟩
  dsimp only
  let φ := fun b : Submodule ℝ P => fun x : b => expAtOrigin x.val
  let abelian := fun b : Submodule ℝ P => isAbelianSubspaceValue L (b.map P.subtype)
  have hab (b : Submodule ℝ P) :
      abelian b ↔ ∀ x y : b, (⁅(show L from x.val.val), (show L from y.val.val)⁆ : L) = 0 := by
    constructor
    · intro hb x y
      exact hb _ ⟨x.val, x.property, rfl⟩ _ ⟨y.val, y.property, rfl⟩
    · rintro hb _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hb ⟨x, hx⟩ ⟨y, hy⟩
  have hcanonical (b : Submodule ℝ P) (hb : abelian b) :
      FlatEmbedding (D := b) g.val C (φ b) ∧ o ∈ range (φ b) := by
    obtain ⟨hemb, _, ho, hgeometry⟩ := hforward b ((hab b).mp hb)
    exact ⟨⟨hemb, hgeometry⟩, ho⟩
  have hclassify {D : Type u} {M : Type v}
      [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [ConnectedSpace M]
      (i : M → G ⧸ K) (hi : FlatEmbedding (D := D) g.val C i) (p : M) (hp : i p = o) :
      ∃ b : Submodule ℝ P, abelian b ∧ range i = range (φ b) ∧
        Module.finrank ℝ D = Module.finrank ℝ b := by
    obtain ⟨hemb, gi, Ci, Ri, hInd, hLCi, hRi, hComplete, hFlat, hGeod⟩ := hi
    obtain ⟨b, hb, htan, hset⟩ :=
      hback i hemb gi Ci Ri hInd hLCi hRi hComplete hFlat hGeod p hp
    refine ⟨b, (hab b).mpr hb, hset, ?_⟩
    calc
      Module.finrank ℝ D = Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ, D) J i p).toLinearMap) :=
        (LinearMap.finrank_range_of_inj (hemb.1.2 p)).symm
      _ = Module.finrank ℝ b := by
        rw [← htan]
        exact e.finrank_map_eq b
  let flat := fun S : Set (G ⧸ K) =>
    (∃ b : Submodule ℝ P, abelian b ∧ FlatEmbedding (D := b) g.val C (φ b) ∧
      o ∈ range (φ b) ∧ S = range (φ b)) ∨
    (∃ (D : Type u) (M : Type v)
      (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D)
      (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace D M) (_ : IsManifold 𝓘(ℝ, D) ∞ M) (_ : ConnectedSpace M)
      (i : M → G ⧸ K),
      FlatEmbedding (D := D) g.val C i ∧ o ∈ range i ∧ S = range i)
  have hflat (S : Set (G ⧸ K)) :
      flat S ↔ ∃ b : Submodule ℝ P, abelian b ∧ S = range (φ b) := by
    constructor
    · rintro (⟨b, hb, _, _, hS⟩ | ⟨D, M, n, ns, fd, top, t2', sc', ch, man, conn, i, hi, ho, rfl⟩)
      · exact ⟨b, hb, hS⟩
      · obtain ⟨p, hp⟩ := ho
        obtain ⟨b, hb, hset, _⟩ := hclassify i hi p hp
        exact ⟨b, hb, hset⟩
    · rintro ⟨b, hb, rfl⟩
      exact Or.inl ⟨b, hb, (hcanonical b hb).1, (hcanonical b hb).2, rfl⟩
  have hmaximal (b : Submodule ℝ P) :
      IsMaximalFlat flat (range (φ b)) ↔ isMaximalAbelianValue L d (b.map P.subtype) := by
    rw [maximal_abelian_map_iff]
    constructor
    · intro ⟨hflatb, hmax⟩
      obtain ⟨b', hb', hEq⟩ := (hflat _).mp hflatb
      have eb : b = b' := le_antisymm
        ((expRange_subset_iff hExp b b').mp hEq.le)
        ((expRange_subset_iff hExp b' b).mp hEq.ge)
      refine ⟨eb ▸ hb', fun c hc hbc => ?_⟩
      exact (expRange_subset_iff hExp c b).mp
        (hmax _ ((hflat _).mpr ⟨c, hc, rfl⟩) ((expRange_subset_iff hExp b c).mpr hbc))
    · rintro ⟨hb, hmax⟩
      refine ⟨(hflat _).mpr ⟨b, hb, rfl⟩, ?_⟩
      intro S hS hsubset
      obtain ⟨c, hc, rfl⟩ := (hflat _).mp hS
      exact (expRange_subset_iff hExp c b).mpr (hmax c hc ((expRange_subset_iff hExp b c).mp hsubset))
  have hdim (b : Submodule ℝ P) (hb : isMaximalAbelianValue L d (b.map P.subtype)) :
      Module.finrank ℝ b = rankValue L d a ha := by
    have h := CartanConjugacy.rank_independent (E := E) (G := G) d hcenter a (b.map P.subtype) ha hb
    exact (Submodule.finrank_map_subtype_eq P b).symm.trans h.symm
  refine ⟨?_, hdim, ?_⟩
  · intro S
    constructor
    · intro hS
      have hS' : IsMaximalFlat flat S := hS
      obtain ⟨b, _, rfl⟩ := (hflat S).mp hS'.1
      exact ⟨b, (hmaximal b).mp hS', rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact (hmaximal b).mpr hb
  · intro D M _ _ _ _ _ _ _ _ _ i hi hS
    have hS' : IsMaximalFlat flat (range i) := hS
    obtain ⟨b, hb, hset⟩ := (hflat _).mp hS'.1
    have ho : o ∈ range i := hset ▸ (hcanonical b hb).2
    obtain ⟨p, hp⟩ := ho
    obtain ⟨b', _, hb', hr⟩ := hclassify i hi p hp
    exact hr.trans (hdim b' ((hmaximal b').mp (hb' ▸ hS')))

end GeoEleven.D01.RestrictedRank

universe v8_closure_fe4b79a38be59a34_u0 v8_closure_fe4b79a38be59a34_u1
theorem _root_.«GeoEleven».«D01».«RestrictedRank».«restrictedRank» : _root_.«Specs».«GeoEleven».«D01».«RestrictedRank».«restrictedRankType».{v8_closure_fe4b79a38be59a34_u0, v8_closure_fe4b79a38be59a34_u1} :=
  @_root_.«GeoEleven».«D01».«RestrictedRank».«restrictedRank_conditional».{v8_closure_fe4b79a38be59a34_u0, v8_closure_fe4b79a38be59a34_u1} (@_root_.«GeoEleven».«D01».«CartanFlats».«cartanFlats».{v8_closure_fe4b79a38be59a34_u0, v8_closure_fe4b79a38be59a34_u1})
