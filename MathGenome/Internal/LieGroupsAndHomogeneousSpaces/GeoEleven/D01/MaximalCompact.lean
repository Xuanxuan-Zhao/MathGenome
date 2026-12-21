import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.MaximalCompact
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CompactFixedPoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import Mathlib.Analysis.Convex.Contractible

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanMetric
open Set Function
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.D01.MaximalCompact

open Specs.GeoEleven
open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.MaximalCompact
open AutomorphismLie CartanData AdjointPolar ReductiveTensors InvariantTensors
open RiemannianDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

private theorem conjugate_eq_of_le {E A G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {K : Subgroup G} [ChartedSpace A K] [IsManifold 𝓘(ℝ, A) ∞ K]
    [ConnectedSpace K] [CompactSpace K]
    (hi : SmoothImmersion 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : K → G))
    (r : G → K) (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ r) (hrK : ∀ k : K, r k = k)
    (g : G) (hle : K.map (MulAut.conj g⁻¹).toMonoidHom ≤ K) :
    K.map (MulAut.conj g⁻¹).toMonoidHom = K := by
  letI : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, A)
  let c : G ≃ₘ⟮I, I⟯ G :=
    ⟨(MulAut.conj g⁻¹).toEquiv,
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const,
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const⟩
  let f : K → K := fun k => ⟨c k, hle ⟨k, k.2, rfl⟩⟩
  have hfr : f = r ∘ c ∘ Subtype.val := funext fun k => (hrK (f k)).symm
  have hf : ContMDiff J J ∞ f := by
    rw [hfr]
    exact hr.comp (c.contMDiff.comp hi.1)
  -- Ambient conjugation and the inclusion have injective differentials.
  have hinj (k : K) : Injective (mfderiv J J f k) := by
    have hc := (c.mfderivToContinuousLinearEquiv (by simp) k.val).injective
    have h₁ : Injective (mfderiv J I (c ∘ Subtype.val : K → G) k) := by
      rw [mfderiv_comp k (c.contMDiff.mdifferentiableAt (by simp)) (hi.1.mdifferentiableAt (by simp))]
      exact hc.comp (hi.2 k)
    have heq : (Subtype.val : K → G) ∘ f = c ∘ Subtype.val := rfl
    rw [← heq, mfderiv_comp k (hi.1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at h₁
    intro x y hxy
    exact h₁ (congrArg (mfderiv J I (Subtype.val : K → G) (f k)) hxy)
  have hloc : IsLocalDiffeomorph J J ∞ f := by
    intro k
    exact (GeoEleven.localInverse (E := A) (F := A) (x := k) hf
      ⟨hinj k, LinearMap.injective_iff_surjective.mp (hinj k)⟩).choose
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hall := IsClopen.eq_univ ⟨hclosed, hloc.isOpen_range⟩ (range_nonempty f)
  refine le_antisymm hle ?_
  intro k hk
  obtain ⟨x, hx⟩ : (⟨k, hk⟩ : K) ∈ range f := by rw [hall]; exact mem_univ _
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

set_option maxHeartbeats 1800000 in
/-- Every compact subgroup is conjugate into the Cartan subgroup, which is maximal compact. -/
theorem maximalCompact.{u,v} : maximalCompactType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  dsimp only
  intro d hZ
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨a, ha, ht, hsc, F, c, m, _, ⟨polar, _⟩, hs, _, b, C, R, _, _, hsymm,
    hLC, hR, _, _, _, hsec⟩ := GeoEleven.D01.CartanMetric.cartanMetric.{u,v} (E := E) (G := G) d hZ
  let H := identityComponentValue L
  let Kbar := (compactSubgroupValue d).comap H.subtype
  let K := Kbar.comap a
  let M := G ⧸ K
  let q : G → M := QuotientGroup.mk
  letI : T2Space M := ht
  letI : SecondCountableTopology M := hsc
  letI : ChartedSpace F M := c
  let J := 𝓘(ℝ, F)
  letI : IsManifold J ∞ M := m
  letI : ContractibleSpace M := polar.symm.toHomeomorph.contractibleSpace
  letI : SimplyConnectedSpace M := inferInstance
  letI : ConnectedSpace M := inferInstance
  have hcomplete := GeoEleven.SymmetricComplete.complete hsymm
  have hconj (Q : Subgroup G) (hQ : IsCompact (Q : Set G)) :
      ∃ g : G, Q.map (MulAut.conj g⁻¹).toMonoidHom ≤ K := by
    letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
    letI : ContMDiffSMul I J ∞ G M := hs
    letI : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
    have hisom (k : Q) : ∃ f : RiemannianIsometryValue b.val b.val, ∀ x : M, f.val x = k • x := by
      refine ⟨⟨cosetLeftValue K hs k.val, ?_⟩, fun _ => rfl⟩
      ext x v w
      exact b.property k.val x v w
    obtain ⟨_, _, _, p, _, _, hfixed⟩ :=
      GeoEleven.CompactFixedPoint.compactFixedPoint b.val C hLC R hR hsec hcomplete hisom (q 1)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    refine ⟨g, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have heq : q g = q (k * g) := (hfixed ⟨k, hk⟩).symm
    simpa only [MulAut.conj_apply, MulEquiv.coe_toMonoidHom, inv_inv, mul_assoc] using
      (QuotientGroup.eq.mp heq : g⁻¹ * (k * g) ∈ K)
  obtain ⟨a', ha', hKc, hKconn, _, _, T, _, chartK, manK, _, hi, _,
    ⟨product, hproduct, _⟩, _⟩ :=
    GeoEleven.D01.CartanPolar.cartanPolar (E := E) (G := G) d hZ
  have haa : a' = a := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    apply DFunLike.ext
    intro x
    exact (ha' g x).trans (ha g x).symm
  subst a'
  let A : Submodule ℝ E := T.toSubmodule
  let P : Submodule ℝ E := pValue L d
  let IK := 𝓘(ℝ, A)
  letI : ChartedSpace A K := chartK
  letI : IsManifold IK ∞ K := manK
  letI : ConnectedSpace K := hKconn
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  -- The first polar coordinate gives a smooth retraction onto K.
  let r : G → K := fun g => (product.symm g).1
  have hr : ContMDiff I IK ∞ r := contMDiff_fst.comp product.symm.contMDiff
  have hrK (k : K) : r k = k := by
    have hk : product (k, (0 : P)) = k := by
      rw [hproduct]
      change k.val * GeoEleven.Exponential.exp (0 : E) = k.val
      rw [GeoEleven.Exponential.exp_zero, mul_one]
    exact congrArg Prod.fst ((congrArg product.symm hk).symm.trans (product.symm_apply_apply _))
  have hmapCompact (Q : Subgroup G) (hq : IsCompact (Q : Set G)) (g : G) :
      IsCompact (Q.map (MulAut.conj g).toMonoidHom : Set G) :=
    hq.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hmapConj (Q : Subgroup G) (g : G) :
      (Q.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = Q := by
    rw [Subgroup.map_map]
    have h : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom = MonoidHom.id G := by
      ext x
      simp [MulAut.conj_apply, mul_assoc]
    rw [h, Subgroup.map_id]
  refine ⟨a, ha, ⟨hKc, ?_⟩, hconj, ?_⟩
  · intro Q hQ hKQ
    obtain ⟨g, hg⟩ := hconj Q hQ
    have hle := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hKQ
    have he := conjugate_eq_of_le (E := E) (A := A) (K := K) hi.1 r hr hrK g (hle.trans hg)
    have h : Q.map (MulAut.conj g⁻¹).toMonoidHom = K := le_antisymm hg (he.ge.trans hle)
    calc
      Q = K.map (MulAut.conj g).toMonoidHom := (hmapConj Q g).symm.trans (congrArg _ h)
      _ = K := (congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) he).symm.trans (hmapConj K g)
  · intro Q hQ
    obtain ⟨g, hg⟩ := hconj Q hQ.1
    have hle : Q ≤ K.map (MulAut.conj g).toMonoidHom := by
      rw [← hmapConj Q g]
      exact Subgroup.map_mono hg
    have he := hQ.2 _ (hmapCompact K hKc g) hle
    refine ⟨g, ?_⟩
    nth_rw 1 [← he]
    simpa only [inv_inv] using hmapConj K g⁻¹

end GeoEleven.D01.MaximalCompact
