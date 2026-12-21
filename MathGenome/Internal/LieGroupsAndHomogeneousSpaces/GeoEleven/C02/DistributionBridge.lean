import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.DistributionBridge
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeSections
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DifferentialForms
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

open scoped Bundle ContDiff Manifold BigOperators Topology
open Set Filter Bundle
open Specs.GeoEleven.DistributionBridge

namespace GeoEleven.DistributionBridge

noncomputable section

theorem localCoefficients : localCoefficientsType := by
  classical
  intro E M _ _ _ _ _ _ k X hX hli U hU Y hY hYmem p hp
  let I := 𝓘(ℝ, E)
  let F := Fin k → ℝ
  let e := trivializationAt E (TangentSpace I : M → Type _) p
  let W := U ∩ e.baseSet
  have hW : IsOpen W := hU.inter e.open_baseSet
  have hpW : p ∈ W := ⟨hp, FiberBundle.mem_baseSet_trivializationAt' p⟩
  let A (i : Fin k) (x : M) := (e (⟨x, X i x⟩ : TangentBundle I M)).2
  let b (x : M) := (e (⟨x, Y x⟩ : TangentBundle I M)).2
  have hA (i) : ContMDiffOn I 𝓘(ℝ, E) ∞ (A i) W :=
    (e.contMDiffOn_section_iff hW inter_subset_right).mp ((hX i).contMDiffOn)
  have hb : ContMDiffOn I 𝓘(ℝ, E) ∞ b W :=
    (e.contMDiffOn_section_iff hW inter_subset_right).mp (hY.mono inter_subset_left)
  let col (i : Fin k) : F →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let T (x : M) : F →L[ℝ] E := ∑ i, (col i).smulRight (A i x)
  have hTapply (x : M) (z : F) : T x z = ∑ i, z i • A i x := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hT : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] E) ∞ T W := by
    apply contMDiffOn_finsetSum
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ F E (col i)).contDiff.contMDiff.comp_contMDiffOn
      (hA i))
  have hlin (x : M) (hx : x ∈ W) (z : F) :
      T x z = e.continuousLinearEquivAt ℝ x hx.2 (∑ i, z i • X i x) := by
    rw [hTapply, map_sum]
    congr 1
    ext i
    rw [map_smul]
    rfl
  have hi : Function.Injective (T p) := by
    intro z w h
    have hzero : T p (z - w) = 0 := by rw [map_sub, h, sub_self]
    rw [hlin p hpW, map_eq_zero_iff _ (e.continuousLinearEquivAt ℝ p hpW.2).injective] at hzero
    have hz := Fintype.linearIndependent_iff.mp (hli p) (z - w) hzero
    ext i
    exact sub_eq_zero.mp (hz i)
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let Q (x : M) : F →L[ℝ] F := P.comp (T x)
  have hQ : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) ∞ Q W :=
    ((ContinuousLinearMap.compL ℝ F E F P).contDiff.contMDiff.comp_contMDiffOn hT)
  have hQp : Q p = ContinuousLinearMap.id ℝ F := by
    ext1 z
    exact hP z
  have hinv : (Q p).IsInvertible := by
    rw [hQp]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hnear : {x | (Q x).IsInvertible} ∈ 𝓝 p :=
    ((hQ p hpW).contMDiffAt (hW.mem_nhds hpW)).continuousAt
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hinv)
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hpW) hnear)
  have hVW : V ⊆ W := fun x hx => (hVsub hx).1
  let f (x : M) : F := (Q x).inverse (P (b x))
  refine ⟨V, hV, hpV, hVW.trans inter_subset_left, fun i x => f x i, ?_, ?_⟩
  · intro i x hx
    have hQx := (hQ x (hVW hx)).contMDiffAt (hW.mem_nhds (hVW hx))
    have hbx := (hb x (hVW hx)).contMDiffAt (hW.mem_nhds (hVW hx))
    have hQinv := ((hVsub hx).2 : (Q x).IsInvertible).contDiffAt_map_inverse (n := ∞)
    have hQinv' := hQinv.comp_contMDiffAt hQx
    have hpb := P.contDiff.contDiffAt.comp_contMDiffAt hbx
    exact ((col i).contDiff.contDiffAt.comp_contMDiffAt
      (hQinv'.smul hpb)).contMDiffWithinAt
  · intro x hx
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hYmem x (hVW hx).1)
    have hTx : T x z = b x := by
      rw [hlin x (hVW hx), hz]
      rfl
    have hfx : f x = z := by
      change (Q x).inverse (P (b x)) = z
      rw [← hTx]
      exact ((hVsub hx).2 : (Q x).IsInvertible).inverse_apply_self z
    change Y x = ∑ i, f x i • X i x
    rw [hfx, hz]

section LieBracket

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)

private theorem sum_smul_bracket_mem {k : ℕ} (X : Fin k → ((x : M) → TangentSpace IE x)) (f : Fin k → M → ℝ)
    (p : M) (K : Submodule ℝ (TangentSpace IE p))
    (hX : ∀ i, ContMDiffAt IE (IE).tangent ∞ (T% (X i)) p)
    (hf : ∀ i, ContMDiffAt IE 𝓘(ℝ, ℝ) ∞ (f i) p)
    (hK : ∀ i, X i p ∈ K) (Z : (x : M) → TangentSpace IE x)
    (hbr : ∀ i, VectorField.mlieBracket IE (X i) Z p ∈ K) :
    VectorField.mlieBracket IE (fun x => ∑ i, f i x • X i x) Z p ∈ K := by
  classical
  have hterm (i : Fin k) :
      ContMDiffAt IE (IE).tangent ∞ (T% (fun x => f i x • X i x)) p :=
    (hf i).smul_section (hX i)
  suffices ∀ s : Finset (Fin k),
      VectorField.mlieBracket IE (fun x => ∑ i ∈ s, f i x • X i x) Z p ∈ K from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change VectorField.mlieBracket IE 0 Z p ∈ K
    rw [VectorField.mlieBracket_zero_left]
    exact K.zero_mem
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ContMDiffAt IE (IE).tangent ∞ (T% (fun x => ∑ j ∈ s, f j x • X j x)) p :=
      ContMDiffAt.sum_section fun j _ => hterm j
    change VectorField.mlieBracket IE
      ((fun x => f i x • X i x) + (fun x => ∑ j ∈ s, f j x • X j x)) Z p ∈ K
    rw [VectorField.mlieBracket_add_left
      ((hterm i).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    refine K.add_mem ?_ ih
    change VectorField.mlieBracket IE (f i • X i) Z p ∈ K
    rw [VectorField.mlieBracket_smul_left
      ((hf i).mdifferentiableAt (by simp)) ((hX i).mdifferentiableAt (by simp))]
    exact K.add_mem (K.smul_mem _ (hK i)) (K.smul_mem _ (hbr i))

end LieBracket

theorem bracketClosure : bracketClosureType := by
  intro E M _ _ _ _ _ _ k X hX hli hbr U hU Y Z hY hZ hYm hZm p hp
  let I := 𝓘(ℝ, E)
  obtain ⟨V, hV, hpV, _, f, hf, hYf⟩ := localCoefficients X hX hli U hU Y hY hYm p hp
  obtain ⟨W, hW, hpW, _, g, hg, hZg⟩ := localCoefficients X hX hli U hU Z hZ hZm p hp
  let K := Submodule.span ℝ (range fun i => X i p)
  let Y' (x : M) := ∑ i, f i x • X i x
  let Z' (x : M) := ∑ i, g i x • X i x
  have eY : Y =ᶠ[𝓝 p] Y' := Filter.mem_of_superset (hV.mem_nhds hpV) hYf
  have eZ : Z =ᶠ[𝓝 p] Z' := Filter.mem_of_superset (hW.mem_nhds hpW) hZg
  rw [eY.mlieBracket_vectorField_eq eZ]
  have hXK (i) : X i p ∈ K := Submodule.subset_span (mem_range_self i)
  have hXs (i) := (hX i) p
  have hfs (i) := (hf i p hpV).contMDiffAt (hV.mem_nhds hpV)
  have hgs (i) := (hg i p hpW).contMDiffAt (hW.mem_nhds hpW)
  apply sum_smul_bracket_mem X f p K hXs hfs hXK
  intro i
  rw [VectorField.mlieBracket_swap_apply]
  exact K.neg_mem (sum_smul_bracket_mem X g p K hXs hgs hXK (X i) fun j => hbr j i p)

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentBundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.DistributionData
open Specs.GeoEleven.GenomeSections

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem existsDistribution : existsDistributionType := by
  classical
  intro E M _ _ _ _ _ _ _ _ k X hX hli hbr n a S hS
  let I := 𝓘(ℝ, E)
  obtain ⟨C, B, hB⟩ := Geo06.DifferentialForms.exists_formBundles S
  obtain ⟨T, L, hL, _, hfamilies, _⟩ := GeoEleven.GenomeSections.sectionComparison a S hS
  let send (Y : (x : M) → TangentSpace I x) : SmoothManifolds.VectorFieldData.Section S :=
    fun x => L x (Y x)
  have hTA : @IsAtlas _ _ _ T.topology T.smoothAtlas := by
    letI := T.topology
    exact T.manifold.smoothStructure.property.1.1
  have hCA : @IsAtlas _ _ _ C.tangent.topology C.tangent.smoothAtlas := by
    letI := C.tangent.topology
    exact C.tangent.manifold.smoothStructure.property.1.1
  have local_iff (U : Set M) (hU : IsOpen U) (Y : (x : M) → TangentSpace I x) :
      Specs.GeoEleven.Fields.SmoothFieldOnValue I Y U ↔ IsLocalField C.tangent U (send Y) := by
    have htest := (hfamilies hS id Y).2 U hU
    constructor
    · intro h x hx
      have ht := htest.mp h x hx
      exact @SmoothManifolds.manifoldContDiffAt_comp n (n+n) (n+n) _ _ _ M _ _
        inferInstance T.topology C.tangent.topology _ _ _ _ hTA
        _ _ _ ht (SmoothManifolds.TangentBundle.identity_smooth S T C.tangent ⟨x, send Y x⟩)
    · intro h
      apply htest.mpr
      intro x hx
      exact @SmoothManifolds.manifoldContDiffAt_comp n (n+n) (n+n) _ _ _ M _ _
        inferInstance C.tangent.topology T.topology _ _ _ _ hCA
        _ _ _ (h x hx) (SmoothManifolds.TangentBundle.identity_smooth S C.tangent T ⟨x, send Y x⟩)
  let K (x : M) := Submodule.span ℝ (range fun i => send (X i) x)
  have hKI (x : M) : LinearIndependent ℝ (fun i => send (X i) x) := by
    let J : TangentSpace I x →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S x :=
      (L x).toLinearMap
    have hJ : LinearMap.ker J = ⊥ := (L x).ker
    exact @LinearIndependent.map' (Fin k) ℝ (TangentSpace I x)
      (SmoothManifolds.TangentData.TangentSpace S x) (fun i => X i x)
      inferInstance inferInstance inferInstance inferInstance inferInstance (hli x) J hJ
  have hsub : letI := C.realization.space.topology
      SmoothManifolds.ConstantRankData.IsSmoothSubbundle C.realization.space.bundle k K := by
    letI := C.realization.space.topology
    apply (Geo06.ConstantRankBundleMorphisms.isSmoothSubbundle_iff_localBasis
      C.realization.space.bundle k K).mpr
    intro p
    refine ⟨univ, isOpen_univ, mem_univ p, ⟨⟨fun q => Module.Basis.span (hKI q.val), ?_⟩⟩⟩
    intro i
    have hbasis (q : (univ : Set M)) :
        ((Module.Basis.span (hKI q.val)) i).val = send (X i) q.val :=
      Module.Basis.coe_span_apply (hKI q.val) i
    change ManifoldSmooth (openSubsetAtlas S.smoothStructure.val univ isOpen_univ)
      C.realization.space.bundle.totalManifold.smoothStructure.val
      (fun q : (univ : Set M) =>
        (⟨q.val, ((Module.Basis.span (hKI q.val)) i).val⟩ : Bundle.TotalSpace
          (SmoothManifolds.ModelData.Euclidean n) (SmoothManifolds.TangentData.TangentSpace S)))
    simp only [hbasis]
    apply (SmoothManifolds.manifoldContDiff_restrict_open ⊤ S.smoothStructure.val
      C.realization.space.bundle.totalManifold.smoothStructure.val
      (fun q => (⟨q, send (X i) q⟩ : Bundle.TotalSpace
        (SmoothManifolds.ModelData.Euclidean n) (SmoothManifolds.TangentData.TangentSpace S)))
        univ isOpen_univ).mp
    intro q hq
    have ht := (local_iff univ isOpen_univ (X i)).mp ((hX i).contMDiffOn) q hq
    exact @SmoothManifolds.manifoldContDiffAt_comp n (n+n) (n+n) _ _ _ M _ _
      inferInstance C.tangent.topology C.realization.space.topology _ _ _ _ hCA
      _ _ _ ht (C.realization.smooth_from_original ⟨q, send (X i) q⟩)
  let D : SmoothDistribution C k := ⟨K, hsub⟩
  refine ⟨C, B, D, L, hL, fun _ => rfl, ?_, hB⟩
  have hmem (x : M) (v : TangentSpace I x) :
      L x v ∈ K x ↔ v ∈ Submodule.span ℝ (range fun i => X i x) := by
    have heq : K x = Submodule.map (L x).toLinearMap
        (Submodule.span ℝ (range fun i => X i x)) := by
      rw [Submodule.map_span, ← range_comp]
      rfl
    rw [heq, Submodule.mem_map]
    exact ⟨fun ⟨w, hw, hwv⟩ => (L x).injective hwv ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  intro U hU P Q R hP hQ hR hPK hQK
  let Y (x : M) := (L x).symm (P x)
  let Z (x : M) := (L x).symm (Q x)
  have hYeq : send Y = P := funext fun x => (L x).apply_symm_apply (P x)
  have hZeq : send Z = Q := funext fun x => (L x).apply_symm_apply (Q x)
  have hY : Specs.GeoEleven.Fields.SmoothFieldOnValue I Y U :=
    (local_iff U hU Y).mpr (hYeq.symm ▸ hP)
  have hZ : Specs.GeoEleven.Fields.SmoothFieldOnValue I Z U :=
    (local_iff U hU Z).mpr (hZeq.symm ▸ hQ)
  have hRb :=
    (GeoEleven.GenomeFields.localBracketComparison a hS C.tangent L hL U hU Y Z hY hZ R).mp
      (show HasLocalBracket C.tangent U (send Y) (send Z) R by rwa [hYeq, hZeq])
  intro x hx
  change R x ∈ K x
  rw [hRb x hx, hmem]
  exact bracketClosure X hX hli hbr U hU Y Z hY hZ
    (fun y hy => (hmem y _).mp (show send Y y ∈ K y by rw [hYeq]; exact hPK y hy))
    (fun y hy => (hmem y _).mp (show send Z y ∈ K y by rw [hZeq]; exact hQK y hy)) x hx

end
end GeoEleven.DistributionBridge
