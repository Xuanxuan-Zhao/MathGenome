import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SmoothTangentFamilies

open scoped ContDiff Manifold
open Specs.GeoEleven.SmoothTangentFamilies

namespace GeoEleven

theorem contMDiff_tangentMap_conditional : contMDiff_tangentMapType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf
  exact hf.contMDiff_tangentMap (by simp)

theorem tangentMap_comp_conditional : tangentMap_compType := by
  intro E F G M N Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg
  exact _root_.tangentMap_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))

theorem tangentBundleProd_conditional : tangentBundleProdType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨equivTangentBundleProd_eq_tangentMap_prod_tangentMap, ?_, ?_⟩
  · exact contMDiff_equivTangentBundleProd
  · exact contMDiff_equivTangentBundleProd_symm

theorem contMDiff_tangentMapFamily_conditional : contMDiff_tangentMapFamilyType := by
  intro A E F P M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, E)
  let K := 𝓘(ℝ, F)
  let lift (q : P × TangentBundle J M) : TangentBundle (I.prod J) (P × M) :=
    (equivTangentBundleProd I P J M).symm
      (Bundle.zeroSection A (TangentSpace I : P → Type _) q.1, q.2)
  have hzero : ContMDiff I I.tangent ∞ (Bundle.zeroSection A (TangentSpace I : P → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ _
  have hlift : ContMDiff (I.prod J.tangent) (I.prod J).tangent ∞ lift :=
    contMDiff_equivTangentBundleProd_symm.comp (hzero.prodMap contMDiff_id)
  have htotal : ContMDiff (I.prod J).tangent K.tangent ∞ (tangentMap (I.prod J) K f) :=
    hf.contMDiff_tangentMap (by simp)
  have heq :
      (fun q : P × TangentBundle J M => (⟨f (q.1, q.2.proj),
        mfderiv J K (fun x => f (q.1, x)) q.2.proj q.2.2⟩ : TangentBundle K N)) =
      tangentMap (I.prod J) K f ∘ lift := by
    funext q
    let slice : M → P × M := fun x => (q.1, x)
    have hslice : ContMDiff J (I.prod J) ∞ slice :=
      contMDiff_const.prodMk contMDiff_id
    change tangentMap J K (f ∘ slice) q.2 = tangentMap (I.prod J) K f (lift q)
    rw [tangentMap_comp_at q.2
      (hf.mdifferentiableAt (by simp)) (hslice.mdifferentiableAt (by simp))]
    congr 1
    exact tangentMap_prod_right
  rw [heq]
  exact htotal.comp hlift

end GeoEleven

theorem _root_.«GeoEleven».«contMDiff_tangentMap» : _root_.«Specs».«GeoEleven».«SmoothTangentFamilies».«contMDiff_tangentMapType» :=
  @_root_.«GeoEleven».«contMDiff_tangentMap_conditional»
theorem _root_.«GeoEleven».«contMDiff_tangentMapFamily» : _root_.«Specs».«GeoEleven».«SmoothTangentFamilies».«contMDiff_tangentMapFamilyType» :=
  @_root_.«GeoEleven».«contMDiff_tangentMapFamily_conditional»
theorem _root_.«GeoEleven».«tangentBundleProd» : _root_.«Specs».«GeoEleven».«SmoothTangentFamilies».«tangentBundleProdType» :=
  @_root_.«GeoEleven».«tangentBundleProd_conditional»
theorem _root_.«GeoEleven».«tangentMap_comp» : _root_.«Specs».«GeoEleven».«SmoothTangentFamilies».«tangentMap_compType» :=
  @_root_.«GeoEleven».«tangentMap_comp_conditional»
