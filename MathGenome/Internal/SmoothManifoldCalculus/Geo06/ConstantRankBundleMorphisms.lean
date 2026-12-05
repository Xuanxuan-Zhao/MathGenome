import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.ConstantRankBundles

namespace Geo06.ConstantRankBundleMorphisms

open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.QuotientData
  Bundle Set Filter Module
open scoped Topology

universe u v w z t

open Specs.Geo06.ConstantRankBundleMorphisms

def SmoothBundleMorphism_conditional : SmoothBundleMorphismType.{u,v,w,z,t} :=
  SmoothBundleMorphismValue.{u,v,w,z,t}

def IsSmoothSubbundle_conditional : IsSmoothSubbundleType.{u,v,w} :=
  IsSmoothSubbundleValue.{u,v,w}

/-- The library proof constructs adapted frames for the actual kernel and
range by perturbing a generalized inverse at each base point. -/
theorem kernel_image_subbundles_conditional : kernel_image_subbundlesType.{u,v,w,z,t} :=
  _root_.SmoothManifolds.ConstantRankBundles.kernel_image_subbundles

private theorem mem_span_first_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k r : ℕ} (b : Basis (Fin r) ℝ V) (hk : k ≤ r) (x : V) :
    x ∈ Submodule.span ℝ (range (fun j : Fin k => b (j.castLE hk))) ↔
      ∀ j : Fin r, k ≤ j.val → b.equivFun x j = 0 := by
  have hRange : range (fun j : Fin k => b (j.castLE hk)) = b '' {j | j.val < k} := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.castLE hk, j.isLt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, hj⟩, rfl⟩
  rw [hRange, b.mem_span_image, Finsupp.support_subset_iff]
  simp only [mem_ofPred_eq, not_lt, Basis.equivFun_apply]

private theorem span_submodule_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} {K : Submodule ℝ V} (b : Basis (Fin k) ℝ K) :
    Submodule.span ℝ (range fun j => (b j).val) = K := by
  change Submodule.span ℝ (range (K.subtype ∘ b)) = K
  rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem extend_columns {k r : ℕ} (hk : k ≤ r)
    (f : Fin k → Euclidean r) (hf : LinearIndependent ℝ f) :
    ∃ g : Euclidean r ≃L[ℝ] Euclidean r, ∀ j : Fin k, g (Pi.single (j.castLE hk) 1) = f j := by
  let c : Fin k → Euclidean r := fun j => (Pi.basisFun ℝ (Fin r)) (j.castLE hk)
  have hc : LinearIndependent ℝ c :=
    (Pi.basisFun ℝ (Fin r)).linearIndependent.comp _ (Fin.castLE_injective hk)
  let e := (Basis.span hc).equiv (Basis.span hf) (Equiv.refl _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g.toContinuousLinearEquiv, fun j => ?_⟩
  have h := hg ((Basis.span hc) j)
  rw [Basis.equiv_apply, Equiv.refl_apply, Basis.coe_span_apply, Basis.coe_span_apply] at h
  change g (Pi.single (j.castLE hk) 1) = f j
  simpa only [c, Pi.basisFun_apply] using h.symm

section Bundle

variable {n r : ℕ} {a : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifolds.AtlasData.SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {k : ℕ} {K : (p : M) → Submodule ℝ (E p)}

private theorem localBasis_of_adapted (hK : IsSmoothSubbundle B k K) :
    SmoothSubbundle B K k := by
  intro p
  obtain ⟨hk, U, hU, hp, b, hb⟩ := hK p
  let f (q : U) (j : Fin k) := b.basis q (j.castLE hk)
  have hli (q : U) : LinearIndependent ℝ (f q) :=
    (b.basis q).linearIndependent.comp _ (Fin.castLE_injective hk)
  have hspan (q : U) : Submodule.span ℝ (range (f q)) = K q.val := by
    ext x
    exact (mem_span_first_iff (b.basis q) hk x).trans (hb q x).symm
  let basis (q : U) : Basis (Fin k) ℝ (K q.val) :=
    (Basis.span (hli q)).map (LinearEquiv.ofEq _ _ (hspan q))
  have hval (q : U) (j : Fin k) : (basis q j).val = b.section_ (j.castLE hk) q := by
    change ((Basis.span (hli q)) j).val = b.section_ (j.castLE hk) q
    rw [Basis.coe_span_apply]
    exact b.basis_eq q (j.castLE hk)
  refine ⟨U, hU, hp, ⟨⟨basis, fun j => ?_⟩⟩⟩
  simpa only [hval] using b.smooth (j.castLE hk)

private theorem adapted_of_localBasis (hK : SmoothSubbundle B K k) :
    IsSmoothSubbundle B k K := by
  classical
  intro p
  obtain ⟨U, hU, hp, ⟨bK⟩⟩ := hK p
  obtain ⟨i, hi⟩ := B.covers p
  let pU : U := ⟨p, hp⟩
  let atPoint : Fin k → Euclidean r :=
    fun j => B.fiberCoordinates i p hi (bK.basis pU j).val
  have hIndependent : LinearIndependent ℝ atPoint :=
    (bK.basis pU).linearIndependent.map'
      ((B.fiberCoordinates i p hi).toLinearMap.comp (K p).subtype)
      (LinearMap.ker_eq_bot.mpr ((B.fiberCoordinates i p hi).injective.comp Subtype.val_injective))
  have hk : k ≤ r := by
    simpa using hIndependent.fintype_card_le_finrank
  obtain ⟨g, hg⟩ := extend_columns hk atPoint hIndependent
  let sectionVector (j : Fin k) : U → Euclidean r :=
    SmoothManifolds.Frames.sectionCoordinates B U i (fun q => (bK.basis q j).val)
  let column (l : Fin r) (q : M) : Euclidean r :=
    if hl : l.val < k then SmoothManifolds.FrameData.totalize (sectionVector ⟨l.val, hl⟩) q
    else g (Pi.single l 1)
  let T (q : M) : Euclidean r →L[ℝ] Euclidean r :=
    ∑ l : Fin r, (ContinuousLinearMap.proj l).smulRight (column l q)
  have hColumn (q : M) (l : Fin r) : T q (Pi.single l 1) = column l q := by
    simp [T, Pi.single_apply]
  have hT (q : M) (hq : q ∈ U ∩ B.baseSet i) :
      VectorSmoothAt S.smoothStructure.val T q := by
    apply VectorSmoothAt.sum
    intro l
    have hcol : VectorSmoothAt S.smoothStructure.val (column l) q := by
      dsimp only [column]
      split
      · rename_i hl
        exact (SmoothManifolds.Frames.sectionCoordinates_smoothAt B U hU i
          (fun y => (bK.basis y ⟨l.val, hl⟩).val) ⟨q, hq.1⟩ hq.2
          (bK.smooth ⟨l.val, hl⟩ ⟨q, hq.1⟩)).totalize hU
      · exact VectorSmoothAt.const _ _ _
    exact hcol.postcomp (contDiff_const.smulRight contDiff_id)
  have hTp : T p = g.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro l
    change T p ((Pi.basisFun ℝ (Fin r)) l) = g ((Pi.basisFun ℝ (Fin r)) l)
    rw [Pi.basisFun_apply, hColumn]
    by_cases hl : l.val < k
    · simp only [column, dite_eq_left hl, totalize_of_mem _ _ hp]
      exact (hg ⟨l.val, hl⟩).symm
    · exact dite_eq_right hl
  have hOpen : IsOpen (U ∩ B.baseSet i) :=
    hU.inter (B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet)
  have hInv : (T p).IsInvertible := hTp ▸ ContinuousLinearMap.isInvertible_equiv
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ U ∩ B.baseSet i ∧ (T q).IsInvertible :=
    Filter.Eventually.and (hOpen.mem_nhds ⟨hp, hi⟩)
      ((hT p ⟨hp, hi⟩).1.eventually hInv.eventually_nhds)
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hNear
  let L (q : W) : Euclidean r ≃L[ℝ] Euclidean r := (hWsub q.property).2.choose
  have hL (q : W) : (L q).toContinuousLinearMap = T q.val := (hWsub q.property).2.choose_spec
  have hLSmooth : VectorSmooth (openSubsetAtlas S.smoothStructure.val W hW)
      (fun q => (L q).toContinuousLinearMap) := by
    intro q
    exact (SmoothManifolds.ConstantRankBundles.vectorSmoothAt_subtype hW q
      (hT q.val (hWsub q.property).1)).congr (Eventually.of_forall fun y => (hL y).symm)
  have hWi : W ⊆ B.baseSet i := fun _ h => (hWsub h).1.2
  obtain ⟨b, hb⟩ := SmoothManifolds.ConstantRankBundles.localFrame_of_coordinates B i W hW hWi L
    hLSmooth
  refine ⟨hk, W, hW, hpW, b, fun q x => ?_⟩
  let qU : U := ⟨q.val, (hWsub q.property).1.1⟩
  have hFirst (j : Fin k) : b.basis q (j.castLE hk) = (bK.basis qU j).val := by
    rw [hb q, Basis.map_apply, Pi.basisFun_apply]
    apply (B.fiberCoordinates i q.val (hWi q.property)).injective
    change B.fiberCoordinates i q.val (hWi q.property)
      ((B.fiberCoordinates i q.val (hWi q.property)).symm (L q (Pi.single (j.castLE hk) 1))) = _
    rw [LinearEquiv.apply_symm_apply]
    change (L q).toContinuousLinearMap _ = _
    rw [hL, hColumn]
    rw [show column (j.castLE hk) q.val = sectionVector j qU by
      simp only [column, Fin.val_castLE, dite_eq_left j.isLt]
      exact SmoothManifolds.FrameData.totalize_of_mem (sectionVector j) q.val qU.property]
    exact (SmoothVectorBundle.fiberCoordinates_apply B i q.val (hWi q.property) _).symm
  have hspan : Submodule.span ℝ (range (fun j : Fin k => b.basis q (j.castLE hk))) = K q.val := by
    rw [show (fun j : Fin k => b.basis q (j.castLE hk)) =
      (fun j => (bK.basis qU j).val) from funext hFirst]
    exact span_submodule_basis (bK.basis qU)
  rw [← hspan]
  exact mem_span_first_iff (b.basis q) hk x

end Bundle

/-- A local smooth basis of the submodules completes to an adapted ambient frame. -/
theorem isSmoothSubbundle_iff_localBasis_conditional : isSmoothSubbundle_iff_localBasisType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B k K
  exact ⟨localBasis_of_adapted, adapted_of_localBasis⟩

end Geo06.ConstantRankBundleMorphisms

universe v8_closure_549b8c1043668382_u0 v8_closure_549b8c1043668382_u1 v8_closure_549b8c1043668382_u2 v8_closure_549b8c1043668382_u3 v8_closure_549b8c1043668382_u4
def _root_.«Geo06».«ConstantRankBundleMorphisms».«IsSmoothSubbundle» : _root_.«Specs».«Geo06».«ConstantRankBundleMorphisms».«IsSmoothSubbundleType».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2} :=
  @_root_.«Geo06».«ConstantRankBundleMorphisms».«IsSmoothSubbundle_conditional».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2}
def _root_.«Geo06».«ConstantRankBundleMorphisms».«SmoothBundleMorphism» : _root_.«Specs».«Geo06».«ConstantRankBundleMorphisms».«SmoothBundleMorphismType».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2, v8_closure_549b8c1043668382_u3, v8_closure_549b8c1043668382_u4} :=
  @_root_.«Geo06».«ConstantRankBundleMorphisms».«SmoothBundleMorphism_conditional».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2, v8_closure_549b8c1043668382_u3, v8_closure_549b8c1043668382_u4}
theorem _root_.«Geo06».«ConstantRankBundleMorphisms».«isSmoothSubbundle_iff_localBasis» : _root_.«Specs».«Geo06».«ConstantRankBundleMorphisms».«isSmoothSubbundle_iff_localBasisType».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2} :=
  @_root_.«Geo06».«ConstantRankBundleMorphisms».«isSmoothSubbundle_iff_localBasis_conditional».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2}
theorem _root_.«Geo06».«ConstantRankBundleMorphisms».«kernel_image_subbundles» : _root_.«Specs».«Geo06».«ConstantRankBundleMorphisms».«kernel_image_subbundlesType».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2, v8_closure_549b8c1043668382_u3, v8_closure_549b8c1043668382_u4} :=
  @_root_.«Geo06».«ConstantRankBundleMorphisms».«kernel_image_subbundles_conditional».{v8_closure_549b8c1043668382_u0, v8_closure_549b8c1043668382_u1, v8_closure_549b8c1043668382_u2, v8_closure_549b8c1043668382_u3, v8_closure_549b8c1043668382_u4}
