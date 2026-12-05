import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ImmersionNormalBundle
import Batteries.Tactic.OpenPrivate

/-! Vertical differentiation and normalization of tubular parametrizations. -/

set_option autoImplicit false

noncomputable section

namespace Geo06.TubularParametrizations

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData
open Bundle Filter Set
open scoped Topology

open Specs.Geo06.TubularParametrizations

universe u v

abbrev NormalFiber := @Specs.Geo06.TubularParametrizations.NormalFiber.{u}
abbrev NormalTotal := @Specs.Geo06.TubularParametrizations.NormalTotal.{u}
abbrev normalTopology := @Specs.Geo06.TubularParametrizations.normalTopology.{u}
abbrev normalBundle := @Specs.Geo06.TubularParametrizations.normalBundle.{u}
abbrev normalProjection := @Specs.Geo06.TubularParametrizations.normalProjection.{u}
abbrev fiberRay := @Specs.Geo06.TubularParametrizations.fiberRay.{u}
abbrev IsVerticalTangent := @Specs.Geo06.TubularParametrizations.IsVerticalTangent.{u,v}
abbrev Tube := @Specs.Geo06.TubularParametrizations.Tube.{u,v}
abbrev Tube.IsVerticalImage := @Specs.Geo06.TubularParametrizations.Tube.IsVerticalImage.{u,v}
abbrev NormalizedTube := @Specs.Geo06.TubularParametrizations.NormalizedTube.{u}
abbrev UnnormalizedTube := @Specs.Geo06.TubularParametrizations.UnnormalizedTube.{u,v}

theorem normalBundle_exists : normalBundle_existsType.{u} := by
  intro m n a b M _ s S A he
  exact ImmersionNormalBundle.exists_normal S A Subtype.val he.2 he.1.1

private theorem fiberRay_smoothAt_zero
    {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type v} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (p : P) (w : E p) :
    CurveSmoothAt B.totalManifold ⟨p, 0⟩ .twoSided (fiberRay p w) := by
  obtain ⟨i, hi⟩ := B.covers p
  let e := B.trivialization i
  have hpe : p ∈ e.baseSet := by simpa only [e, B.trivialization_baseSet] using hi
  let z := (e ⟨p, w⟩).2
  let k : ℝ → P × (ℝ × Euclidean r) := fun t => (p, (t, z))
  let g : P × (ℝ × Euclidean r) → TotalSpace (Euclidean r) E :=
    fun q => ⟨q.1, q.2.1 • e.symm q.1 q.2.2⟩
  have hw : e.symm p z = w := e.symm_apply_apply_mk hpe w
  have hgk : g ∘ k = fiberRay p w := by
    funext t
    simp only [Function.comp_apply, g, k, hw]
    rfl
  have hzero : fiberRay (r := r) p w 0 = ⟨p, 0⟩ := by simp [fiberRay, Specs.Geo06.TubularParametrizations.fiberRay]
  have hg0 : g (k 0) = ⟨p, 0⟩ := (congrFun hgk 0).trans hzero
  have hg := B.smul_smooth i (k 0) hi
  have hk : Continuous k :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  refine ⟨hzero, ?_, ?_⟩
  · rw [← hgk]
    exact ((show ContinuousAt g (k 0) from hg.1).comp hk.continuousAt).continuousWithinAt
  intro d hd hdp
  obtain ⟨c, hc, hcp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨V, hV, hpV, F, hF, hEq⟩ :=
    hg.2 c hc d hd hcp (by change g (k 0) ∈ d.source; rw [hg0]; exact hdp)
  let K : ℝ → Euclidean m × (ℝ × Euclidean r) := fun t => ((c p).val, (t, z))
  have hK : ContDiff ℝ (⊤ : ℕ∞) K :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  refine ⟨K ⁻¹' V, hV.preimage hK.continuous, hpV,
    F ∘ K, hF.comp hK.contDiffOn (mapsTo_preimage _ _), ?_⟩
  have heq := hEq.comp_tendsto hk.continuousAt
  change (fun t : ℝ => (d (fiberRay p w t)).val) =ᶠ[𝓝[univ] 0] F ∘ K
  rw [nhdsWithin_univ, ← hgk]
  exact heq.symm

theorem verticalTangent_existsUnique : @verticalTangent_existsUniqueType.{u,v} := by
  intro m r a P _ S ι E _ _ _ B p w
  exact SmoothManifolds.smooth_curve_defines_derivation B.totalManifold ⟨p, 0⟩
    .twoSided (fiberRay p w) (fiberRay_smoothAt_zero (r := r) B p w)

/-- A smooth germ can be composed with a two-sided smooth curve through its base point. -/
private theorem curve_smooth_comp_at
    {d e : ℕ} {c k : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {Xₛ : SmoothManifold d c X} {Yₛ : SmoothManifold e k Y}
    {p : X} {γ : ℝ → X} {f : X → Y}
    (hγ : CurveSmoothAt Xₛ p .twoSided γ)
    (hf : ManifoldSmoothAt Xₛ.smoothStructure.val Yₛ.smoothStructure.val f p) :
    CurveSmoothAt Yₛ (f p) .twoSided (f ∘ γ) := by
  have ht := hγ.2.1.tendsto
  change Tendsto γ (𝓝[univ] 0) (𝓝 (γ 0)) at ht
  rw [nhdsWithin_univ, hγ.1] at ht
  refine ⟨congrArg f hγ.1, hf.1.comp_continuousWithinAt_of_eq hγ.2.1 hγ.1, ?_⟩
  intro j hj hpj
  obtain ⟨i, hi, hpi⟩ := Xₛ.smoothStructure.property.1.1 p
  obtain ⟨W, hW, h0W, G, hG, hEqG⟩ := hγ.2.2 i hi hpi
  obtain ⟨V, hV, hpV, H, hH, hEqH⟩ := hf.2 i hi j hj hpi hpj
  change (fun t => (i (γ t)).val) =ᶠ[𝓝[univ] 0] G at hEqG
  rw [nhdsWithin_univ] at hEqG
  have hG0 : G 0 = (i p).val := by
    simpa only [hγ.1] using hEqG.eq_of_nhds.symm
  refine ⟨W ∩ G ⁻¹' V, hG.continuousOn.isOpen_inter_preimage hW hV,
    ⟨h0W, by simpa only [mem_preimage, hG0] using hpV⟩,
    H ∘ G, hH.comp (hG.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
  change _ =ᶠ[𝓝[univ] 0] _
  rw [nhdsWithin_univ]
  exact (hEqH.comp_tendsto ht).symm.trans (hEqG.fun_comp H)

theorem verticalImage_existsUnique : @verticalImage_existsUniqueType.{u,v} := by
  intro m n r a b M _ s S A ι E _ _ _ B θ p v
  have hγ := curve_smooth_comp_at (fiberRay_smoothAt_zero (r := r) B p v)
    (θ.smooth ⟨p, 0⟩ (θ.zero_mem p))
  rw [θ.zero_eq p] at hγ
  exact SmoothManifolds.smooth_curve_defines_derivation A p.val .twoSided
    (θ.map ∘ fiberRay p v) hγ

section Differential

open private scalar_comp_at germPullbackRaw
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

variable {d e : ℕ} {c k : ModelKind} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]
  {Xₛ : SmoothManifold d c X} {Yₛ : SmoothManifold e k Y}
  {p : X} {f : X → Y}

/-- A pointwise smooth map pulls back the algebra of smooth germs at its image. -/
private def pullbackSmoothGerm
    (hf : ManifoldSmoothAt Xₛ.smoothStructure.val Yₛ.smoothStructure.val f p) :
    SmoothGerm Yₛ (f p) →ₐ[ℝ] SmoothGerm Xₛ p :=
  ((germPullbackRaw f p hf.1).comp (smoothGermAlgebra Yₛ (f p)).val).codRestrict
    (smoothGermAlgebra Xₛ p) (by
      intro h
      obtain ⟨g, hg, hrep⟩ :=
        (TangentDerivations.mem_smoothGermAlgebra_iff Yₛ (f p) h.val).mp h.property
      change germPullbackRaw f p hf.1 h.val ∈ smoothGermAlgebra Xₛ p
      rw [hrep]
      exact Algebra.subset_adjoin ⟨g ∘ f, scalar_comp_at hf hg, rfl⟩)

private theorem pullbackSmoothGerm_rep
    (hf : ManifoldSmoothAt Xₛ.smoothStructure.val Yₛ.smoothStructure.val f p)
    (h : SmoothGerm Yₛ (f p)) {g : Y → ℝ} (hg : Germ.ofFun g = h.val) :
    Germ.ofFun (g ∘ f) = (pullbackSmoothGerm hf h).val := by
  change Germ.ofFun (g ∘ f) = germPullbackRaw f p hf.1 h.val
  rw [← hg]
  rfl

private theorem localDifferential_existsUnique
    (hf : ManifoldSmoothAt Xₛ.smoothStructure.val Yₛ.smoothStructure.val f p) :
    ∃! L, IsDifferential Xₛ Yₛ f p L := by
  let φ := pullbackSmoothGerm hf
  have hval (h : SmoothGerm Yₛ (f p)) : germEvaluation Xₛ p (φ h) =
      germEvaluation Yₛ (f p) h := by
    change (germPullbackRaw f p hf.1 h.val).value = h.val.value
    induction h.val using Germ.inductionOn with | _ g => rfl
  let L : TangentSpace Xₛ p →ₗ[ℝ] TangentSpace Yₛ (f p) :=
    { toFun := fun w => ⟨w.val.comp φ.toLinearMap, by
        intro g h
        change w.val (φ (g * h)) = _
        rw [map_mul, w.property]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hval]⟩
      map_add' := by intros; apply Subtype.ext; apply LinearMap.ext; intro h; rfl
      map_smul' := by intros; apply Subtype.ext; apply LinearMap.ext; intro h; rfl }
  have hL : IsDifferential Xₛ Yₛ f p L := by
    intro v h j g hg hj
    have heq : φ h = j := Subtype.ext ((pullbackSmoothGerm_rep hf h hg).symm.trans hj)
    change v.val (φ h) = v.val j
    rw [heq]
  refine ⟨L, hL, fun K hK => ?_⟩
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  obtain ⟨g, _, hg⟩ :=
    (TangentDerivations.mem_smoothGermAlgebra_iff Yₛ (f p) h.val).mp h.property
  exact hK w h (φ h) g hg.symm (pullbackSmoothGerm_rep hf h hg.symm)

private theorem localDifferential_curve
    (hf : ManifoldSmoothAt Xₛ.smoothStructure.val Yₛ.smoothStructure.val f p)
    {L : TangentSpace Xₛ p →ₗ[ℝ] TangentSpace Yₛ (f p)}
    (hL : IsDifferential Xₛ Yₛ f p L) {γ : ℝ → X} {w : TangentSpace Xₛ p}
    (hγ : CurveRepresentsDerivation Xₛ p .twoSided γ w) :
    CurveRepresentsDerivation Yₛ (f p) .twoSided (f ∘ γ) (L w) := by
  refine ⟨curve_smooth_comp_at hγ.1 hf, ?_⟩
  intro h g hg
  have hrep := pullbackSmoothGerm_rep hf h hg
  rw [hL w h _ g hg hrep]
  exact hγ.2 _ (g ∘ f) hrep

end Differential

private theorem curveRepresents_transport
    {n : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : SmoothManifold n b M} {p q : M} {γ : ℝ → M}
    {w : TangentSpace A p} (heq : p = q)
    (h : CurveRepresentsDerivation A p .twoSided γ w) :
    CurveRepresentsDerivation A q .twoSided γ (heq ▸ w) := by
  subst q
  exact h

theorem verticalImage_differential : @verticalImage_differentialType.{u,v} := by
  intro m n r a b M _ s S A ι E _ _ _ B θ p v
  have hf := θ.smooth ⟨p, 0⟩ (θ.zero_mem p)
  obtain ⟨L, hL, hUnique⟩ := localDifferential_existsUnique hf
  refine ⟨L, ⟨hL, ?_⟩, fun D hD => hUnique D hD.1⟩
  intro w hw
  have h := localDifferential_curve hf hL hw
  unfold Specs.Geo06.TubularParametrizations.Tube.IsVerticalImage
  exact curveRepresents_transport (θ.zero_eq p) h

theorem normalize_exists : @normalize_existsType.{u,v} := by
  intro m n r a b M _ s S A ι E _ _ _ B N θ
  letI := normalTopology N
  let f : TotalSpace (Euclidean r) E → NormalTotal N :=
    fun z => ⟨z.proj, θ.normalIso.equiv z.proj z.snd⟩
  let g : NormalTotal N → TotalSpace (Euclidean r) E :=
    fun z => ⟨z.proj, (θ.normalIso.equiv z.proj).symm z.snd⟩
  have hgf : Function.LeftInverse g f := by
    rintro ⟨p, w⟩
    change TotalSpace.mk p ((θ.normalIso.equiv p).symm (θ.normalIso.equiv p w)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hfg : Function.LeftInverse f g := by
    rintro ⟨p, w⟩
    change TotalSpace.mk p (θ.normalIso.equiv p ((θ.normalIso.equiv p).symm w)) = _
    rw [LinearEquiv.apply_symm_apply]
  let W := g ⁻¹' θ.tube.source
  have hW : IsOpen W :=
    θ.tube.open_source.preimage (continuous_iff_continuousAt.mpr
      (fun z => (θ.normalIso.inverse_smooth z).1))
  have hg : BijOn g W θ.tube.source :=
    ⟨mapsTo_preimage _ _, hfg.injective.injOn, fun y hy =>
      ⟨f y, by change g (f y) ∈ θ.tube.source; rwa [hgf y], hgf y⟩⟩
  let hBij := θ.tube.bijOn.comp hg
  let inv : θ.tube.target → TotalSpace (Euclidean r) E :=
    fun y => ((θ.tube.bijOn.equiv θ.tube.map).symm y).val
  have hinv : (fun y => ((hBij.equiv (θ.tube.map ∘ g)).symm y).val) = f ∘ inv := by
    funext y
    let x := (hBij.equiv (θ.tube.map ∘ g)).symm y
    have hx : g x.val ∈ θ.tube.source := x.property
    have hy : inv y ∈ θ.tube.source := ((θ.tube.bijOn.equiv θ.tube.map).symm y).property
    have hx_eq : θ.tube.map (g x.val) = y.val :=
      congrArg Subtype.val ((hBij.equiv (θ.tube.map ∘ g)).apply_symm_apply y)
    have hy_eq : θ.tube.map (inv y) = y.val :=
      congrArg Subtype.val ((θ.tube.bijOn.equiv θ.tube.map).apply_symm_apply y)
    change x.val = f (inv y)
    rw [← hfg x.val, θ.tube.bijOn.injOn hx hy (hx_eq.trans hy_eq.symm)]
  have hgzero (p : s) : g ⟨p, 0⟩ = ⟨p, 0⟩ := by
    change TotalSpace.mk p ((θ.normalIso.equiv p).symm 0) = _
    rw [LinearEquiv.map_zero]
  let τ : Specs.Geo06.TubularParametrizations.Tube (normalBundle N) A :=
    { source := W
      target := θ.tube.target
      open_source := hW
      open_target := θ.tube.open_target
      map := θ.tube.map ∘ g
      bijOn := hBij
      smooth := ManifoldMaps.manifoldContDiffOn_comp _ _ _ _
        B.totalManifold.smoothStructure.property.1.1 g θ.tube.map W θ.tube.source
        hW θ.tube.open_source hg.mapsTo (fun z _ => θ.normalIso.inverse_smooth z) θ.tube.smooth
      inverse_smooth := by
        rw [hinv]
        exact ManifoldMaps.manifoldContDiff_comp _ _ _ _
          B.totalManifold.smoothStructure.property.1.1 inv f
          θ.tube.inverse_smooth θ.normalIso.smooth
      zero_mem := fun p => by
        change g ⟨p, 0⟩ ∈ θ.tube.source
        rw [hgzero]
        exact θ.tube.zero_mem p
      zero_eq := fun p => by
        change θ.tube.map (g ⟨p, 0⟩) = p.val
        rw [hgzero]
        exact θ.tube.zero_eq p }
  refine ⟨⟨τ, ?_⟩, rfl, rfl, fun z _ => rfl⟩
  intro p w
  let v := (θ.normalIso.equiv p).symm w
  obtain ⟨D, hD, hproj⟩ := θ.vertical_eq p v
  refine ⟨D, ?_, hproj.trans ((θ.normalIso.equiv p).apply_symm_apply w)⟩
  have hcurves : τ.map ∘ fiberRay p w = θ.tube.map ∘ fiberRay p v := by
    funext t
    change θ.tube.map ⟨p, (θ.normalIso.equiv p).symm (t • w)⟩ =
      θ.tube.map ⟨p, t • v⟩
    rw [LinearEquiv.map_smul]
  unfold Specs.Geo06.TubularParametrizations.Tube.IsVerticalImage at *
  rw [hcurves]
  exact hD

end Geo06.TubularParametrizations
