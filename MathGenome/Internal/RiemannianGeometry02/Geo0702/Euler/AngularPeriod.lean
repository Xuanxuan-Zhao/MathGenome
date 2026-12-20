import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularAffinePeriod
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularSimplexCoordinates
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.SphereNormalization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularAffinePeriod
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularForm
/-! The unit-sphere period and the conditional assembly of the fibre periods. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.Euler.AngularPeriod

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.ExteriorData SmoothManifolds.FormPullbackData
open SmoothManifolds.LocalIntegrationData SmoothManifolds.OrientationData
open Specs.Geo0702.Euler.ExteriorCalculus
open Geo0702.Euler.AngularSimplexCoordinates (angularCoefficient_eq fibreLinearEquiv
  fibreVector_square fibre_linear_smooth smooth_open_codRestrict)
open Set

section FibreGeometry

universe u v

section Fibre

open Bundle Module
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.AngularPeriod (IsPositiveOrthonormalBasis fibreVector angularDomain)
open Specs.Geo0702.Euler.AngularForm (nonzeroSet Punctured)

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

theorem positive_orthonormal_basis (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (p : M) :
    ∃ e, IsPositiveOrthonormalBasis g o p e := by
  obtain ⟨U, hU, hp, b, hb⟩ := o.local_positive p
  obtain ⟨e, he⟩ := Geo0702.Core.Frames.localOrthonormalFrame g b
  exact ⟨e.basis ⟨p, hp⟩, (he ⟨p, hp⟩).1, (he ⟨p, hp⟩).2.trans (hb ⟨p, hp⟩)⟩

open SmoothManifolds.RegularDomainData SmoothManifolds.BoundaryData
open SmoothManifolds.ClassicalData (DomainGeometry)
open SmoothManifolds.MapClassData (IsSmoothEmbedding)
open Specs.Geo0702.Euler.AngularForm (UnitFibre fibreInclusion fibreTopology)
open Specs.Geo0702.Euler.SphereNormalization (closedUnitBall unitSphere)

/-- Use the positive orthonormal coordinates to send the actual
Euclidean sphere smoothly to the given unit fibre. -/
theorem unit_fibre_parametrization (hm : 0 < m) (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (p : M) (e : Basis (Fin (2*m)) ℝ (E p))
    (he : IsPositiveOrthonormalBasis g o p e)
    (hU : IsOpen (nonzeroSet (2*m) E))
    {T : SmoothManifold ((2*m-1)+1) .euclidean (Euclidean ((2*m-1)+1))}
    {R : SmoothManifold ((2*m-1)+1) .halfSpace (closedUnitBall ((2*m-1)+1))}
    (G : DomainGeometry T (closedUnitBall ((2*m-1)+1)) R)
    (hT : euclideanChart ((2*m-1)+1) ∈ T.smoothStructure.val)
    (hR : IsRegularDomain T (closedUnitBall ((2*m-1)+1)) R)
    (hS : Subtype.val '' intrinsicBoundary R = unitSphere ((2*m-1)+1)) :
    letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
    ∀ (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p)),
      IsSmoothEmbedding Q (angularDomain B hU) (fibreInclusion g p) →
      ∃ f : intrinsicBoundary R → UnitFibre g p,
        IsSmoothMap G.boundary Q f ∧ ∀ x, (f x).val = fibreVector e x.val.val hm := by
  let _ : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  intro Q hQ
  let f (x : intrinsicBoundary R) : UnitFibre g p := ⟨fibreVector e x.val.val hm, by
    rw [fibreVector_square hm g o p e he]
    have hx : x.val.val ∈ unitSphere ((2*m-1)+1) := hS ▸ ⟨x.val, x.property, rfl⟩
    exact hx⟩
  let g₀ : Euclidean ((2*m-1)+1) → TotalSpace (Euclidean (2*m)) E :=
    fun x => ⟨p, fibreLinearEquiv hm p e x⟩
  have hg₀ : IsSmoothMap T B.totalManifold g₀ :=
    fibre_linear_smooth T hT p (fibreLinearEquiv hm p e).toLinearMap
  have hRT : IsSmoothMap G.boundary T (fun x => x.val.val) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ R.smoothStructure.property.1.1
      _ _ G.natural.1 hR.2.1
  have hgb : IsSmoothMap G.boundary B.totalManifold (fun x => g₀ x.val.val) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ T.smoothStructure.property.1.1 _ _ hRT hg₀
  have hgc : Continuous (fibreInclusion g p ∘ f) :=
    (continuous_iff_continuousAt.mpr (fun x => (hgb x).1)).subtype_mk
      (fun x => (fibreInclusion g p (f x)).property)
  have hfc : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun x => (⟨p, (f x).val⟩ : TotalSpace (Euclidean (2*m)) E))
    exact continuous_subtype_val.comp hgc
  have hgb' : IsSmoothMap G.boundary (angularDomain B hU) (fibreInclusion g p ∘ f) :=
    smooth_open_codRestrict hU _ hgb (fun x => (fibreInclusion g p (f x)).property)
  exact ⟨f, SmoothManifolds.TransversePreimage.smooth_factor_of_immersion
    G.boundary Q (angularDomain B hU) (fibreInclusion g p) hQ.1 hQ.2.2.1 f hfc hgb',
    fun _ => rfl⟩

end Fibre

section ConstantMaps

variable {n l : ℕ} {a b : ModelKind}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  (S : SmoothManifold n a M) (T : SmoothManifold l b N)

theorem constant_smooth (y : N) : IsSmoothMap S T (fun _ : M => y) := by
  intro x
  refine ⟨continuousAt_const, ?_⟩
  intro c hc d hd hx hy
  exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (d y).val,
    contDiffOn_const, Filter.Eventually.of_forall (fun _ => rfl)⟩

private theorem constant_zero_differential (y : N) (x : M) :
    IsDifferential S T (fun _ : M => y) x
      (0 : TangentSpace S x →ₗ[ℝ] TangentSpace T y) := by
  intro v h k r hr hk
  have hk' : k = algebraMap ℝ (SmoothGerm S x) (r y) := Subtype.ext hk.symm
  rw [hk', SmoothManifolds.derivation_kills_constants]
  rfl

/-- A constant map pulls a form of positive degree back to zero. -/
theorem constant_pullback_zero (y : N) (k : ℕ) (hk : 0 < k)
    (ω : smoothFormValue T k) :
    pullbackValue (fun _ : M => y) (constant_smooth S T y) k ω = 0 := by
  let hf := constant_smooth S T y
  apply Subtype.ext
  funext x
  apply (SmoothManifolds.CartanData.evaluationEquiv
    (cotangentValue S).tangent.fiberCoordinates x k).injective
  change evaluate (TangentSpace S x) k
    (pullbackField S T (fun _ : M => y)
      (SmoothManifolds.differential S T (fun _ : M => y) hf) ω.val x) =
    evaluate (TangentSpace S x) k 0
  let v₀ : Fin k := ⟨0, hk⟩
  have hx := SmoothManifolds.differential_exists S T (fun _ : M => y) hf x
  obtain ⟨D, _, hD⟩ := hx
  have hd : SmoothManifolds.differential S T (fun _ : M => y) hf x = 0 :=
    (hD _ (SmoothManifolds.differential_spec S T _ hf x)).trans
      (hD _ (constant_zero_differential S T y x)).symm
  rw [map_zero]
  apply AlternatingMap.ext
  intro V
  rw [SmoothManifolds.FormPullbackResults.pullback_apply]
  change evaluate (TangentSpace T y) k (ω.val y)
    (fun i => SmoothManifolds.differential S T (fun _ : M => y) hf x (V i)) = 0
  rw [hd]
  exact (evaluate (TangentSpace T y) k (ω.val y)).map_coord_zero v₀ rfl

end ConstantMaps

section ChartDifferentials

open SmoothManifolds.FrameData (VectorSmoothAt)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open P202.ConnectionData (scalarDerivative)
open P202.MetricData (tangentStructure)

/-- Scalar differentiation through a smooth map expressed in charts.
The two manifold carriers can lie in different universes. -/
theorem scalarDerivative_chart_chain
    {n l : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold l b N}
    (f : M → N) (hf : IsSmoothMap S T f) (x : M)
    (g : N → ℝ) (hg : VectorSmoothAt T.smoothStructure.val g (f x))
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (d : ModelChart l b N) (hd : d ∈ T.smoothStructure.val) (hy : f x ∈ d.source)
    (v : TangentSpace S x) :
    let C := (tangentStructure S).fiberCoordinates.equiv c hc x hx
    let D := (tangentStructure T).fiberCoordinates.equiv d hd (f x) hy
    scalarDerivative S (g ∘ f) x v =
      scalarDerivative T g (f x) (D.symm (chartDerivative c d f x (C v))) := by
  let C := (tangentStructure S).fiberCoordinates.equiv c hc x hx
  let D := (tangentStructure T).fiberCoordinates.equiv d hd (f x) hy
  obtain ⟨V, hV, hyV, G, hG, heG⟩ := hg.2 d hd hy
  have hgs : VectorSmoothAt S.smoothStructure.val (g ∘ f) x := by
    refine ⟨hg.1.comp (hf x).1, ?_⟩
    intro e he hxe
    obtain ⟨U, hU, hxU, F, hF, heF⟩ := (hf x).2 e he d hd hxe hy
    refine ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
      ⟨hxU, by change F (e x).val ∈ V; exact heF.eq_of_nhds.symm ▸ hyV⟩, G ∘ F,
      hG.comp (hF.mono inter_subset_left) (fun _ h => h.2), ?_⟩
    exact (heF.fun_comp G).trans (heG.comp_tendsto (hf x).1)
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := (hf x).2 c hc d hd hx hy
  have hFd := (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hGd := (hG.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)
  have hbase : F (c x).val = (d (f x)).val := heF.eq_of_nhds
  let W := U ∩ F ⁻¹' V
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hU hV
  have hxW : (c x).val ∈ W := ⟨hxU, by change F (c x).val ∈ V; exact hbase.symm ▸ hyV⟩
  have hGF : ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ F) W :=
    hG.comp (hF.mono inter_subset_left) (fun _ hw => hw.2)
  have heGF : (fun y => (G ∘ F) (c y).val) =ᶠ[nhds x] g ∘ f :=
    (heF.fun_comp G).trans (heG.comp_tendsto (hf x).1)
  have hDF : chartDerivative c d f x = fderiv ℝ F (c x).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨F, hFd.hasFDerivAt, heF⟩
  have hDG : HasFDerivAt G (fderiv ℝ G (d (f x)).val) (F (c x).val) := by
    rw [hbase]
    exact hGd.hasFDerivAt
  change scalarDerivative S (g ∘ f) x v =
    scalarDerivative T g (f x) (D.symm (chartDerivative c d f x (C v)))
  rw [P202.Geometry.GreenDivergenceCore.scalarDerivative_ambient c hc x hx
    hgs (G ∘ F) W hW hxW hGF heGF,
    P202.Geometry.GreenDivergenceCore.scalarDerivative_ambient d hd (f x) hy
      hg G V hV hyV hG heG,
    hDF, (hDG.comp (c x).val hFd.hasFDerivAt).fderiv]
  change _ = fderiv ℝ G (d (f x)).val (D (D.symm _))
  rw [D.apply_symm_apply]
  rfl

/-- The intrinsic differential has the chart Jacobian in any chosen
cotangent realizations. -/
theorem differential_in_charts
    {n l : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold l b N}
    (f : M → N) (hf : IsSmoothMap S T f) (x : M)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (d : ModelChart l b N) (hd : d ∈ T.smoothStructure.val) (hy : f x ∈ d.source)
    (v : TangentSpace S x) :
    let C := (cotangentValue S).tangent.fiberCoordinates.equiv c hc x hx
    let D := (cotangentValue T).tangent.fiberCoordinates.equiv d hd (f x) hy
    SmoothManifolds.differential S T f hf x v =
      D.symm (chartDerivative c d f x (C v)) := by
  let C := (cotangentValue S).tangent.fiberCoordinates
  let D := (cotangentValue T).tangent.fiberCoordinates
  change _ = (D.equiv d hd (f x) hy).symm _
  apply (D.equiv d hd (f x) hy).injective
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := (hf x).2 c hc d hd hx hy
  have hFd := (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hj : chartDerivative c d f x = fderiv ℝ F (c x).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨F, hFd.hasFDerivAt, heF⟩
  rw [hj]
  exact Geo06.TangentDifferential.differential_jacobian S T f hf x
    (SmoothManifolds.differential S T f hf x) (SmoothManifolds.differential_spec S T f hf x)
    c d hc hd hx hy (C.equiv c hc x hx) (D.equiv d hd (f x) hy)
    (C.isCoordinates c hc x hx) (D.isCoordinates d hd (f x) hy) U F hU hxU hF heF v

end ChartDifferentials

section WholeFibre

open Bundle SmoothManifolds.BundleData
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.FiniteRegularityData
open Specs.Geo0702.Euler.AngularPeriod (baseRestriction fibreTotalInclusion)
open Specs.Geo0702.Euler.AngularForm (fibreTopology)

/-- The induced topology on a bundle fibre has a global linear chart.
In this chart the fibre inclusion has injective differential. -/
theorem base_form_restricts_zero {n m : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    (B : SmoothVectorBundle S (2*m) ι E) (hm : 0 < m)
    (p : M) (ω : smoothFormValue S (2*m)) : baseRestriction (B := B) p ω := by
  let _ : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  let j := fibreTotalInclusion (m := m) (E := E) p
  have hj : Topology.IsEmbedding j := ⟨⟨rfl⟩, fun x y h => by cases h; rfl⟩
  obtain ⟨i, hi⟩ := B.covers p
  let t := B.trivialization i
  have ht : p ∈ t.baseSet := by simpa [t, B.trivialization_baseSet] using hi
  let l := B.fiberCoordinates i p hi
  have hl : Continuous l := by
    change Continuous (Prod.snd ∘ t ∘ j)
    exact continuous_snd.comp
      (t.continuousOn.comp_continuous hj.continuous (fun x => t.mem_source.mpr ht))
  have hl' : Continuous l.symm := by
    apply hj.isInducing.continuous_iff.mpr
    have hct : Continuous (fun x : Euclidean (2*m) => (p,x)) :=
      continuous_const.prodMk continuous_id
    have hmaps (x : Euclidean (2*m)) : (p,x) ∈ t.target := by
      rw [t.target_eq]
      exact ⟨ht, mem_univ _⟩
    have h := t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hct hmaps
    change Continuous (fun x => t.toOpenPartialHomeomorph.symm (p,x)) at h
    change Continuous (fun x => (⟨p, (B.fiberCoordinates i p hi).symm x⟩ :
      TotalSpace (Euclidean (2*m)) E))
    simp only [SmoothVectorBundle.fiberCoordinates_symm_apply]
    simpa only [← t.mk_symm ht] using h
  let H : E p ≃ₜ Euclidean (2*m) := ⟨l.toEquiv, hl, hl'⟩
  let c : ModelChart (2*m) .euclidean (E p) :=
    (H.trans (Homeomorph.Set.univ (Euclidean (2*m))).symm).toOpenPartialHomeomorph
  have hc (x : E p) : x ∈ c.source := mem_univ x
  have hA : IsContDiffAtlas (⊤ : ℕ∞) ({c} : Set (ModelChart (2*m) .euclidean (E p))) := by
    constructor
    · exact fun x => ⟨c, rfl, hc x⟩
    · rintro e (rfl : e = c) d (rfl : d = c)
      constructor <;> intro x hx
      all_goals
        refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
        intro y hy _
        change y.val = (c (c.symm y)).val
        have hyc : y ∈ c.target := hy.1
        rw [c.right_inv hyc]
  let F : SmoothManifold (2*m) .euclidean (E p) :=
    ⟨⟨H.isEmbedding.t2Space, H.isEmbedding.secondCountableTopology, {c}, hA.1⟩,
      ⟨maximalExtension ⊤ {c}, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  have hcF : c ∈ F.smoothStructure.val := SmoothManifolds.subset_maximalExtension hA rfl
  obtain ⟨b, hb, hpb⟩ := S.smoothStructure.property.1.1 p
  let d := bundleChart B.coordinates t b
  have hd : d ∈ B.totalManifold.smoothStructure.val := B.chart_mem i b hb
  have hjd (x : E p) : j x ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨ht,hpb⟩
  let G : Euclidean (2*m) → Euclidean (n+2*m) :=
    fun x => B.coordinates.linearEquiv ((b p).val,x)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
    B.coordinates.linearEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have heq (x : E p) : G (c x).val = (d (j x)).val :=
    (bundleChart_val B.coordinates t b (j x) ht).symm
  have hs : IsSmoothMap F B.totalManifold j := by
    intro x
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      F.smoothStructure.property.1 B.totalManifold.smoothStructure.property.1 j x).mpr
    exact ⟨hj.continuous.continuousAt, c, hcF, d, hd, hc x, hjd x,
      univ, isOpen_univ, mem_univ _, G, hG.contDiffOn, Filter.Eventually.of_forall heq⟩
  have himm (x : E p) : SmoothManifolds.MapClassData.IsImmersionAt F B.totalManifold j x := by
    have hs₁ := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hs
    apply (SmoothManifolds.MapClasses.chart_invariants F B.totalManifold j hs₁
      x c d hcF hd (hc x) (hjd x)).2.1.mpr
    let L : Euclidean (2*m) →L[ℝ] Euclidean (n+2*m) :=
      B.coordinates.linearEquiv.toContinuousLinearMap.comp
        ((0 : Euclidean (2*m) →L[ℝ] Euclidean n).prod (ContinuousLinearMap.id ℝ _))
    have hD : HasFDerivAt G L (c x).val :=
      B.coordinates.linearEquiv.toContinuousLinearMap.hasFDerivAt.comp (c x).val
        ((hasFDerivAt_const (b p).val (c x).val).prodMk (hasFDerivAt_id _))
    unfold chartDerivative
    rw [SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ x (hc x) L
      ⟨G, hD, Filter.Eventually.of_forall heq⟩]
    intro y z h
    exact congrArg Prod.snd (B.coordinates.linearEquiv.injective h)
  have hEmb : SmoothManifolds.MapClassData.IsSmoothEmbedding F B.totalManifold j :=
    ⟨hs, hj.injective, himm, ⟨hj.toHomeomorph, fun _ => rfl⟩⟩
  exact ⟨F, hEmb, constant_smooth F S p,
    constant_pullback_zero F S p _ (by omega) ω⟩

end WholeFibre

/-- A compact top form whose field is the angular coefficient times
the Euclidean sphere area form has integral one. -/
theorem normalized_sphere_integral {q m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold q .euclidean M} (o : Orientation S)
    (β ψ : CompactTopForm S)
    (hψ : ψ.field = Specs.Geo0702.Euler.AngularForm.angularCoefficient m • β.field)
    (hβ : Specs.Geo0702.Euler.SphereNormalization.angularCoefficient m *
      _root_.Specs.Geo06.OrientedIntegration.integralValue o β = 1) :
    _root_.Specs.Geo06.OrientedIntegration.integralValue o ψ = 1 := by
  have hlin := (Geo06.OrientedIntegration.integral_spec o).2.1
  rw [hlin _ _ _ hψ, angularCoefficient_eq]
  exact hβ

section BallBoundary

open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.RegularDomainData SmoothManifolds.BoundaryData
open SmoothManifolds.ClassicalData (DomainGeometry)
open Specs.Geo0702.Euler.SphereNormalization (closedUnitBall)

/-- The differential of an ambient coordinate on the ball's boundary
is the corresponding component of its embedded tangent vector. -/
theorem ball_boundary_coordinate_derivative {q : ℕ}
    {T : SmoothManifold (q+1) .euclidean (Euclidean (q+1))}
    {R : SmoothManifold (q+1) .halfSpace (closedUnitBall (q+1))}
    (G : DomainGeometry T (closedUnitBall (q+1)) R)
    (hT : euclideanChart (q+1) ∈ T.smoothStructure.val)
    (hR : IsRegularDomain T (closedUnitBall (q+1)) R)
    (x : intrinsicBoundary R) (v : TangentSpace G.boundary x) (i : Fin (q+1)) :
    P202.ConnectionData.scalarDerivative G.boundary (fun y => y.val.val i) x v =
      (G.ambient x.val (G.inclusion x v)) i := by
  let f : intrinsicBoundary R → Euclidean (q+1) := fun y => y.val.val
  have hf : IsSmoothMap G.boundary T f :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ R.smoothStructure.property.1.1
      _ _ G.natural.1 hR.2.1
  have hfs : SmoothManifolds.FrameData.VectorSmoothAt G.boundary.smoothStructure.val
      (fun y => f y i) x := by
    refine ⟨(continuous_apply i).continuousAt.comp (hf x).1, ?_⟩
    intro c hc hxc
    obtain ⟨U, hU, hxU, F, hF, heF⟩ := (hf x).2 c hc (euclideanChart (q+1)) hT
      hxc (mem_univ _)
    exact ⟨U, hU, hxU, fun z => F z i, (contDiffOn_pi.mp hF) i,
      heF.mono fun y hy => congrFun hy i⟩
  obtain ⟨c, hc, hx⟩ := G.boundary.smoothStructure.property.1.1 x
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := (hf x).2 c hc (euclideanChart (q+1)) hT hx (mem_univ _)
  obtain ⟨L, E, hL, hE, hJE⟩ := G.ambient_differential x.val
  have hcomp := SmoothManifolds.differential_comp G.boundary R T
    Subtype.val Subtype.val G.natural.1 hR.2.1 x
    (G.inclusion x) L (G.differential x) hL
  let C := (P202.MetricData.tangentStructure G.boundary).fiberCoordinates
  have hcoord := Geo06.TangentDifferential.differential_jacobian G.boundary T f hf x
    (L.comp (G.inclusion x)) hcomp c (euclideanChart _) hc hT hx (mem_univ _)
    (C.equiv c hc x hx) E (C.isCoordinates c hc x hx) hE U F hU hxU hF heF v
  rw [P202.Geometry.GreenDivergenceCore.scalarDerivative_ambient c hc x hx hfs
    (fun z => F z i) U hU hxU ((contDiffOn_pi.mp hF) i)
    (heF.mono fun y hy => congrFun hy i),
    fderiv_apply ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) i]
  change (fderiv ℝ F (c x).val ((C.equiv c hc x hx) v)) i = _
  rw [← hcoord]
  exact congrFun (DFunLike.congr_fun hJE (G.inclusion x v)).symm i

end BallBoundary

section SphereComparison

open Bundle Module
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.RegularDomainData SmoothManifolds.BoundaryData
open SmoothManifolds.ClassicalData (DomainGeometry)
open SmoothManifolds.ClassicalIntegralData
open SmoothManifolds.MapClassData (IsSmoothEmbedding)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.AngularPeriod
open P202.ConnectionData (scalarDerivative)

variable {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

set_option maxHeartbeats 1550000 in
private theorem sphere_determinant_comparison {g : SmoothFiberMetric B} {p : M}
    [TopologicalSpace (E p)] (hm : 0 < m)
    (e : Basis (Fin (2*m)) ℝ (E p))
    {T : SmoothManifold ((2*m-1)+1) .euclidean (Euclidean ((2*m-1)+1))}
    {R : SmoothManifold ((2*m-1)+1) .halfSpace
      (Specs.Geo0702.Euler.SphereNormalization.closedUnitBall ((2*m-1)+1))}
    (G : DomainGeometry T _ R)
    (hT : euclideanChart ((2*m-1)+1) ∈ T.smoothStructure.val)
    (hR : IsRegularDomain T _ R)
    (β : CompactTopForm G.boundary)
    (hβ : β.field = pullbackField G.boundary R Subtype.val G.inclusion
      (euclideanFluxForm R (fun p => (G.ambient p).toLinearMap) Subtype.val))
    (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p))
    (f : intrinsicBoundary R → UnitFibre g p) (hf : IsSmoothMap G.boundary Q f)
    (hfp : ∀ x, (f x).val = fibreVector e x.val.val hm)
    (hcoords : ∀ i, SmoothOnBase Q (unitCoordinate e i) univ)
    (x : intrinsicBoundary R)
    (c : ModelChart (2*m-1) .euclidean (intrinsicBoundary R))
    (hc : c ∈ G.boundary.smoothStructure.val) (hx : x ∈ c.source)
    (b : ModelChart (2*m-1) .euclidean (UnitFibre g p))
    (hb : b ∈ Q.smoothStructure.val) (hxb : f x ∈ b.source)
    (V : Fin (2*m-1) → TangentSpace G.boundary x) :
    let q := 2*m-1
    let C := (cotangentValue G.boundary).tangent.fiberCoordinates.equiv c hc x hx
    let A := (cotangentValue Q).tangent.fiberCoordinates.equiv b hb (f x) hxb
    let W : Fin q → TangentSpace Q (f x) := fun k =>
      A.symm (chartDerivative c b f x (C (V k)))
    evaluate (TangentSpace G.boundary x) q (β.field x) V =
      sphericalArea hm Q e (f x) W := by
  let q := 2*m-1
  let C := (cotangentValue G.boundary).tangent.fiberCoordinates.equiv c hc x hx
  let A := (cotangentValue Q).tangent.fiberCoordinates.equiv b hb (f x) hxb
  let W : Fin q → TangentSpace Q (f x) := fun k =>
    A.symm (chartDerivative c b f x (C (V k)))
  change evaluate (TangentSpace G.boundary x) q (β.field x) V =
    sphericalArea hm Q e (f x) W
  let K : Fin q → Euclidean (q+1) := fun k => G.ambient x.val (G.inclusion x (V k))
  let J := fun p => (G.ambient p).toLinearMap
  have hvol : evaluate (TangentSpace G.boundary x) q (β.field x) V =
      SmoothManifolds.ClassicalData.volume (q+1) (Fin.cons x.val.val K) := calc
    _ = evaluate (TangentSpace G.boundary x) q
      (pullbackField G.boundary R Subtype.val G.inclusion
        (euclideanFluxForm R J Subtype.val) x) V :=
      congrArg (fun a => evaluate (TangentSpace G.boundary x) q a V) (congrFun hβ x)
    _ = evaluate (TangentSpace R x.val) q (euclideanFluxForm R J Subtype.val x.val)
        (fun k => G.inclusion x (V k)) :=
      SmoothManifolds.FormPullbackResults.pullback_apply G.boundary R _ _ q _ x V
    _ = _ := SmoothManifolds.ClassicalResults.euclideanFluxForm_evaluate R J Subtype.val
      x.val (fun k => G.inclusion x (V k))
  refine hvol.trans ?_
  let ε : Fin (2*m) ≃ Fin (q+1) := finCongr (by dsimp [q]; omega)
  have hC : C = (P202.MetricData.tangentStructure G.boundary).fiberCoordinates.equiv c hc x hx :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique
      ((cotangentValue G.boundary).tangent.fiberCoordinates.isCoordinates c hc x hx)
      ((P202.MetricData.tangentStructure G.boundary).fiberCoordinates.isCoordinates c hc x hx)
  have hA : A = (P202.MetricData.tangentStructure Q).fiberCoordinates.equiv b hb (f x) hxb :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique
      ((cotangentValue Q).tangent.fiberCoordinates.isCoordinates b hb (f x) hxb)
      ((P202.MetricData.tangentStructure Q).fiberCoordinates.isCoordinates b hb (f x) hxb)
  have hcoord (r : Fin (2*m)) (y : intrinsicBoundary R) :
      unitCoordinate e r (f y) = y.val.val (ε r) := by
    unfold unitCoordinate
    rw [hfp]
    change e.equivFun (e.equivFun.symm (fun z => y.val.val (ε z))) r = _
    rw [LinearEquiv.apply_symm_apply]
  have hder (r : Fin (2*m)) (k : Fin q) :
      scalarDerivative Q (unitCoordinate e r) (f x) (W k) = K k (ε r) := by
    have hh := scalarDerivative_chart_chain f hf x (unitCoordinate e r)
      (hcoords r (f x) (mem_univ _)) c hc hx b hb hxb (V k)
    change scalarDerivative G.boundary ((unitCoordinate e r) ∘ f) x (V k) =
      scalarDerivative Q (unitCoordinate e r) (f x)
        ((P202.MetricData.tangentStructure Q).fiberCoordinates.equiv b hb (f x) hxb |>.symm
          (chartDerivative c b f x
            ((P202.MetricData.tangentStructure G.boundary).fiberCoordinates.equiv c hc x hx (V k)))) at hh
    rw [← hA, ← hC, show ((unitCoordinate e r) ∘ f) =
      (fun y : intrinsicBoundary R => y.val.val (ε r)) from funext (hcoord r)] at hh
    exact hh.symm.trans (ball_boundary_coordinate_derivative G hT hR x (V k) (ε r))
  unfold sphericalArea
  have hmat : (Matrix.of fun r s : Fin (2*m) =>
      Fin.cases (unitCoordinate e r (f x))
        (fun k => scalarDerivative Q (unitCoordinate e r) (f x) (W k)) (ε s)) =
      Matrix.reindex ε.symm ε.symm ((Matrix.of (Fin.cons x.val.val K)).transpose) := by
    ext r s
    change Fin.cases (motive := fun _ => ℝ) (unitCoordinate e r (f x))
      (fun k => scalarDerivative Q (unitCoordinate e r) (f x) (W k)) (ε s) =
      Fin.cons (α := fun _ => Euclidean (q+1)) x.val.val K (ε s) (ε r)
    rw [hcoord]
    generalize ε s = t
    refine Fin.cases ?_ (fun k => ?_) t
    · rfl
    · exact hder r k
  change (Matrix.of (Fin.cons x.val.val K)).det = (Matrix.of fun r s : Fin (2*m) =>
    Fin.cases (unitCoordinate e r (f x))
      (fun k => scalarDerivative Q (unitCoordinate e r) (f x) (W k)) (ε s)).det
  rw [hmat, Matrix.det_reindex_self, Matrix.det_transpose]

set_option maxHeartbeats 4000000 in
/-- The pointwise spherical area identity fixes the period of the actual
unit-fibre pullback. -/
theorem sphere_period_of_fibre_area (hm : 0 < m) (g : SmoothFiberMetric B)
    (o : BundleOrientation B) (p : M) (e : Basis (Fin (2*m)) ℝ (E p))
    (he : IsPositiveOrthonormalBasis g o p e)
    (hU : IsOpen (nonzeroSet (2*m) E))
    (Ψ : smoothFormValue (angularDomain B hU) (2*m-1)) :
    letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
    ∀ (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p))
      (hi : IsSmoothEmbedding Q (angularDomain B hU) (fibreInclusion g p)),
      (∀ i, SmoothOnBase Q (unitCoordinate e i) univ) →
      (∀ x V, evaluate (TangentSpace Q x) (2*m-1)
        ((pullbackValue (fibreInclusion g p) hi.1 (2*m-1) Ψ).val x) V =
          angularCoefficient m * sphericalArea hm Q e x V) →
      spherePeriod (hU := hU) hm g p e Ψ := by
  let _ : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
  intro Q hi hcoords harea
  obtain ⟨T, R, G, β, hT, hR, hS, hβ, _, hnorm⟩ :=
    Geo0702.Euler.SphereNormalization.sphere_area m hm
  obtain ⟨f, hf, hfp⟩ := unit_fibre_parametrization hm g o p e he hU G hT hR hS Q hi
  let i := fibreInclusion g p
  let P := angularDomain B hU
  let q := 2*m-1
  let j := i ∘ f
  have hj : IsSmoothMap G.boundary P j :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ Q.smoothStructure.property.1.1 _ _ hf hi.1
  obtain ⟨γ, hγ⟩ := (SmoothManifolds.GlobalIntegrationResults.algebra G.boundary β β).2
    (fun _ => angularCoefficient m) continuous_const
  have hγ' : γ.field = angularCoefficient m • β.field := hγ
  refine ⟨T, R, G, hR, hS, j, hj, fun x => ?_, γ, ?_,
    normalized_sphere_integral G.boundaryOrientation β γ hγ' hnorm⟩
  · change fibreTotalInclusion (m := m) p (f x).val = _
    rw [hfp]
  · intro x c hc hx d hd hy V
    obtain ⟨b, hb, hxb⟩ := Q.smoothStructure.property.1.1 (f x)
    let C := (cotangentValue G.boundary).tangent.fiberCoordinates.equiv c hc x hx
    let D := (cotangentValue P).tangent.fiberCoordinates.equiv d hd (j x) hy
    let A := (cotangentValue Q).tangent.fiberCoordinates.equiv b hb (f x) hxb
    let W : Fin q → TangentSpace Q (f x) := fun k =>
      A.symm (chartDerivative c b f x (C (V k)))
    have hchain := SmoothManifolds.FiniteRegularity.chartDerivative_comp ⊤ (by simp)
      c b d f i x hx (hf x).1 ((hf x).2 c hc b hb hx hxb)
      ((hi.1 (f x)).2 b hb d hd hxb hy)
    have harg (k : Fin q) :
        D.symm (chartDerivative c d j x (C (V k))) =
          SmoothManifolds.differential Q P i hi.1 (f x) (W k) := by
      rw [hchain, differential_in_charts i hi.1 (f x) b hb hxb d hd hy]
      simp [D, A, W, P, j]
    have hform := harea (f x) W
    change evaluate (TangentSpace Q (f x)) q
      (pullbackField Q P i (SmoothManifolds.differential Q P i hi.1) Ψ.val (f x)) W = _ at hform
    rw [SmoothManifolds.FormPullbackResults.pullback_apply] at hform
    change evaluate (TangentSpace G.boundary x) q (γ.field x) V =
      evaluate (TangentSpace P (j x)) q (Ψ.val (j x))
        (fun k => D.symm (chartDerivative c d j x (C (V k))))
    let evaluateAngular : (Fin q → TangentSpace P (j x)) → ℝ :=
      evaluate (TangentSpace P (j x)) q (Ψ.val (j x))
    have hval := (congrArg evaluateAngular (funext harg)).trans hform
    refine Eq.trans ?_ hval.symm
    let ev := evaluate (TangentSpace G.boundary x) q
    calc
      ev (γ.field x) V = ev (angularCoefficient m • β.field x) V :=
        congrArg (fun ω => ev ω V) (congrFun hγ x)
      _ = angularCoefficient m * ev (β.field x) V := by rw [map_smul]; rfl
      _ = angularCoefficient m * sphericalArea hm Q e (f x) W :=
        congrArg (fun z => angularCoefficient m * z) ?_
    change evaluate (TangentSpace G.boundary x) q (β.field x) V = _
    exact sphere_determinant_comparison hm e G hT hR β hβ Q f hf hfp hcoords
      x c hc hx b hb hxb V

end SphereComparison

end FibreGeometry

set_option maxHeartbeats 6000000 in
/-- The periods of the same angular transgression on each oriented fibre,
given the angular-form construction and the affine period from fibre area. -/
theorem angularPeriod_conditional.{u, v}
    (affinePeriod : Specs.Geo0702.Euler.AngularAffinePeriod.affineSimplexPeriodOfFibreAreaType.{u, v})
    (angularForm : Specs.Geo0702.Euler.AngularForm.angularFormType.{u, v}) :
    Specs.Geo0702.Euler.AngularPeriod.angularPeriodType.{u, v} := by
  intro n m a M hM S ι E hAdd hModule hTotal B hm g o C hC
  have h := @angularForm n m a M hM S ι E hAdd hModule hTotal B hm g o C hC
  obtain ⟨hU, h⟩ := h
  refine ⟨hU, ?_⟩
  obtain ⟨hp, h⟩ := h
  refine ⟨hp, ?_⟩
  obtain ⟨g', o', s, D₁, hD, hD₁, h⟩ := h
  refine ⟨g', o', s, D₁, hD, hD₁, ?_⟩
  obtain ⟨hg, ho, hu, hskew, hcov, hpar, hpf, h⟩ := h
  refine ⟨hg, ho, hu, hskew, hcov, hpar, hpf, ?_⟩
  obtain ⟨ω, Ψ, hω, hintegrand, hd, hrad, harea⟩ := h
  refine ⟨ω, Ψ, hω, hintegrand, hd, hrad, harea, ?_⟩
  intro p
  refine ⟨base_form_restricts_zero B hm p ω, positive_orthonormal_basis g o p, ?_⟩
  intro e he
  let _ : TopologicalSpace (E p) := Specs.Geo0702.Euler.AngularForm.fibreTopology (r := 2*m) p
  obtain ⟨Q, hi, hemb, hQ⟩ := harea p
  obtain ⟨hcoords, hpointwise, _⟩ := hQ e he.1 he.2
  refine ⟨sphere_period_of_fibre_area (B := B) hm g o p e he hU Ψ Q hemb hcoords hpointwise, ?_⟩
  obtain ⟨R, _, hr, ψ, hψ⟩ := hrad
  exact @affinePeriod n m a M hM S ι E hAdd hModule hTotal B
    hm g o p e he hU ω Ψ R hr ψ hψ Q hi hemb hcoords hpointwise

end Geo0702.Euler.AngularPeriod

universe v8_closure_317aeeaf1da127a3_u0 v8_closure_317aeeaf1da127a3_u1
theorem _root_.«Geo0702».«Euler».«AngularPeriod».«angularPeriod» : _root_.«Specs».«Geo0702».«Euler».«AngularPeriod».«angularPeriodType».{v8_closure_317aeeaf1da127a3_u0, v8_closure_317aeeaf1da127a3_u1} :=
  @_root_.«Geo0702».«Euler».«AngularPeriod».«angularPeriod_conditional».{v8_closure_317aeeaf1da127a3_u0, v8_closure_317aeeaf1da127a3_u1} (@_root_.«Geo0702».«Euler».«AngularAffinePeriod».«affine_simplex_period_of_fibre_area».{v8_closure_317aeeaf1da127a3_u0, v8_closure_317aeeaf1da127a3_u1}) (@_root_.«Geo0702».«Euler».«AngularForm».«angularForm».{v8_closure_317aeeaf1da127a3_u0, v8_closure_317aeeaf1da127a3_u1})
