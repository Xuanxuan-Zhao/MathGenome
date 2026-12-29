import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothMeanCurvature
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open MeasureTheory Module
open scoped InnerProductSpace ContDiff
namespace A056.SmoothMeanCurvature
open SmoothMeanCurvatureSpec
abbrev Patch : PatchType := @SmoothSurface.Patch
abbrev flux : fluxType := @SmoothSurface.flux
abbrev laplace : laplaceType := @SmoothSurface.laplace
variable {N m : ℕ} {F : E m → E N} {p : E N →L[ℝ] E m}

theorem inj_deriv (hf : ContDiff ℝ ∞ F) (hp : Function.LeftInverse p F) (u : E m) :
    Function.Injective (fderiv ℝ F u) := by
  have h := p.hasFDerivAt.comp u ((hf.differentiable (by simp) u).hasFDerivAt)
  rw [hp.id] at h
  have e := h.unique (hasFDerivAt_id u)
  exact Function.LeftInverse.injective (g := p) (fun x => DFunLike.congr_fun e x)

abbrev gram (A : E m →L[ℝ] E N) := (ContinuousLinearMap.adjoint A).comp A

theorem gram_inv {A : E m →L[ℝ] E N} (ha : Function.Injective A) :
    (gram A).IsInvertible := by
  have hi : Function.Injective (gram A).toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    change ContinuousLinearMap.adjoint A (A x) = 0 at hx
    apply ha
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_left, hx,
      inner_zero_left]
  exact ⟨(LinearEquiv.ofBijective (gram A).toLinearMap ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩

theorem det_pos {A : E m →L[ℝ] E N} (ha : Function.Injective A) :
    0 < LinearMap.det (gram A).toLinearMap := by
  have hn : A.toLinearMap.normDet ≠ 0 := fun h =>
    (show ¬ Function.Injective A.toLinearMap from (A.toLinearMap.normDet_eq_zero_tfae.out 1 6).mp h) ha
  change 0 < LinearMap.det ((ContinuousLinearMap.adjoint A).toLinearMap.comp A.toLinearMap)
  rw [← ContinuousLinearMap.adjoint_toLinearMap,
    ← LinearMap.normDet_sq]
  exact sq_pos_of_ne_zero hn

theorem gram_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ 1 (fun u => gram (fderiv ℝ F u)) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by simp)
  let L : (E m →L[ℝ] E N) →ₗ[ℝ] (E N →L[ℝ] E m) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by intros; simp }
  exact (L.toContinuousLinearMap.contDiff.comp hd).clm_comp hd

theorem jac_smooth (hf : ContDiff ℝ ∞ F) (hp : Function.LeftInverse p F) :
    ContDiff ℝ 1 (fun u => columnJacobian (fderiv ℝ F u)) := by
  simp only [columnJacobian, ContinuousLinearMap.adjoint_toLinearMap]
  change ContDiff ℝ 1 (fun u => Real.sqrt (LinearMap.det (gram (fderiv ℝ F u)).toLinearMap))
  apply ContDiff.sqrt _ (fun u => (det_pos (inj_deriv hf hp u)).ne')
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
    LinearMap.toMatrix_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (((b.coord (σ i)).toContinuousLinearMap.contDiff.comp
      ((gram_smooth hf).clm_apply (contDiff_const (c := b i)))).mul ih)

theorem flux_smooth (hf : ContDiff ℝ ∞ F) (hp : Function.LeftInverse p F) (i : Fin m) :
    ContDiff ℝ 1 (flux F i) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by simp)
  have hinv : ContDiff ℝ 1 (fun u => (gram (fderiv ℝ F u)).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    exact (gram_inv (inj_deriv hf hp u)).contDiffAt_map_inverse.comp u
      (gram_smooth hf).contDiffAt
  exact (jac_smooth hf hp).smul (hd.clm_apply (hinv.clm_apply contDiff_const))

abbrev dual (A : E m →L[ℝ] E N) := (gram A).inverse.comp (ContinuousLinearMap.adjoint A)

theorem dual_pair {A : E m →L[ℝ] E N} (ha : Function.Injective A) (x : E m) (y : E N) :
    ⟪x, dual A y⟫_ℝ = ⟪A ((gram A).inverse x), y⟫_ℝ := by
  have h (v : E m) : gram A ((gram A).inverse v) = v :=
    ((gram_inv ha).inverse_apply_eq.mp rfl).symm
  calc
    _ = ⟪gram A ((gram A).inverse x), dual A y⟫_ℝ := by rw [h]
    _ = ⟪A ((gram A).inverse x), A (dual A y)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left A (dual A y) (A ((gram A).inverse x))
    _ = ⟪(gram A).inverse x, gram A (dual A y)⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right A ((gram A).inverse x) (A (dual A y))).symm
    _ = _ := by rw [show gram A (dual A y) = ContinuousLinearMap.adjoint A y from h (ContinuousLinearMap.adjoint A y),
      ContinuousLinearMap.adjoint_inner_right]

theorem projection_eq {A : E m →L[ℝ] E N} (ha : Function.Injective A)
    {S : G N m} (hs : planeSubspace S = A.range) :
    S.val = A.comp (dual A) := by
  have he : S.val = (planeSubspace S).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp S.property.1).choose_spec
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,hx⟩ : S.val y ∈ A.range := hs ▸ (show S.val y ∈ planeSubspace S from ⟨y,rfl⟩)
  change A x = S.val y at hx
  rw [← hx, ContinuousLinearMap.comp_apply]
  apply congrArg A
  symm
  apply (gram_inv ha).inverse_apply_eq.mpr
  change ContinuousLinearMap.adjoint A y = ContinuousLinearMap.adjoint A (A x)
  rw [hx, he]
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (show A v ∈ planeSubspace S by rw [hs]; exact ⟨v,rfl⟩)]

theorem trace_eq {A : E m →L[ℝ] E N} (ha : Function.Injective A)
    (B : E N →L[ℝ] E N) :
    LinearMap.trace ℝ (E N) ((A.comp (dual A)).comp B).toLinearMap =
      ∑ i, ⟪A ((gram A).inverse (EuclideanSpace.single i 1)),
        B (A (EuclideanSpace.single i 1))⟫_ℝ := by
  change LinearMap.trace ℝ (E N) (A.toLinearMap.comp ((dual A).comp B).toLinearMap) = _
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℝ
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact dual_pair ha _ _

theorem inner_integrable {f g : E m → E N} (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => ⟪f x,g x⟫_ℝ) volume := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  apply subset_tsupport g
  intro h
  exact hx (by change ⟪f x,g x⟫_ℝ = 0; rw [h, inner_zero_right])

abbrev e (i : Fin m) : E m := EuclideanSpace.single i 1

theorem graph_ibp (hf : ContDiff ℝ ∞ F) (hp : Function.LeftInverse p F)
    {Y : E m → E N} (hy : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    (∫ u, ∑ i, ⟪flux F i u, fderiv ℝ Y u (e i)⟫_ℝ) =
    -(∫ u, ⟪laplace F u, Y u⟫_ℝ * columnJacobian (fderiv ℝ F u)) := by
  have h1 (i : Fin m) := inner_integrable
    (((flux_smooth hf hp i).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := e i))) hy.continuous hc
  have h2 (i : Fin m) := inner_integrable (flux_smooth hf hp i).continuous
    ((hy.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ (e i))
  have h3 (u : E m) : columnJacobian (fderiv ℝ F u) ≠ 0 := by
    unfold columnJacobian
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    exact (Real.sqrt_pos.2 (det_pos (inj_deriv hf hp u))).ne'
  have eq (u : E m) : ⟪laplace F u, Y u⟫_ℝ * columnJacobian (fderiv ℝ F u) =
      ∑ i, ⟪fderiv ℝ (flux F i) u (e i), Y u⟫_ℝ := by
    unfold laplace SmoothSurface.laplace
    rw [real_inner_smul_left, mul_comm, ← mul_assoc, mul_inv_cancel₀ (h3 u), one_mul,
      sum_inner]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => h2 i), integral_finsetSum _ (fun i _ => h1 i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ)
      (f := flux F i) (g := Y) (v := e i) (h1 i) (h2 i)
      (inner_integrable (flux_smooth hf hp i).continuous hy.continuous hc)
      (fun x _ => (flux_smooth hf hp i).differentiable one_ne_zero x)
      (fun x _ => hy.differentiable one_ne_zero x)

open Set
open scoped ENNReal

theorem graph_area (hm : 1 ≤ m) (hn : m ≤ N) (hf : ContDiff ℝ ∞ F)
    (hp : Function.LeftInverse p F) (g : E N → ℝ) :
    (∫ x in range F, g x ∂H m) =
      ∫ u, g (F u) * columnJacobian (fderiv ℝ F u) := by
  have he := hp.isClosedEmbedding p.continuous hf.continuous
  have heq : (H m).restrict (range F) =
      ((euclideanVolume m).withDensity (columnJacobianAtENNReal F)).map F := by
    ext t ht
    have hpre := hf.continuous.measurable ht
    rw [Measure.map_apply hf.continuous.measurable ht, withDensity_apply _ hpre,
      Measure.restrict_apply ht]
    have hl : LocallyLipschitzOn univ F :=
      (hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).locallyLipschitz.locallyLipschitzOn
    rw [(fullColumnArea hm hn isOpen_univ hl hpre.nullMeasurableSet
      (fun u _ => ⟨⟨mem_univ _,hf.differentiable (by simp) u⟩,inj_deriv hf hp u⟩)).2]
    have hcount : (fun y => ((fiber (F ⁻¹' t) F y).encard : ℝ≥0∞)) =
        (t ∩ range F).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases h : y ∈ t ∩ range F
      · rw [indicator_of_mem h]
        obtain ⟨hy,u,rfl⟩ := h
        have hsing : fiber (F ⁻¹' t) F (F u) = {u} := by
          ext v
          exact ⟨fun hv => hp.injective hv.2, by rintro rfl; exact ⟨hy,rfl⟩⟩
        simp [hsing]
      · rw [indicator_of_notMem h, show fiber (F ⁻¹' t) F y = ∅ from
          eq_empty_of_forall_notMem fun u hu => h ⟨hu.2 ▸ (show F u ∈ t from hu.1),u,hu.2⟩]
        simp
    rw [hcount,lintegral_indicator (ht.inter he.isClosed_range.measurableSet),setLIntegral_one]
  have hJ : columnJacobianAtENNReal F =
      fun u => ENNReal.ofReal (columnJacobian (fderiv ℝ F u)) := by
    funext u
    simp [columnJacobianAtENNReal,columnJacobianAt,hf.differentiable (by simp) u]
  rw [heq,he.integral_map,hJ,integral_withDensity_eq_integral_toReal_smul
    (jac_smooth hf hp).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [smul_eq_mul,columnJacobian, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

variable {U M W : Set (E N)} {T : E N → G N m} {V : Varifold U m} {c : ℝ}

theorem weight_formula (hv : V.Represents M (fun _ => c) T) :
    V.weight = ENNReal.ofReal c • surfaceMeasure U m M := by
  have ht := hv.1.2.2.2.2.1.mono_ac (withDensity_absolutelyContinuous
    (surfaceMeasure U m M) (fun _ => ENNReal.ofReal c))
  unfold Varifold.weight
  rw [hv.2,tangentGraphMeasure, AEMeasurable.map_map_of_aemeasurable
    measurable_fst.aemeasurable (show AEMeasurable (fun x : U => (x,T x.val)) (surfaceWeight m M (fun _ => c)) from aemeasurable_id.prodMk ht)]
  change Measure.map id (surfaceWeight m M (fun _ : U => c)) = _
  rw [Measure.map_id,surfaceWeight,withDensity_const]

theorem surface_integral (hv : V.Represents M (fun _ => c) T) (g : E N → ℝ) :
    (∫ x, g x.val ∂V.weight) = (ENNReal.ofReal c).toReal • ∫ x in M, g x ∂H m := by
  rw [weight_formula hv,integral_smul_measure,surfaceMeasure,
    ← (MeasurableEmbedding.subtype_coe V.property.1.measurableSet).integral_map g,
    map_comap_subtype_coe V.property.1.measurableSet,
    Measure.restrict_restrict V.property.1.measurableSet,inter_eq_self_of_subset_right hv.1.1]

theorem variation_integral (hv : V.Represents M (fun _ => c) T) (X : VariationTest U) :
    V.firstVariation X = (ENNReal.ofReal c).toReal •
      ∫ x in M, tangentialDiv (T x) X.val x ∂H m := by
  have ht := hv.1.2.2.2.2.1.mono_ac (withDensity_absolutelyContinuous
    (surfaceMeasure U m M) (fun _ => ENNReal.ofReal c))
  let tr : (E N →L[ℝ] E N) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E N) A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ (E N)) A.toLinearMap B.toLinearMap
      map_smul' := fun r A => map_smul (LinearMap.trace ℝ (E N)) r A.toLinearMap }
  have hct : Continuous (fun z : GrassmannBundle U m =>
      tangentialDiv z.2 X.val z.1.val) :=
    tr.toContinuousLinearMap.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).clm_comp
        ((X.property.1.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.comp continuous_fst)))
  rw [Varifold.firstVariation,hv.2,tangentGraphMeasure,integral_map
    (show AEMeasurable (fun x : U => (x,T x.val)) (surfaceWeight m M (fun _ => c)) from aemeasurable_id.prodMk ht) hct.aestronglyMeasurable,
    ← surface_integral hv (fun x => tangentialDiv (T x) X.val x),weight_formula hv]
  simp only [surfaceWeight,withDensity_const]

theorem window_integral {g k : E N → ℝ} (hw : IsOpen W)
    (hr : M ∩ W = range F ∩ W)
    (hg : ∀ x, x ∉ W → g x = 0) (hk : ∀ x, x ∉ W → k x = 0)
    (he : ∀ᵐ x ∂(H m).restrict (M ∩ W), g x = k x) :
    (∫ x in M, g x ∂H m) = ∫ x in range F, k x ∂H m := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hk,
    Measure.restrict_restrict hw.measurableSet, Measure.restrict_restrict hw.measurableSet,
    inter_comm W M, inter_comm W (range F), ← hr]
  exact integral_congr_ae he

def graphDiv (F : E m → E N) (p : E N →L[ℝ] E m) (X : E N → E N) (x : E N) :=
  let A := fderiv ℝ F (p x)
  LinearMap.trace ℝ (E N) ((A.comp (dual A)).comp (fderiv ℝ X x)).toLinearMap

theorem localVariation : SmoothMeanCurvatureSpec.localVariation := by
  intro N m U M W T c V F p hm _ hv hpatch X hx
  obtain ⟨hw,hf,hp,hr,ht⟩ := hpatch
  have hz (x : E N) (h : x ∉ W) : fderiv ℝ X.val x = 0 :=
    fderiv_of_notMem_tsupport ℝ (mt (@hx x) h)
  have he := window_integral (m := m) (g := fun x => tangentialDiv (T x) X.val x)
    (k := graphDiv F p X.val) hw hr
    (fun x h => by simp [tangentialDiv,hz x h])
    (fun x h => by simp [graphDiv,hz x h])
    (ht.mono fun x h => by
      unfold tangentialDiv graphDiv
      rw [projection_eq (inj_deriv hf hp (p x)) h])
  let g := fun x => ⟪laplace F (p x),X.val x⟫_ℝ
  have hg (x : E N) (h : x ∉ W) : g x = 0 := by
    have h0 : X.val x = 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hx x) h) |>.eq_of_nhds
    simp [g,h0]
  have hg' := window_integral (m := m) hw hr hg hg (Filter.Eventually.of_forall fun _ => rfl)
  have hy : ContDiff ℝ 1 (X.val ∘ F) := X.property.1.comp (hf.of_le (by simp))
  have hc : HasCompactSupport (X.val ∘ F) := by
    apply HasCompactSupport.of_support_subset_isCompact (X.property.2.1.image p.continuous)
    intro u hu
    exact ⟨F u,subset_tsupport X.val hu,hp u⟩
  rw [variation_integral hv,surface_integral hv g,he,hg',
    graph_area hm V.property.2.1 hf hp, graph_area hm V.property.2.1 hf hp,
    ← smul_neg]
  apply congrArg ((ENNReal.ofReal c).toReal • ·)
  simp only [g,hp _]
  refine Eq.trans ?_ (graph_ibp hf hp hy hc)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  simp only [graphDiv,hp u,trace_eq (inj_deriv hf hp u), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  unfold flux SmoothSurface.flux
  dsimp only
  rw [real_inner_smul_left]
  rw [show (fun u => X.val (F u)) = X.val ∘ F from rfl,
    fderiv_comp u (X.property.1.differentiable one_ne_zero (F u)) (hf.differentiable (by simp) u)]
  rfl

open Filter Topology
section Density
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {ν : VectorMeasure α (E N)}
  [IsFiniteMeasure ν.variation] {h : α → E N}

private theorem simple_density (hi : Integrable h μ)
    (hv : ∀ s, MeasurableSet s → ν s = -(∫ x in s, h x ∂μ)) (f : SimpleFunc α (E N)) :
    ν.Integrable f ∧ Integrable (fun x => ⟪f x,h x⟫_ℝ) μ ∧
    (∫ᵛ x, f x ∂[innerSL ℝ; ν]) = -(∫ x, ⟪f x,h x⟫_ℝ ∂μ) := by
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have e : (SimpleFunc.piecewise s hs (SimpleFunc.const α c) (SimpleFunc.const α 0) :
        α → E N) = s.indicator (fun _ => c) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [e]
    have he : (fun x => ⟪s.indicator (fun _ => c) x,h x⟫_ℝ) =
        s.indicator (fun x => innerSL ℝ c (h x)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [he]
    refine ⟨(integrable_const c).indicator hs,
      ((innerSL ℝ c).integrable_comp hi).indicator hs,?_⟩
    rw [VectorMeasure.integral_indicator_const c hs,hv s hs, map_neg,integral_indicator hs,
      ContinuousLinearMap.integral_comp_comm _ hi.integrableOn]
  | @add f g _ hf hg =>
    rw [SimpleFunc.coe_add]
    simp only [Pi.add_apply,inner_add_left]
    refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,?_⟩
    rw [VectorMeasure.integral_fun_add hf.1 hg.1,integral_add hf.2.1 hg.2.1,hf.2.2,hg.2.2,
      neg_add]

theorem density_integral (hi : Integrable h μ)
    (hv : ∀ s, MeasurableSet s → ν s = -(∫ x in s, h x ∂μ))
    {f : α → E N} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    (∫ᵛ x, f x ∂[innerSL ℝ; ν]) = -(∫ x, ⟪f x,h x⟫_ℝ ∂μ) := by
  let s := {x : E N | ‖x‖ ≤ |C|}
  have hs : (0 : E N) ∈ s := by simp [s]
  let a := SimpleFunc.approxOn f hf s 0 hs
  have hb (n : ℕ) (x : α) : ‖a n x‖ ≤ |C| := SimpleFunc.approxOn_mem hf hs n x
  have hl (x : α) : Tendsto (fun n => a n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf hs (subset_closure ((hc x).trans (le_abs_self C)))
  have h1 : Tendsto (fun n => ∫ᵛ x, a n x ∂[innerSL ℝ; ν]) atTop
      (𝓝 (∫ᵛ x, f x ∂[innerSL ℝ; ν])) := VectorMeasure.tendsto_integral_of_dominated_convergence
    (μ := ν) (B := innerSL ℝ) (fun _ => |C|)
    (fun n => (a n).measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hl)
  have h2 : Tendsto (fun n => ∫ x, ⟪a n x,h x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪f x,h x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |C| * ‖h x‖)
      (fun n => (simple_density hi hv (a n)).2.1.aestronglyMeasurable)
      (hi.norm.const_mul _)
    · exact fun n => Eventually.of_forall fun x =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
    exact Eventually.of_forall fun x => (hl x).inner tendsto_const_nhds
  exact tendsto_nhds_unique (h1.congr (fun n =>
    (simple_density hi hv (a n)).2.2)) h2.neg
end Density


theorem compact_subtype {K : Set (E N)} (hk : IsCompact K) (hu : K ⊆ U) :
    IsCompact ((Subtype.val : U → E N) ⁻¹' K) := by
  rw [IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
  · exact hk
  · rwa [Subtype.range_coe]

theorem generalized_integral {h : U → E N} (hh : V.HasGeneralizedMeanCurvature h)
    (X : VariationTest U) :
    V.firstVariation X = -(∫ x, ⟪X.val x.val,h x⟫_ℝ ∂V.weight) := by
  obtain ⟨hi,ν,hν,hv⟩ := hh
  let : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  obtain ⟨K,hk,hs,_⟩ := exists_compact_between
    (compact_subtype X.property.2.1 X.property.2.2) isOpen_univ (subset_univ _)
  let O : RCOpen U := ⟨interior K,isOpen_interior,
    hk.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hk.isClosed)⟩
  have := ν.property.1 O
  obtain ⟨C,hC⟩ := X.property.2.1.exists_bound_of_continuous X.property.1.continuous
  have hO : Integrable h (V.weight.restrict O.val) :=
    (hi.integrableOn_isCompact hk).mono_set interior_subset
  rw [hν X O hs, density_integral (ν := ν.val O) (f := fun x => X.val x.val) hO (fun s hms => by
    rw [Measure.restrict_restrict hms,hv O s hms])
    (X.property.1.continuous.comp continuous_subtype_val).measurable
    (fun x => hC x.val)]
  apply congrArg Neg.neg
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : X.val x.val = 0 := by
    by_contra hn
    exact hx (hs (subset_tsupport X.val hn))
  rw [hz,inner_zero_left]

theorem laplace_continuous (hf : ContDiff ℝ ∞ F) (hp : Function.LeftInverse p F) :
    Continuous (laplace F) := by
  have h3 (u : E m) : columnJacobian (fderiv ℝ F u) ≠ 0 := by
    unfold columnJacobian
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    exact (Real.sqrt_pos.2 (det_pos (inj_deriv hf hp u))).ne'
  exact ((jac_smooth hf hp).continuous.inv₀ h3).smul (continuous_finsetSum _ fun i _ =>
    ((flux_smooth hf hp i).continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem test_unique {μ : Measure U} (hu : IsOpen U) (hw : IsOpen W)
    {h d : U → E N} (hh : LocallyIntegrable h μ) (hd : LocallyIntegrable d μ)
    (he : ∀ X : VariationTest U, tsupport X.val ⊆ W →
      (∫ x, ⟪X.val x.val,h x⟫_ℝ ∂μ) = ∫ x, ⟪d x,X.val x.val⟫_ℝ ∂μ) :
    ∀ᵐ x ∂μ, x.val ∈ W → h x = d x := by
  let f : E N → E N := Function.extend (Subtype.val : U → E N) (h - d) 0
  have hf (x : U) : f x.val = h x - d x := Subtype.val_injective.extend_apply _ _ _
  have hm := MeasurableEmbedding.subtype_coe hu.measurableSet
  have hi : LocallyIntegrableOn f U (μ.map Subtype.val) := by
    rw [← locallyIntegrable_comap hu.measurableSet,hm.comap_map]
    simp_rw [hf]
    exact hh.sub hd
  suffices hall : ∀ᵐ y ∂μ.map Subtype.val, y ∈ U ∩ W → f y = 0 by
    filter_upwards [hm.ae_map_iff.mp hall] with x hx
    intro hxw
    exact sub_eq_zero.mp ((hf x).symm.trans (hx ⟨x.property,hxw⟩))
  apply (hu.inter hw).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.mono_set inter_subset_left)
  intro g hg hc hs
  rw [hm.integral_map]
  simp_rw [hf,smul_sub]
  have hgc : HasCompactSupport (fun x : U => g x.val) := by
    apply HasCompactSupport.of_support_subset_isCompact (compact_subtype hc (hs.trans inter_subset_left))
    exact fun x hx => subset_tsupport g hx
  have h1 := hh.integrable_smul_left_of_hasCompactSupport
    (hg.continuous.comp continuous_subtype_val) hgc
  have h2 := hd.integrable_smul_left_of_hasCompactSupport
    (hg.continuous.comp continuous_subtype_val) hgc
  simp only [Function.comp_apply] at h1 h2
  rw [integral_sub h1 h2,sub_eq_zero]
  apply ext_inner_left ℝ
  intro v
  have hts : tsupport (fun x => g x • v) ⊆ tsupport g := by
    apply closure_mono
    intro x hx h0
    exact hx (by simp [h0])
  let X : VariationTest U := ⟨fun x => g x • v,
    (hg.of_le (by simp)).smul contDiff_const,
    hc.of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans (hs.trans inter_subset_left)⟩
  have htest := he X (hts.trans (hs.trans inter_subset_right))
  change innerSL ℝ v _ = innerSL ℝ v _
  rw [← (innerSL ℝ v).integral_comp_comm h1,← (innerSL ℝ v).integral_comp_comm h2]
  simpa only [X, Function.comp_apply, innerSL_apply_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (d _) v] using htest

theorem weight_mem (hv : V.Represents M (fun _ => c) T) :
    ∀ᵐ x ∂V.weight, x.val ∈ M := by
  rw [weight_formula hv]
  apply Measure.ae_smul_measure
  apply ((MeasurableEmbedding.subtype_coe V.property.1.measurableSet).ae_map_iff
    (p := fun x => x ∈ M)).mp
  rw [surfaceMeasure,map_comap_subtype_coe V.property.1.measurableSet,
    Measure.restrict_restrict V.property.1.measurableSet,inter_eq_self_of_subset_right hv.1.1]
  exact ae_restrict_mem₀ hv.1.2.1

theorem curvature : SmoothMeanCurvatureSpec.curvature := by
  intro N m U M T c V h hm hc hv hh
  have : IsLocallyFiniteMeasure V.weight := by
    have he : V.weight = surfaceWeight m M (fun _ : U => c) := by
      rw [weight_formula hv,surfaceWeight,withDensity_const]
    rw [he]
    exact hv.1.2.2.2.2.2.2.2
  have step {W F p} (hp : Patch M W T F p) :
      ∀ᵐ x ∂V.weight, x.val ∈ W → h x = laplace F (p x.val) := by
    apply test_unique (d := fun x => laplace F (p x.val)) V.property.1 hp.1 hh.1
    · exact ((laplace_continuous hp.2.1 hp.2.2.1).comp
        (p.continuous.comp continuous_subtype_val)).locallyIntegrable
    intro X hs
    exact neg_injective ((generalized_integral hh X).symm.trans (localVariation hm hc hv hp X hs))
  refine ⟨@step,?_⟩
  intro D hD
  choose W F p hx using (fun x : M => hD x.val x.property)
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable W (fun x => (hx x).2.1.1)
  have hall : ∀ᵐ y ∂V.weight, ∀ x ∈ s, y.val ∈ W x → h y = laplace (F x) (p x y.val) :=
    (ae_ball_iff hs).2 (fun x _ => step (hx x).2.1)
  filter_upwards [weight_mem hv,hall] with y hy hy'
  have hyw : y.val ∈ ⋃ x ∈ s, W x := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨y.val,hy⟩,(hx ⟨y.val,hy⟩).1⟩
  obtain ⟨x,hxs,hxy⟩ := mem_iUnion₂.mp hyw
  exact (hy' x hxs hxy).trans ((hx x).2.2 y.val ⟨hy,hxy⟩).symm

/-- One exceptional set works for every chart, including charts outside the
chosen countable subcover. No global choice of Laplacian is needed. -/
theorem curvature_all_charts {h : U → E N} (hm : 1 ≤ m) (hc : 0 < c)
    (hv : V.Represents M (fun _ => c) T) (hh : V.HasGeneralizedMeanCurvature h)
    (cover : ∀ x ∈ M, ∃ W F p, x ∈ W ∧ Patch M W T F p) :
    ∀ᵐ y ∂V.weight, y.val ∈ M ∧ ∀ W F p, y.val ∈ W → Patch M W T F p →
      h y = laplace F (p y.val) := by
  choose O A q ho using (fun x : M => cover x.val x.property)
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable O (fun x => (ho x).2.1)
  have hall : ∀ᵐ y ∂V.weight, ∀ x ∈ s, y.val ∈ O x → h y = laplace (A x) (q x y.val) :=
    (ae_ball_iff hs).2 (fun x _ => (curvature hm hc hv hh).1 (ho x).2)
  filter_upwards [weight_mem hv,hall,Measure.support_mem_ae (μ := V.weight)] with y hy hy' hys
  refine ⟨hy,?_⟩
  intro W F p hw hp
  have hyw : y.val ∈ ⋃ x ∈ s, O x := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨y.val,hy⟩,(ho ⟨y.val,hy⟩).1⟩
  obtain ⟨x,hxs,hxy⟩ := mem_iUnion₂.mp hyw
  rw [hy' x hxs hxy]
  let B := {z : U | z.val ∈ O x ∧ z.val ∈ W ∧
    laplace (A x) (q x z.val) ≠ laplace F (p z.val)}
  have hB : IsOpen B :=
    ((ho x).2.1.preimage continuous_subtype_val).inter
      ((hp.1.preimage continuous_subtype_val).inter (isOpen_ne_fun
        ((laplace_continuous (ho x).2.2.1 (ho x).2.2.2.1).comp
          ((q x).continuous.comp continuous_subtype_val))
        ((laplace_continuous hp.2.1 hp.2.2.1).comp (p.continuous.comp continuous_subtype_val))))
  have hz : V.weight B = 0 := by
    apply measure_mono_null (t := {z : U | ¬(z.val ∈ O x → h z = laplace (A x) (q x z.val)) ∨
      ¬(z.val ∈ W → h z = laplace F (p z.val))})
    · intro z hz
      exact or_iff_not_imp_left.mpr fun h1 h2 =>
        hz.2.2 (((not_not.mp h1) hz.1).symm.trans (h2 hz.2.1))
    exact measure_union_null (ae_iff.mp ((curvature hm hc hv hh).1 (ho x).2)) (ae_iff.mp ((curvature hm hc hv hh).1 hp))
  by_contra hn
  exact (Measure.mem_support_iff_forall y |>.mp hys B
    (hB.mem_nhds ⟨hxy,hw,hn⟩)).ne' hz

end A056.SmoothMeanCurvature
