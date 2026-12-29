import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_PLANAR_MINIMIZERS
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_MINIMIZER_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PlanarCone
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UnitPlaneRegularPoint
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_MINIMIZER_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PlanarCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UnitPlaneRegularPoint
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal CompactlySupported
namespace A056.Planar

variable {U s : Set (E 2)} {V : Varifold U 1}
  {B : Varifold (univ : Set (E 2)) 1}

lemma weight_unique {μ σ : Measure U} (ho : IsOpen U)
    (h : IsPerimeterMeasure s μ) (k : IsPerimeterMeasure s σ) : μ = σ := by
  obtain ⟨D,hd,rfl⟩ := h
  obtain ⟨F,hf,rfl⟩ := k
  rw [Reduced.gradientUnique ho hd hf]

lemma cone_pos (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hb : B.IsUnitBoundary s) (hn : B.val ≠ 0) : 0 < perimeter s (ball 0 1) := by
  obtain ⟨_,ν,T,hp,_,_,ht⟩ := hb
  have hw : B.weight ≠ 0 := by
    intro h
    exact hn (ht.trans (by rw [h, Measure.map_zero]))
  obtain ⟨x,hx⟩ := Measure.nonempty_support hw
  have lf : HasLocallyFinitePerimeter univ s := ⟨subset_univ _,hs.2.1,hs.2.2.1⟩
  obtain ⟨h₁,h₂⟩ := (reducedBorel isOpen_univ lf hp).2.2.2.2.2 x hx 1 zero_lt_one (subset_univ _)
  by_contra! h
  obtain ⟨_,_,D,hd,he,_⟩ := id hp
  have hz : B.weight (Subtype.val ⁻¹' ball (0 : E 2) 1) = 0 := by
    rw [he, ← (bvVariation_theorem isOpen_univ hd.1).2.1 D hd |>.2.2 _ isOpen_ball (subset_univ _)]
    exact nonpos_iff_eq_zero.mp h
  have off : ∀ y ∈ ball (0 : E 2) 1, y ∉ Subtype.val '' B.weight.support := by
    rintro _ hy ⟨z,hz',rfl⟩
    exact (Measure.mem_support_iff_forall z |>.mp hz' _
      (continuous_subtype_val.continuousAt (isOpen_ball.mem_nhds hy))).ne' hz
  obtain ⟨b,hb⟩ := Sides.constSide isOpen_univ hs.2.1 (μ := B.weight) (ν := ν)
    (by assumption) isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.mpr zero_lt_one)) (subset_univ _) off
  let a := (1 + ‖x.val‖)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hconst : ∀ᵐ y ∂volume, y ∈ ball x.val 1 → (y ∈ s ↔ b) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume ha.ne').ae hb,hc.2 a ha] with y hy he hyb
    have hm : a • y ∈ ball (0 : E 2) 1 := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos ha,show a = (1 + ‖x.val‖)⁻¹ from rfl,
        inv_mul_lt_iff₀ (by positivity : 0 < 1 + ‖x.val‖),mul_one]
      exact lt_of_le_of_lt (by simpa using dist_triangle y x.val 0) (add_lt_add_left (show dist y x.val < 1 from hyb) ‖x.val‖)
    rw [← hy hm]
    by_cases h : a • y ∈ s <;> by_cases k : y ∈ s <;> simp [characteristic,h,k] at he ⊢
  by_cases h : b
  · apply h₂.ne'
    suffices ∀ᵐ y ∂volume, y ∉ ball x.val 1 \ s by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using this
    filter_upwards [hconst] with y hy k using k.2 ((hy k.1).mpr h)
  · apply h₁.ne'
    suffices ∀ᵐ y ∂volume, y ∉ s ∩ ball x.val 1 by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using this
    filter_upwards [hconst] with y hy k using h ((hy k.2).mp k.1)

lemma half_plane (hs : GloballyMinimizesPerimeter s) (hb : B.IsUnitBoundary s)
    (hn : B.val ≠ 0) {e : E 2} (he : ‖e‖ = 1)
    (ha : s =ᵐ[volume] {y | ⟪y,e⟫ < 0}) :
    ∃ P : G 2 1, B.val.map (Prod.map Subtype.val id) =
      ((H (1 : ℕ)).restrict (planeSubspace P : Set (E 2))).map (fun y => (y,P)) := by
  obtain ⟨_,ν,T,hp,_,ht,hv⟩ := hb
  obtain ⟨_,μ,hm,_,_,_,D,hd,heq,hp'⟩ := PerimeterScaling.halfSpace e he
  have hg : RepresentsGradient univ (characteristic s) D := by
    refine ⟨hs.2.2.1.1,fun X hX W hw => (hd.2 X hX W hw).trans ?_⟩
    unfold distributionalGradient
    rw [Measure.restrict_univ]
    congr 1
    apply integral_congr_ae
    exact (PerimeterLimit.charAE ha).symm.mul (EventuallyEq.rfl)
  have hμ : μ = B.weight := weight_unique isOpen_univ ⟨D,hg,heq⟩ (by
    obtain ⟨_,_,F,hf,hv',_⟩ := hp
    exact ⟨F,hf,hv'⟩)
  rw [hμ] at hm heq hp'
  have hq : IsOutwardPolar s B.weight (fun _ => e) :=
    ⟨aemeasurable_const,Eventually.of_forall fun _ => he,D,hg,heq,hp'⟩
  have := (PerimeterLimit.radon isOpen_univ hp).2.1
  have eq := (Reduced.independence isOpen_univ hp _ hq).2
  have hT : ∀ᵐ x ∂B.weight, ∀ v, (T x).val v = v - ⟪e,v⟫ • e := by
    filter_upwards [ht,Surface.carried isOpen_univ hp,Surface.carried isOpen_univ hq] with x h p q v
    rw [h,p.2,eq,← q.2]
  have : NeZero B.weight := ⟨fun h => hn (hv.trans (by rw [h,Measure.map_zero]))⟩
  obtain ⟨x,hx⟩ := hT.exists
  let P := T x
  have ep : (planeSubspace P : Set (E 2)) = {y | ⟪y,e⟫ = 0} := by
    ext y
    change y ∈ planeSubspace P ↔ ⟪y,e⟫ = 0
    rw [← Submodule.starProjection_eq_self_iff,← plane_projection,show P = T x from rfl,
      hx,sub_eq_self,smul_eq_zero,or_iff_left (norm_ne_zero_iff.mp (by rw [he]; norm_num)),
      real_inner_comm]
  have hval : B.val = B.weight.map (fun y => (y,P)) := by
    refine hv.trans (Measure.map_congr ?_)
    filter_upwards [hT] with y hy
    exact Prod.ext rfl (Subtype.ext (ContinuousLinearMap.ext fun v => (hy v).trans (hx v).symm))
  refine ⟨P,?_⟩
  rw [hval,Measure.map_map (by fun_prop) (by fun_prop),ep]
  change _ = ((H (((2-1 : ℕ) : ℝ))).restrict {y | ⟪y,e⟫ = 0}).map (fun y => (y,P))
  rw [← hm,Measure.map_map (by fun_prop) measurable_subtype_coe]
  rfl

lemma regular (bl : MinimizerBlowupSpec.statement) (cl : PlanarConeSpec.conclusion)
    (reg : UnitPlaneRegularPointSpec.regular) (hs : MinimizesPerimeter U s)
    (hv : V.IsUnitBoundary s) (x : U) (hx : x ∈ V.M) : IsSmoothSupportPoint 1 V.weight x := by
  let r := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hr : ∀ j, 0 < r j := fun j => by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Antitone r := fun i j h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)
  obtain ⟨φ,F,C,hφ,hF,hc,hC,hn,_,_,hl⟩ := bl (m := 1) le_rfl hs V hv x hx r hr hd ht
  obtain ⟨e,he,ha⟩ := cl hF hc (cone_pos hF hc hC hn)
  obtain ⟨P,hP⟩ := half_plane hF hC hn he ha
  refine reg (m := 1) le_rfl hs hv x hx P (r ∘ φ) (fun i => hr _) (ht.comp hφ.tendsto_atTop) ?_
  intro f
  erw [← hP,integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  convert hl f using 2
  erw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  rfl
  rfl

variable {W : Set (E 2)} {N : E 2 → E 2}

lemma normal_range (ow : IsOpen W) (cn : ContDiffOn ℝ ∞ N W)
    (unit : ∀ y ∈ W, ‖N y‖ = 1) {y} (hy : y ∈ W) (v : E 2) :
    ⟪N y,fderiv ℝ N y v⟫ = 0 := by
  have h : (fun z => ⟪N z,N z⟫) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [ow.mem_nhds hy] with z hz
    simp [unit z hz]
  have d := (cn.differentiableOn (by simp) y hy).differentiableAt (ow.mem_nhds hy)
  have t := fderiv_inner_apply ℝ d d v
  rw [h.fderiv_eq,fderiv_const_apply,zero_apply,real_inner_comm (N y) _] at t
  linarith

lemma normal_flat (ow : IsOpen W) (cn : ContDiffOn ℝ ∞ N W)
    (unit : ∀ y ∈ W, ‖N y‖ = 1) {y} (hy : y ∈ W) (hz : divergence N y = 0)
    (v : E 2) (hv : ⟪N y,v⟫ = 0) : fderiv ℝ N y v = 0 := by
  by_cases h : v = 0
  · simp [h]
  have hn : N y ≠ 0 := norm_ne_zero_iff.mp (by rw [unit y hy]; norm_num)
  have hd := (ℝ ∙ N y).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,finrank_euclideanSpace_fin] at hd
  have eq : ℝ ∙ v = (ℝ ∙ N y)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (singleton_subset_iff.mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv)))
      (by rw [finrank_span_singleton h]; omega)
  let D := (fderiv ℝ N y).toLinearMap
  let l := (‖v‖ ^ 2)⁻¹ • ((innerSL ℝ v).toLinearMap.comp D)
  have hl : D = l.smulRight v := by
    apply LinearMap.ext
    intro z
    have hm : D z ∈ ℝ ∙ v := by
      rw [eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact normal_range ow cn unit hy z
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    change D z = ((‖v‖ ^ 2)⁻¹ * ⟪v,D z⟫) • v
    rw [← ha,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),mul_one]
  change LinearMap.trace ℝ (E 2) D = 0 at hz
  rw [hl,LinearMap.trace_smulRight] at hz
  change D v = 0
  rw [hl,LinearMap.smulRight_apply,hz,zero_smul]

open private PerimeterStationarity.tr_cont PerimeterStationarity.tr from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity

lemma zero_div (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary s)
    {ν : U → E 2} (hp : IsOutwardPolar s V.weight ν)
    (ow : IsOpen W) (hw : W ⊆ U) (cn : ContDiffOn ℝ ∞ N W)
    (unit : ∀ y ∈ W, ‖N y‖ = 1)
    (hn : ∀ᵐ y ∂V.weight, y.val ∈ W → ν y = N y.val) :
    ∀ y ∈ W, y ∈ Subtype.val '' V.weight.support → divergence N y = 0 := by
  have st := PerimeterStationarity.stationary hs hv
  obtain ⟨_,ν',T,hp',ht,hproj,hval⟩ := hv
  have := (PerimeterLimit.radon hs.1 hp).2.1
  have eq := (Reduced.independence hs.1 hp' _ hp).2
  have hd : ContinuousOn (divergence N) W :=
    PerimeterStationarity.tr_cont.comp_continuousOn
      (cn.fderiv_of_isOpen (m := 0) ow (by simp)).continuousOn
  have hi : LocallyIntegrableOn (divergence N) W (V.weight.map Subtype.val) := by
    rw [locallyIntegrableOn_iff ow.isLocallyClosed]
    intro K hk hc
    exact (hd.mono hk).integrableOn_of_subset_isCompact hc hc.measurableSet Subset.rfl
      (Surface.finite hs.1 (by rwa [hc.isClosed.closure_eq])
        (by rw [hc.isClosed.closure_eq]; exact hk.trans hw)).ne
  have hae : ∀ᵐ y ∂V.weight.map Subtype.val, y ∈ W → divergence N y = 0 := by
    apply ow.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro φ hφ hcompact hsub
    let X := fun y => φ y • N y
    have hsup : tsupport X ⊆ tsupport φ := tsupport_smul_subset_left φ N
    have cx : ContDiff ℝ 1 X := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      by_cases hy : y ∈ W
      · exact (hφ.contDiffAt.smul (cn.contDiffAt (ow.mem_nhds hy))).of_le (by simp)
      · exact contDiffAt_const.congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hsub (hsup h))))
    let Y : VariationTest U := ⟨X,cx,hcompact.isCompact.of_isClosed_subset (isClosed_tsupport _) hsup,hsup.trans (hsub.trans hw)⟩
    have c : Continuous (fun z : GrassmannBundle U 1 => tangentialDiv z.2 X z.1.val) :=
      PerimeterStationarity.tr_cont.comp ((continuous_subtype_val.comp continuous_snd).mul
        ((cx.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.comp continuous_fst)))
    refine Eq.trans ?_ (st Y)
    unfold Varifold.firstVariation
    erw [(MeasurableEmbedding.subtype_coe hs.1.measurableSet).integral_map,hval,
      integral_map (aemeasurable_id.prodMk ht) c.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hproj,hn,Surface.carried hs.1 hp',Surface.carried hs.1 hp] with y p h a b
    change φ y.val • divergence N y.val = tangentialDiv (T y) X y.val
    by_cases hy : y.val ∈ W
    · have en : ν' y = N y.val := by rw [a.2,eq,← b.2,h hy]
      have d := (cn.differentiableOn (by simp) _ hy).differentiableAt (ow.mem_nhds hy)
      have e : (T y).val.comp (fderiv ℝ X y.val) = φ y.val • fderiv ℝ N y.val := by
        ext1 v
        have pn : (T y).val (N y.val) = 0 := by
          rw [p,en,real_inner_self_eq_norm_sq,unit _ hy]; simp
        have pd : (T y).val (fderiv ℝ N y.val v) = fderiv ℝ N y.val v := by
          rw [p,en,normal_range ow cn unit hy]; simp
        unfold X
        rw [fderiv_fun_smul (hφ.differentiable (by simp) _) d]
        simp [pn,pd]
      rw [tangentialDiv,e,divergence,ContinuousLinearMap.toLinearMap_smul,map_smul]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@hsub _) hy),zero_smul,tangentialDiv,
        fderiv_of_notMem_tsupport ℝ (fun h => hy (hsub (hsup h)))]
      simp
  rintro _ hy ⟨z,hz,rfl⟩
  by_contra h
  have ho := hd.isOpen_inter_preimage ow (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℝ))))
  have pos := (Measure.mem_support_iff_forall z).mp hz _
    (continuous_subtype_val.continuousAt (ho.mem_nhds ⟨hy,h⟩))
  rw [← Measure.map_apply measurable_subtype_coe ho.measurableSet] at pos
  exact pos.ne' (show _ = 0 from by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hae] with y hy h using h.2 (hy h.1))

lemma flat_image {g : E 2 → ℝ} (ow : IsOpen W) (cg : ContDiffOn ℝ ∞ g W)
    (cn : ContDiffOn ℝ ∞ N W) (unit : ∀ y ∈ W, ‖N y‖ = 1)
    (ng : ∀ y ∈ W, N y = ‖gradient g y‖⁻¹ • gradient g y)
    {F : E 2 → E 2} {x : E 2} {r : ℝ} (hr : 0 < r) (fx : F x = x)
    (df : DifferentiableOn ℝ F (ball x r))
    (im : ∀ z ∈ ball x r, F z ∈ W ∧ g (F z) = 0 ∧ divergence N (F z) = 0) :
    ∀ z ∈ ball x r, ⟪N x,F z - x⟫ = 0 := by
  have tan (z) (hz : z ∈ ball x r) (v : E 2) : ⟪N (F z),fderiv ℝ F z v⟫ = 0 := by
    have eq : g ∘ F =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (im w hw).2.1
    have d := (cg.differentiableOn (by simp) _ (im z hz).1).differentiableAt
      (ow.mem_nhds (im z hz).1)
    have h := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z d ((df z hz).differentiableAt (isOpen_ball.mem_nhds hz)),fderiv_const_apply] at h
    rw [ng _ (im z hz).1,real_inner_smul_left,inner_gradient_left]
    exact mul_eq_zero_of_right _ (congrArg (fun L : E 2 →L[ℝ] ℝ => L v) h)
  have dn := cn.differentiableOn (by simp)
  have hc (z) (hz : z ∈ ball x r) : N (F z) = N x := by
    have d := dn.comp df (fun w hw => (im w hw).1)
    have k : (ball x r).EqOn (fderiv ℝ (N ∘ F)) 0 := by
      intro w hw
      obtain ⟨hm,_,hd⟩ := im w hw
      rw [fderiv_comp w ((dn _ hm).differentiableAt (ow.mem_nhds hm))
        ((df w hw).differentiableAt (isOpen_ball.mem_nhds hw))]
      exact ContinuousLinearMap.ext fun v => normal_flat ow cn unit hm hd _ (tan w hw v)
    simpa only [Function.comp_apply,fx] using isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball _ _).isPreconnected d k hz (mem_ball_self hr)
  let L := innerSL ℝ (N x)
  have k : (ball x r).EqOn (fderiv ℝ (L ∘ F)) 0 := by
    intro w hw
    rw [fderiv_comp w L.differentiableAt ((df w hw).differentiableAt (isOpen_ball.mem_nhds hw))]
    rw [L.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change ⟪N x,fderiv ℝ F w v⟫ = 0
    simpa only [hc w hw] using tan w hw v
  intro z hz
  rw [inner_sub_right,sub_eq_zero]
  change L (F z) = L x
  simpa only [Function.comp_apply,fx] using isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball _ _).isPreconnected (L.differentiable.comp_differentiableOn df) k hz (mem_ball_self hr)

lemma diameter (hs : MinimizesPerimeter U s) (hv : V.IsUnitBoundary s)
    {ν : U → E 2} (hp : IsOutwardPolar s V.weight ν) (x : U)
    (hx : IsSmoothSupportPoint 1 V.weight x) :
    ∃ r e, 0 < r ∧ ball x.val r ⊆ U ∧ ‖e‖ = 1 ∧
      ∀ y ∈ ball x.val r, y ∈ Subtype.val '' V.weight.support ↔ ⟪e,y - x.val⟫ = 0 := by
  obtain ⟨W,g,N,ow,hxw,hw,cg,_,_,_,cn,hg,hn,_⟩ := smoothSupportSides hs.1 hs.2.1 hp x hx
  have ng := fun y (hy : y ∈ W) => (hg y hy).2.1
  have unit : ∀ y ∈ W, ‖N y‖ = 1 := fun y hy => by
    rw [ng y hy]; exact norm_smul_inv_norm (hg y hy).1
  have hd := zero_div hs hv hp ow hw cn unit hn
  obtain ⟨_,hx,P,f,R,hR,hRU,cf,graph⟩ := hx
  obtain ⟨a,ha,pa,perp⟩ := Sides.axis P rfl
  have an : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  let b := x.val
  let L := fun y => b + P.val (y-b)
  let h := fun y => ⟪a,f (L y)⟫ - ⟪a,y-b⟫
  let F := fun y => y + h y • a
  have eq (y) (hy : y ∈ ball b R) : y ∈ Subtype.val '' V.weight.support ↔ h y = 0 := by
    rw [graph y hy,perp,perp,(smul_left_injective ℝ an).eq_iff,eq_comm,← sub_eq_zero]
  have hb : h b = 0 := (eq _ (mem_ball_self hR)).mp ⟨x,hx,rfl⟩
  have fb : F b = b := by simp [F,hb]
  have cl : ContDiff ℝ ∞ L := by unfold L; fun_prop
  let A := L ⁻¹' ball b R
  have oa : IsOpen A := isOpen_ball.preimage cl.continuous
  have ba : b ∈ A := by simp [A,L,hR]
  have ch : ContDiffOn ℝ ∞ h A :=
    (contDiffOn_const.inner ℝ (cf.comp cl.contDiffOn (mapsTo_preimage _ _))).sub
      (contDiffOn_const.inner ℝ (contDiffOn_id.sub contDiffOn_const))
  have cF : ContDiffOn ℝ ∞ F A := contDiffOn_id.add (ch.smul contDiffOn_const)
  have t : ContinuousAt F b := cF.continuousOn.continuousAt (oa.mem_nhds ba)
  have tf : ball b R ∩ W ∈ 𝓝 (F b) := by
    rw [fb]
    exact inter_mem (ball_mem_nhds b hR) (ow.mem_nhds hxw)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (oa.mem_nhds ba)
    (inter_mem (ball_mem_nhds b hR) (t tf)))
  have im (z) (hz : z ∈ ball b r) : F z ∈ W ∧ g (F z) = 0 ∧ divergence N (F z) = 0 := by
    obtain ⟨ht,hw'⟩ := (sub hz).2.2
    have hf : F z ∈ Subtype.val '' V.weight.support := by
      apply (eq _ ht).mpr
      have l : L (F z) = L z := by simp [F,L,pa]
      change ⟪a,f (L (F z))⟫ - ⟪a,F z-b⟫ = 0
      rw [l]
      simp only [F,add_sub_right_comm z _ b,inner_add_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,ha,h]
      ring
    exact ⟨hw', (hg _ hw').2.2.1.mp hf,hd _ hw' hf⟩
  have flat := flat_image ow cg cn unit ng hr fb
    ((cF.differentiableOn (by simp)).mono fun _ h => (sub h).1) im
  let e := N b
  have he : ‖e‖ = 1 := unit b hxw
  have lin (y) (hy : y ∈ ball b r) : ⟪e,y-b⟫ + h y * ⟪e,a⟫ = 0 := by
    simpa only [F,add_sub_right_comm y _ b,inner_add_right,real_inner_smul_right] using flat y hy
  have ne : ⟪e,a⟫ ≠ 0 := by
    intro hn
    have h' := lin (b + (r/2) • e) (by
      simp [mem_ball,dist_eq_norm,norm_smul,he,abs_of_pos hr,show r/2 < r by linarith])
    simp [hn,real_inner_smul_right,he,hr.ne'] at h'
  refine ⟨r,e,hr,(fun _ hy => ?_),he,?_⟩
  · exact hRU (sub hy).2.1
  intro y hy
  rw [eq y (sub hy).2.1]
  constructor
  · intro k; simpa [k] using lin y hy
  · intro k
    change ⟪e,y-b⟫ = 0 at k
    have j := lin y hy
    rw [k,zero_add] at j
    exact (mul_eq_zero.mp j).resolve_right ne

open private Rigidity.off_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity

lemma one_side (hs : MinimizesPerimeter U s) {ν : U → E 2}
    (hp : IsOutwardPolar s V.weight ν) (x : U)
    {r : ℝ} (hr : 0 < r) (sub : ball x.val r ⊆ U) (e : E 2) (he : ‖e‖ = 1)
    (h : ∀ y ∈ ball x.val r, y ∈ Subtype.val '' V.weight.support ↔ ⟪e,y-x.val⟫ = 0) :
    ∃ b : Prop, ∀ᵐ y ∂volume, y ∈ ball x.val r → ⟪e,y-x.val⟫ < 0 → (y ∈ s ↔ b) := by
  let D := {y ∈ ball x.val r | ⟪e,y⟫ < ⟪e,x.val⟫}
  have od : IsOpen D := isOpen_ball.inter (isOpen_lt (innerSL ℝ e).continuous continuous_const)
  have cd : IsConnected D := by
    refine ⟨⟨x.val + (-r/2) • e,?_,?_⟩,((convex_ball _ _).inter
      (convex_halfSpace_lt (innerSL ℝ e).isLinear _)).isPreconnected⟩
    · simp [mem_ball,dist_eq_norm,norm_smul,he,abs_of_pos hr,show r/2 < r by linarith]
    · simp [inner_add_right,real_inner_smul_right,he]; linarith
  obtain ⟨b,hb⟩ := Sides.constSide hs.1 hs.2.1 hp od cd (inter_subset_left.trans sub)
    (fun y hy k => hy.2.ne (sub_eq_zero.mp (by rw [← inner_sub_right]; exact (h y hy.1).mp k)))
  refine ⟨b,?_⟩
  filter_upwards [hb] with y hy h1 h2
  exact hy ⟨h1,sub_neg.mp (by rwa [inner_sub_right] at h2)⟩

end A056.Planar

namespace A056
open Planar
open private Rigidity.off_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity
theorem planarMinimizers_conditional (bl : MinimizerBlowupSpec.statement)
    (cl : PlanarConeSpec.conclusion) (reg : UnitPlaneRegularPointSpec.regular) :
    PlanarMinimizersSpec.statement := by
  intro U s hs μ hm x hx
  obtain ⟨V,hv⟩ := PerimeterTransport.existence (m := 1) hs.1 hs.2.1 hs.2.2.1
  have eq := weight_unique hs.1 hm (PerimeterTransport.structureLaw hv).2.1
  subst μ
  have sm := Planar.regular bl cl reg hs hv x hx
  obtain ⟨ν,T,hp,_⟩ := hv.2
  obtain ⟨r,e,hr,sub,he,h⟩ := diameter hs hv hp x sm
  have neg : ∀ y ∈ ball x.val r, y ∈ Subtype.val '' V.weight.support ↔ ⟪-e,y-x.val⟫ = 0 :=
    fun y hy => by simp [h y hy]
  obtain ⟨b,hb⟩ := one_side hs hp x hr sub e he h
  obtain ⟨c,hc⟩ := one_side hs hp x hr sub (-e) (by simpa using he) neg
  have hn : ∀ᵐ y ∂volume, ⟪e,y-x.val⟫ ≠ 0 := by
    filter_upwards [Rigidity.off_plane he ⟪x.val,e⟫] with y hy
    rwa [inner_sub_right,sub_ne_zero,real_inner_comm y e,real_inner_comm x.val e]
  have side : ∀ᵐ y ∂volume, y ∈ ball x.val r →
      (y ∈ s ↔ if ⟪e,y-x.val⟫ < 0 then b else c) := by
    filter_upwards [hb,hc,hn] with y l u ne hy
    split
    · exact l hy ‹_›
    · exact u hy (by rw [inner_neg_left,neg_lt_zero]; order)
  have diff : ¬ (b ↔ c) := by
    intro k
    obtain ⟨ht,hq⟩ := Sides.restrictPolar hs.1 hs.2.1 hp
    obtain ⟨p,q⟩ := (reducedBorel hs.1 ht hq).2.2.2.2.2 x hx r hr sub
    have const : ∀ᵐ y ∂volume, y ∈ ball x.val r → (y ∈ s ∩ U ↔ b) := by
      filter_upwards [side] with y hy h
      simp [sub h,hy h,k]
    by_cases t : b
    · apply q.ne'
      suffices ∀ᵐ y ∂volume, y ∉ ball x.val r \ (s ∩ U) by
        simpa only [ae_iff,not_not,ofPred_mem_eq] using this
      filter_upwards [const] with y hy j using j.2 ((hy j.1).mpr t)
    · apply p.ne'
      suffices ∀ᵐ y ∂volume, y ∉ (s ∩ U) ∩ ball x.val r by
        simpa only [ae_iff,not_not,ofPred_mem_eq] using this
      filter_upwards [const] with y hy j using t ((hy j.2).mp j.1)
  by_cases t : b
  · have u : ¬c := fun k => diff (iff_of_true t k)
    refine ⟨r,e,hr,sub,he,h,(ae_restrict_iff' measurableSet_ball).mpr ?_⟩
    filter_upwards [side] with y hy j
    simpa [t,u] using hy j
  · have u : c := by by_contra k; exact diff (iff_of_false t k)
    refine ⟨r,-e,hr,sub,by simpa using he,neg,(ae_restrict_iff' measurableSet_ball).mpr ?_⟩
    filter_upwards [side,hn] with y hy ne j
    rw [hy j,inner_neg_left,neg_lt_zero]
    rcases ne.lt_or_gt with k|k <;> simp [k,t,u,not_lt.mpr k.le]
end A056

theorem _root_.«A056».«planarMinimizers» : _root_.«A056».«PlanarMinimizersSpec».«statement» :=
  @_root_.«A056».«planarMinimizers_conditional» (@_root_.«A056».«minimizerBlowup») (@_root_.«A056».«planarCone») (@_root_.«A056».«Varifold».«unitPlaneRegularPoint»)
