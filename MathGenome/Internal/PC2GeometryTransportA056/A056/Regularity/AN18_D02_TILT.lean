import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_TILT
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltAlgebra
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltData
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Metric LinearMap Filter Topology
open scoped ENNReal
namespace A056
open private projAdj projTrace from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltAlgebra
variable {N m : ℕ} {U : Set (E N)}

private theorem gapTrace (S P : G N m) :
    let D := S.val.toLinearMap - P.val.toLinearMap
    projectionGapSq S P = trace ℝ (E N) (D.adjoint ∘ₗ D) := by
  intro D
  rw [trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin N) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
  rfl

theorem projectionDeficit : TiltSpec.projectionDeficit := by
  intro N m S P
  rw [gapTrace]
  exact (tiltAlgebra S P).2.2.2.2

private theorem normal_bound (S P : G N m) (y : E N) :
    let Z := perpProj P y
    ‖S.val Z‖ ^ 2 ≤ projectionGapSq S P * ‖Z‖ ^ 2 := by
  intro Z
  let D := S.val.toLinearMap - P.val.toLinearMap
  have hD : D.adjoint = D := by unfold D; rw [map_sub, projAdj, projAdj]
  have hz : S.val Z = D Z := by
    have hh : P.val (P.val y) = P.val y :=
      DFunLike.congr_fun (show P.val * P.val = P.val from P.property.1.1) y
    change S.val Z = S.val Z - P.val (y - P.val y)
    rw [map_sub, hh, sub_self, sub_zero]
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [hz, ← b.sum_sq_norm_inner_right, projectionGapSq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← adjoint_inner_left, hD, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

private theorem div_eq (S P : G N m) (q x : E N) (u : E N → ℝ)
    (hu : ContDiff ℝ 1 u) :
    let Z := fun y => perpProj P (y - q)
    tangentialDiv S ((u * u) • Z) x =
      u x ^ 2 * (projectionGapSq S P / 2) +
      2 * u x * fderiv ℝ u x (S.val (Z x)) := by
  intro Z
  let d := fderiv ℝ u x
  have du := (hu.differentiable one_ne_zero x).hasFDerivAt
  have dz : HasFDerivAt Z (perpProj P) x := by
    exact (perpProj P).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const q)
  have eq :
      (S.val.comp (fderiv ℝ ((u * u) • Z) x)).toLinearMap =
      (u x * u x) • (S.val.toLinearMap - S.val.toLinearMap ∘ₗ P.val.toLinearMap) +
      (u x • d + u x • d).toLinearMap.smulRight (S.val (Z x)) := by
    rw [((du.mul du).smul dz).fderiv]
    ext1 v
    simp [perpProj, d, smul_sub]
  rw [tangentialDiv, eq, map_add, map_smul, map_sub, projTrace, trace_smulRight,
    gapTrace, (tiltAlgebra S P).2.1]
  simp [d]
  ring

private theorem cutoff (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a : E N) (r : ℝ), 0 < r → ∃ u : E N → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ ball a r ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x ∈ ball a (r/2), u x = 1) ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ K * r⁻¹ := by
  let b : ContDiffBump (0 : E N) := ⟨1/2, 3/4, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨K,hK⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  refine ⟨K, (norm_nonneg _).trans (hK 0), ?_⟩
  intro a r hr
  let L := r⁻¹ • ContinuousLinearMap.id ℝ (E N)
  let g := fun x => L (x - a)
  have hg : ContDiff ℝ 1 g := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hn (x) : dist (g x) 0 = dist x a / r := by
    simp [g, L, norm_smul, abs_of_pos hr, dist_eq_norm, div_eq_inv_mul]
  have hs : tsupport (b ∘ g) ⊆ closedBall a (3/4*r) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hm : g x ∈ Function.support b := hx
    rw [b.support_eq, mem_ball, hn, div_lt_iff₀ hr] at hm
    exact mem_closedBall.mpr hm.le
  refine ⟨b ∘ g, hb.comp hg, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans (closedBall_subset_ball (by linarith)),
    fun x => ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, hn, div_le_iff₀ hr]
    change dist x a ≤ 1 / 2 * r
    linarith [mem_ball.mp hx]
  · intro x
    have dg : HasFDerivAt g L x :=
      L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
    rw [(((hb.differentiable one_ne_zero) _).hasFDerivAt.comp x dg).fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply mul_le_mul (hK _) _ (norm_nonneg _) ((norm_nonneg _).trans (hK 0))
    unfold L
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

private theorem compactTest (X : VariationTest U) :
    IsCompact ((Subtype.val : U → E N) ⁻¹' tsupport X.val) := by
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' X.property.2.1
  rw [Subtype.range_coe]
  exact X.property.2.2

private theorem variationBound (V : Varifold U m) (H : U → E N)
    (h : V.HasGeneralizedMeanCurvature H) (X : VariationTest U) :
    ENNReal.ofReal (V.firstVariation X) ≤
      ∫⁻ x, ENNReal.ofReal (‖H x‖ * ‖X.val x.val‖) ∂V.weight := by
  letI := V.property.1.locallyCompactSpace
  obtain ⟨s,ho,hs,hc⟩ := exists_isOpen_superset_and_isCompact_closure (compactTest X)
  let W : RCOpen U := ⟨s,ho,hc⟩
  obtain ⟨hi,ν,hν,he⟩ := h
  have hm : (ν.val W).variation ≤ V.weight.withDensity (fun x => ‖H x‖ₑ) := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro t ht
    rw [he W t ht, enorm_neg, withDensity_apply _ ht]
    exact (enorm_integral_le_lintegral_enorm H).trans (lintegral_mono_set Set.inter_subset_left)
  rw [hν X W hs]
  apply (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
  rw [← Real.norm_eq_abs, ofReal_norm]
  apply VectorMeasure.enorm_integral_le_lintegral_enorm.trans
  apply (mul_le_of_le_one_left' (show ‖innerSL ℝ (E := E N)‖ₑ ≤ 1 by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (norm_innerSL_le ℝ (E := E N)))).trans
  apply (lintegral_mono' hm (le_refl _)).trans
  have hx : Continuous (fun x : U => X.val x.val) :=
    X.property.1.continuous.comp continuous_subtype_val
  rw [lintegral_withDensity_eq_lintegral_mul₀ hi.aestronglyMeasurable.enorm
    hx.measurable.enorm.aemeasurable]
  simp [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

private theorem integrableDiv (V : Varifold U m) [IsLocallyFiniteMeasure V.weight]
    (X : VariationTest U) :
    Integrable (fun z : GrassmannBundle U m => tangentialDiv z.2 X.val z.1.val) V.val := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hd := X.property.1.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (X.property.2.1.fderiv ℝ).exists_bound_of_continuous hd
  let s := (Subtype.val : U → E N) ⁻¹' tsupport X.val
  have hs : MeasurableSet s := (compactTest X).measurableSet
  have hi : Integrable (s.indicator fun _ => (N : ℝ) * C) V.weight :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (compactTest X).measure_lt_top.ne)
  apply (hi.comp_measurable measurable_fst).mono'
  · apply Continuous.aestronglyMeasurable
    simp_rw [tangentialDiv, trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    fun_prop
  apply Eventually.of_forall
  intro z
  rw [Function.comp_apply, tangentialDiv, trace_eq_sum_inner _ b]
  by_cases hz : z.1 ∈ s
  · rw [Set.indicator_of_mem hz]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin N, C := by
        apply Finset.sum_le_sum
        intro i _
        apply (norm_inner_le_norm _ _).trans
        rw [b.norm_eq_one, one_mul]
        change ‖z.2.val (fderiv ℝ X.val z.1.val (b i))‖ ≤ C
        rw [plane_projection z.2]
        apply ((planeSubspace z.2).norm_starProjection_apply_le _).trans
        apply ((fderiv ℝ X.val z.1.val).le_opNorm _).trans
        rw [b.norm_eq_one, mul_one]
        exact hC _
      _ = _ := by simp
  · have he : fderiv ℝ X.val z.1.val = 0 := fderiv_of_notMem_tsupport ℝ hz
    simp [he, Set.indicator_of_notMem hz]

private theorem integrated {α : Type} [MeasurableSpace α] {μ : Measure α}
    {D B F : α → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hd : Integrable D μ) (hb : AEStronglyMeasurable B μ) (hb0 : ∀ x, 0 ≤ B x)
    (hf0 : ∀ x, 0 ≤ F x)
    (hp : ∀ x, F x ≤ 4 * D x + A * B x)
    (hv : ENNReal.ofReal (∫ x, D x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (B x) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤
      ENNReal.ofReal (4 + A) * ∫⁻ x, ENNReal.ofReal (B x) ∂μ := by
  by_cases h : (∫⁻ x, ENNReal.ofReal (B x) ∂μ) = ∞
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hi : Integrable B μ := ⟨hb, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hb0)).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hj : Integrable (fun x => 4 * D x + A * B x) μ := (hd.const_mul 4).add (hi.const_mul A)
  have hn : 0 ≤ᵐ[μ] (fun x => 4 * D x + A * B x) :=
    Eventually.of_forall fun x => (hf0 x).trans (hp x)
  apply (lintegral_mono (μ := μ) (fun x => ENNReal.ofReal_le_ofReal (hp x))).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hj hn, integral_add (hd.const_mul 4)
    (hi.const_mul A), integral_const_mul, integral_const_mul]
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_mul hA,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hb0),
    ENNReal.ofReal_add (by norm_num) hA, add_mul]
  exact add_le_add (by gcongr) le_rfl
private theorem absorption (S P : G N m) (q x : E N) (u : E N → ℝ)
    (hu : ContDiff ℝ 1 u) (hu0 : 0 ≤ u x)
    {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K)
    (hd : ‖fderiv ℝ u x‖ ≤ K * r⁻¹) :
    let Z := fun y => perpProj P (y - q)
    u x ^ 2 * projectionGapSq S P ≤
      4 * tangentialDiv S ((u * u) • Z) x +
        16 * K ^ 2 * (r⁻¹ ^ 2 * ‖Z x‖ ^ 2) := by
  intro Z
  let g := Real.sqrt (projectionGapSq S P)
  have hg : g ^ 2 = projectionGapSq S P :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hs : ‖S.val (Z x)‖ ≤ g * ‖Z x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hg]
    exact normal_bound S P (x - q)
  let d := fderiv ℝ u x
  have hl : -(K * r⁻¹ * (g * ‖Z x‖)) ≤ d (S.val (Z x)) := by
    apply neg_le_of_abs_le
    rw [← Real.norm_eq_abs]
    exact (d.le_opNorm _).trans (mul_le_mul hd hs (norm_nonneg _) (by positivity))
  rw [div_eq S P q x u hu]
  change _ ≤ 4 * (u x ^ 2 * (projectionGapSq S P / 2) +
    2 * u x * d (S.val (Z x))) + _
  rw [← hg]
  linarith only [mul_le_mul_of_nonneg_left hl hu0, sq_nonneg (u x*g - 4*K*r⁻¹*‖Z x‖)]

private theorem normalize {r A : ℝ} (hr : 0 < r) {a b : ℝ≥0∞}
    (h : a ≤ ENNReal.ofReal A * b) (m : ℕ) :
    a / ENNReal.ofReal (r/2) ^ m ≤
      ENNReal.ofReal (2^m * A) * b / ENNReal.ofReal r ^ m := by
  apply (ENNReal.div_le_div_right h _).trans
  rw [← ENNReal.ofReal_pow (by positivity), div_pow,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne'),
    ENNReal.ofReal_pow hr.le, ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.div_eq_inv_mul]
  exact le_of_eq (by ac_rfl)

private theorem young (r z h : ℝ) (hr : 0 < r) :
    h*z ≤ r⁻¹ ^ 2 * z ^ 2 + r ^ 2 * h ^ 2 := by
  have he : (r⁻¹*z)*(r*h) = h*z := by field_simp
  linarith only [he, sq_nonneg (r⁻¹*z-r*h), sq_nonneg (r⁻¹*z+r*h)]

set_option maxHeartbeats 1000000 in
theorem heightToTilt : TiltSpec.heightToTilt := by
  intro N m _ _
  obtain ⟨K,hK,cut⟩ := cutoff N
  refine ⟨2^m * (4 + 16*K^2), by positivity, ?_⟩
  intro a r hr V H hV hH q P
  obtain ⟨u,hu,hc,hs,h01,hone,hdu⟩ := cut a r hr
  let U := ball a r
  let Z := fun y => perpProj P (y - q)
  have hz : ContDiff ℝ 1 Z := (perpProj P).contDiff.comp (contDiff_id.sub contDiff_const)
  let X : VariationTest U := ⟨(u*u) • Z, (hu.mul hu).smul hz,
    hc.mul_right.smul_right, (tsupport_smul_subset_left _ _).trans
      ((tsupport_mul_subset_left (f := u) (g := u)).trans hs)⟩
  haveI : IsLocallyFiniteMeasure V.weight := by
    obtain ⟨M,θ,T,ht,_⟩ := hV
    rw [ht.weight_eq]
    exact ht.1.2.2.2.2.2.2.2
  let B := fun x : U => r⁻¹ ^ 2 * ‖Z x.val‖ ^ 2 + r ^ 2 * ‖H x‖ ^ 2
  have hZ : Continuous (fun x : U => r⁻¹ ^ 2 * ‖Z x.val‖ ^ 2) := by
    have := hz.continuous
    fun_prop
  have hb : AEStronglyMeasurable B V.weight :=
    hZ.aestronglyMeasurable.add
      (aestronglyMeasurable_const.mul (hH.1.1.aestronglyMeasurable.norm.pow 2))
  have he : (∫⁻ x, ENNReal.ofReal (B x) ∂V.weight) =
      ENNReal.ofReal (r⁻¹ ^ 2) * (∫⁻ x, ENNReal.ofReal (‖Z x.val‖ ^ 2) ∂V.weight) +
      ENNReal.ofReal (r ^ 2) * (∫⁻ x, ENNReal.ofReal (‖H x‖ ^ 2) ∂V.weight) := by
    unfold B
    simp_rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [lintegral_add_left hZ.measurable.ennreal_ofReal]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hv : ENNReal.ofReal (V.firstVariation X) ≤ ∫⁻ x, ENNReal.ofReal (B x) ∂V.weight := by
    apply (variationBound V H hH.1 X).trans
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (young r ‖Z x.val‖ ‖H x‖ hr)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖(u x.val * u x.val) • Z x.val‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
    obtain ⟨h0,h1⟩ := h01 x.val
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)
  let F := fun z : GrassmannBundle U m => u z.1.val ^ 2 * projectionGapSq z.2 P
  have hf (z : GrassmannBundle U m) : 0 ≤ F z :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hm := hb.comp_measurable measurable_fst
  have hm' : (∫⁻ z, ENNReal.ofReal ((B ∘ Prod.fst) z) ∂V.val) =
      ∫⁻ x, ENNReal.ofReal (B x) ∂V.weight :=
    (lintegral_map' hb.aemeasurable.ennreal_ofReal measurable_fst.aemeasurable).symm
  rw [Varifold.tilt, ← he]
  apply normalize hr
  let s := {z : GrassmannBundle U m | z.1.val ∈ ball a (r/2)}
  have hms : MeasurableSet s := (measurable_subtype_coe.comp measurable_fst) measurableSet_ball
  rw [← lintegral_indicator hms]
  apply le_trans (b := ∫⁻ z, ENNReal.ofReal (F z) ∂V.val)
  · apply lintegral_mono
    intro z
    by_cases h : z ∈ s
    · simp [Set.indicator_of_mem h, F, hone _ h]
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  rw [← hm']
  apply integrated (by positivity) (integrableDiv V X) hm
    (fun x => by simp only [Function.comp_apply, B]; positivity) hf
  · intro z
    apply (absorption z.2 P q z.1.val u hu (h01 _).1 hr hK (hdu _)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ r^2 * ‖H z.1‖^2)) (by positivity))
  · rw [hm']
    exact hv

/-- Identification of the height integrand with distance to the affine plane. -/
theorem norm_perpProj_sub_eq_infDist (P : G N m) (x q : E N) :
    ‖perpProj P (x - q)‖ =
      infDist x ((fun y => y + q) '' (planeSubspace P : Set (E N))) := by
  have h : Isometry (fun y : E N => y + q) :=
    Isometry.of_dist_eq fun y z => dist_add_right _ _ _
  have ht := infDist_image (x := x - q) (t := (planeSubspace P : Set (E N))) h
  simp only [sub_add_cancel] at ht
  rw [ht, ← (planeSubspace P).dist_starProjection_eq_infDist, dist_eq_norm,
    perpProj, plane_projection P]
  rfl

end A056
