import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CancellativeL2
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CancellativeKernel
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingTestLimits
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Batteries.Tactic.OpenPrivate

/-! # L² boundedness of a cancellative standard kernel form -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace ContDiff

namespace FourierAN06.Testing

open Reproducing

variable {d : ℕ}

open private testToL2 from MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CancellativeL2

private theorem testToL2_coeFn (f : Test d) :
    (testToL2 f : Euclidean d → ℂ) =ᵐ[volume] f :=
  MemLp.coeFn_toLp _

private def testToL2Linear : Test d →ₗ[ℂ] L2 d where
  toFun := testToL2
  map_add' f g := by
    unfold testToL2
    exact MemLp.toLp_add _ _
  map_smul' c f := by
    unfold testToL2
    exact MemLp.toLp_const_smul c _

private theorem denseRange_testToL2 : DenseRange (@testToL2 d) := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := ℂ)
    (μ := (volume : Measure (Euclidean d))) (p := 2) (by simp)).mono
  rintro u ⟨g, hg, hk, hs⟩
  let f : Test d := ⟨g, hs, hk, subset_univ _⟩
  exact ⟨f, Lp.ext ((testToL2_coeFn f).trans hg.symm)⟩

/-- A uniform bound on the tests determines a unique operator on Lebesgue L². -/
private theorem existsUnique_L2_extension_of_testBound (T : TestForm d) {C : ℝ≥0}
    (hC : ∀ f g : Test d, ‖T f g‖ ≤ (C : ℝ) * ‖testToL2 f‖ * ‖testToL2 g‖) :
    ∃! A : L2 d →L[ℂ] L2 d, ∀ f g : Test d, ⟪testToL2 g, A (testToL2 f)⟫_ℂ = T f g := by
  let e : Test d →ₗ[ℂ] L2 d := testToL2Linear
  have he : DenseRange e := denseRange_testToL2
  let ℓ (f : Test d) : Test d →ₗ[ℂ] ℂ :=
    { toFun := fun g => star (T f g)
      map_add' := fun g₁ g₂ => by rw [T.add_right, star_add]
      map_smul' := fun c g => by
        change star (T f (c • g)) = c * star (T f g)
        rw [T.smul_right, star_mul, star_star, mul_comm] }
  have hℓ (f : Test d) (g : Test d) : ‖ℓ f g‖ ≤ ((C : ℝ) * ‖e f‖) * ‖e g‖ := by
    change ‖star (T f g)‖ ≤ (C : ℝ) * ‖testToL2 f‖ * ‖testToL2 g‖
    simpa only [norm_star] using hC f g
  let L (f : Test d) : StrongDual ℂ (L2 d) := (ℓ f).extendOfNorm e
  have hL (f g : Test d) : L f (e g) = star (T f g) :=
    LinearMap.extendOfNorm_eq he ⟨_, hℓ f⟩ g
  let v (f : Test d) : L2 d := (InnerProductSpace.toDual ℂ (L2 d)).symm (L f)
  have hv (f g : Test d) : ⟪e g, v f⟫_ℂ = T f g := by
    rw [← inner_conj_symm]
    change star (inner ℂ ((InnerProductSpace.toDual ℂ (L2 d)).symm (L f)) (e g)) = _
    rw [InnerProductSpace.toDual_symm_apply, hL, star_star]
  have ext_test {u v : L2 d} (h : ∀ g, ⟪e g, u⟫_ℂ = ⟪e g, v⟫_ℂ) : u = v := by
    apply ext_inner_left ℂ
    intro w
    exact congrFun (he.equalizer
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext h)) w
  let V : Test d →ₗ[ℂ] L2 d :=
    { toFun := v
      map_add' := fun f₁ f₂ => ext_test fun g => by
        rw [inner_add_right, hv, hv, hv, T.add_left]
      map_smul' := fun c f => ext_test fun g => by
        change ⟪e g, v (c • f)⟫_ℂ = ⟪e g, c • v f⟫_ℂ
        rw [inner_smul_right, hv, hv, T.smul_left] }
  have hV (f : Test d) : ‖V f‖ ≤ (C : ℝ) * ‖e f‖ := by
    change ‖(InnerProductSpace.toDual ℂ (L2 d)).symm (L f)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le he (by positivity) (hℓ f)
  let A : L2 d →L[ℂ] L2 d := V.extendOfNorm e
  have hA (f : Test d) : A (e f) = v f := LinearMap.extendOfNorm_eq he ⟨_, hV⟩ f
  refine ⟨A, fun f g => ?_, fun B hB => ?_⟩
  · change ⟪e g, A (e f)⟫_ℂ = T f g
    rw [hA, hv]
  · apply ContinuousLinearMap.ext
    intro u
    exact congrFun (he.equalizer B.continuous A.continuous (funext fun f => by
      rw [Function.comp_apply, Function.comp_apply, hA]
      exact ext_test fun g => (hB f g).trans (hv f g).symm)) u

open private weighted_integrable_iff weighted_integral L2_norm_sq
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

private instance : SigmaFinite scaleMeasure := by
  unfold scaleMeasure
  infer_instance

private theorem ae_scale_pos : ∀ᵐ t ∂scaleMeasure, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private def scaleRatio (η s t : ℝ) : ℝ := (min s t / max s t) ^ η

private theorem scaleRatio_integral {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    Integrable (scaleRatio η s) scaleMeasure ∧
      ∫ t, scaleRatio η s t ∂scaleMeasure = 2 / η := by
  let f := fun t => t⁻¹ * scaleRatio η s t
  have he₁ (t : ℝ) (ht : t ∈ Ioc 0 s) : f t = s ^ (-η) * t ^ (η - 1) := by
    have ht₀ : 0 < t := ht.1
    dsimp [f, scaleRatio]
    rw [min_eq_right ht.2, max_eq_left ht.2, Real.div_rpow ht₀.le hs.le,
      Real.rpow_neg hs.le, Real.rpow_sub ht₀, Real.rpow_one]
    ring
  have he₂ (t : ℝ) (ht : t ∈ Ioi s) : f t = s ^ η * t ^ (-η - 1) := by
    have ht₀ : 0 < t := hs.trans ht
    dsimp [f, scaleRatio]
    rw [min_eq_left ht.le, max_eq_right ht.le, Real.div_rpow hs.le ht₀.le,
      Real.rpow_sub ht₀, Real.rpow_neg ht₀.le, Real.rpow_one]
    ring
  have hi₁ : IntegrableOn f (Ioc 0 s) := by
    apply IntegrableOn.congr_fun _ (fun t ht => (he₁ t ht).symm) measurableSet_Ioc
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := η - 1) (by linarith))).const_mul _
  have hi₂ : IntegrableOn f (Ioi s) := by
    apply IntegrableOn.congr_fun _ (fun t ht => (he₂ t ht).symm) measurableSet_Ioi
    exact (integrableOn_Ioi_rpow_of_lt (a := -η - 1) (by linarith) hs).const_mul _
  refine ⟨weighted_integrable_iff.mpr ?_, ?_⟩
  · change IntegrableOn f (Ioi 0)
    rw [← Ioc_union_Ioi_eq_Ioi hs.le]
    exact hi₁.union hi₂
  · rw [weighted_integral]
    change (∫ t in Ioi 0, f t) = _
    rw [← Ioc_union_Ioi_eq_Ioi hs.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
      setIntegral_congr_fun measurableSet_Ioc he₁, setIntegral_congr_fun measurableSet_Ioi he₂,
      integral_const_mul, integral_const_mul,
      ← intervalIntegral.integral_of_le hs.le,
      integral_rpow (Or.inl (by linarith : -1 < η - 1)),
      integral_Ioi_rpow_of_lt (by linarith : -η - 1 < -1) hs]
    rw [show η - 1 + 1 = η by ring, show -η - 1 + 1 = -η by ring,
      Real.zero_rpow hη.ne', sub_zero, Real.rpow_neg hs.le]
    field_simp [hη.ne', (Real.rpow_pos_of_pos hs η).ne']
    norm_num

private def spatialProfile (d : ℕ) (α : ℝ) (z : Euclidean d) : ℝ :=
  (1 + ‖z‖) ^ (-((d : ℝ) + α))

private def spatialMajorant (d : ℕ) (α A : ℝ) (z : Euclidean d) : ℝ :=
  A ^ α / (A + ‖z‖) ^ ((d : ℝ) + α)

private theorem spatialMajorant_integral {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (x : Euclidean d) :
    Integrable (fun y => spatialMajorant d α A (x - y)) volume ∧
      ∫ y, spatialMajorant d α A (x - y) = ∫ z, spatialProfile d α z := by
  have hi : Integrable (spatialProfile d α) volume := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    linarith
  have he (y : Euclidean d) :
      spatialMajorant d α A (x - y) =
        (A ^ d)⁻¹ * spatialProfile d α (A⁻¹ • (y - x)) := by
    have harg : A + ‖x - y‖ = A * (1 + ‖A⁻¹ • (y - x)‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), norm_sub_rev y x]
      field_simp
    unfold spatialMajorant spatialProfile
    rw [harg, Real.mul_rpow hA.le (by positivity), Real.rpow_add hA,
      Real.rpow_natCast, Real.rpow_neg (by positivity)]
    have hp := Real.rpow_pos_of_pos hA α
    field_simp
  simp_rw [he]
  refine ⟨((hi.comp_smul (inv_ne_zero hA.ne')).comp_sub_right x).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z : Euclidean d => spatialProfile d α (A⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume _ hA.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hA.ne'),
    one_mul]

private abbrev ScaleSpace (d : ℕ) := ℝ × Euclidean d

private def scaleSpaceMeasure (d : ℕ) : Measure (ScaleSpace d) :=
  scaleMeasure.prod volume

private instance : SigmaFinite (scaleSpaceMeasure d) := by
  unfold scaleSpaceMeasure
  infer_instance

private theorem ae_scaleSpace_pos : ∀ᵐ p ∂scaleSpaceMeasure d, 0 < p.1 :=
  (Measure.ae_prod_iff_ae_ae (p := fun p : ScaleSpace d => 0 < p.1)
    (measurableSet_lt measurable_const measurable_fst)).mpr
    (ae_scale_pos.mono fun _ ht => Eventually.of_forall fun _ => ht)

private def scaleSpaceMajorant (α η : ℝ) (p q : ScaleSpace d) : ℝ :=
  |scaleRatio η p.1 q.1 * spatialMajorant d α (max p.1 q.1) (p.2 - q.2)|

private theorem scaleSpaceMajorant_nonneg (α η : ℝ) (p q : ScaleSpace d) :
    0 ≤ scaleSpaceMajorant α η p q := by
  exact abs_nonneg _

private theorem scaleSpaceMajorant_of_pos (α η : ℝ) {p q : ScaleSpace d}
    (hp : 0 < p.1) (hq : 0 < q.1) :
    scaleSpaceMajorant α η p q =
      scaleRatio η p.1 q.1 * spatialMajorant d α (max p.1 q.1) (p.2 - q.2) := by
  apply abs_of_nonneg
  unfold scaleRatio spatialMajorant
  have hmin : 0 < min p.1 q.1 := lt_min hp hq
  have hmax : 0 < max p.1 q.1 := hp.trans_le (le_max_left _ _)
  positivity

private theorem scaleSpaceMajorant_swap (α η : ℝ) (p q : ScaleSpace d) :
    scaleSpaceMajorant α η p q = scaleSpaceMajorant α η q p := by
  simp only [scaleSpaceMajorant, scaleRatio, spatialMajorant,
    norm_sub_rev p.2 q.2, min_comm p.1 q.1, max_comm p.1 q.1]

private theorem scaleSpaceMajorant_measurable (α η : ℝ) :
    Measurable (fun z : ScaleSpace d × ScaleSpace d => scaleSpaceMajorant α η z.1 z.2) := by
  unfold scaleSpaceMajorant scaleRatio spatialMajorant
  fun_prop

private theorem scaleSpaceMajorant_integral {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (p : ScaleSpace d) (hp : 0 < p.1) :
    Integrable (scaleSpaceMajorant α η p) (scaleSpaceMeasure d) ∧
      ∫ q, scaleSpaceMajorant α η p q ∂scaleSpaceMeasure d =
        (2 / η) * ∫ z, spatialProfile d α z := by
  obtain ⟨hratio, hratioInt⟩ := scaleRatio_integral hη hp
  have hrow (t : ℝ) (ht : 0 < t) :=
    spatialMajorant_integral hα (hp.trans_le (le_max_left p.1 t)) p.2
  have hsection : ∀ᵐ t ∂scaleMeasure, Integrable (fun y : Euclidean d =>
      scaleSpaceMajorant α η p (t, y)) volume := by
    filter_upwards [ae_scale_pos] with t ht
    refine ((hrow t ht).1.const_mul (scaleRatio η p.1 t)).congr ?_
    exact Eventually.of_forall fun y => (scaleSpaceMajorant_of_pos α η hp (q := (t, y)) ht).symm
  have hfactor : (fun t => ∫ y : Euclidean d, scaleSpaceMajorant α η p (t, y))
      =ᵐ[scaleMeasure] fun t => scaleRatio η p.1 t * ∫ z, spatialProfile d α z := by
    filter_upwards [ae_scale_pos] with t ht
    conv_lhs => arg 2; ext y; rw [scaleSpaceMajorant_of_pos α η hp (q := (t, y)) ht]
    simp only [integral_const_mul, (hrow t ht).2]
  have hm : Measurable (scaleSpaceMajorant α η p) :=
    (scaleSpaceMajorant_measurable α η).comp measurable_prodMk_left
  have hi : Integrable (scaleSpaceMajorant α η p) (scaleSpaceMeasure d) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hsection, ?_⟩
    simp_rw [Real.norm_of_nonneg (scaleSpaceMajorant_nonneg α η p _)]
    exact (hratio.mul_const _).congr hfactor.symm
  refine ⟨hi, ?_⟩
  change (∫ q : ScaleSpace d, scaleSpaceMajorant α η p q ∂scaleMeasure.prod volume) = _
  rw [integral_prod _ hi, integral_congr_ae hfactor, integral_mul_const, hratioInt]

section Schur

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

private theorem schur_weighted_square {W : X × Y → ℝ} (hW : Measurable W)
    (hW₀ : ∀ z, 0 ≤ W z) {C : ℝ}
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y => W (x, y)) ν ∧ (∫ y, W (x, y) ∂ν) ≤ C)
    {F : X → ℝ} (hF : Measurable F) (hF₂ : Integrable (fun x => F x ^ 2) μ) :
    Integrable (fun z : X × Y => W z * F z.1 ^ 2) (μ.prod ν) ∧
      (∫ z : X × Y, W z * F z.1 ^ 2 ∂μ.prod ν) ≤ C * ∫ x, F x ^ 2 ∂μ := by
  let H (z : X × Y) : ℝ := W z * F z.1 ^ 2
  have hH : Measurable H := hW.mul ((hF.comp measurable_fst).pow_const 2)
  have hH₀ (z : X × Y) : 0 ≤ H z := mul_nonneg (hW₀ z) (sq_nonneg _)
  have hsection : ∀ᵐ x ∂μ, Integrable (fun y => H (x, y)) ν := by
    filter_upwards [hrow] with x hx
    exact hx.1.mul_const (F x ^ 2)
  have hrowH : ∀ᵐ x ∂μ, (∫ y, H (x, y) ∂ν) ≤ C * F x ^ 2 := by
    filter_upwards [hrow] with x hx
    have he : (∫ y, H (x, y) ∂ν) = (∫ y, W (x, y) ∂ν) * F x ^ 2 :=
      integral_mul_const (F x ^ 2) (fun y => W (x, y))
    rw [he]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have heNorm : (fun x => ∫ y, ‖H (x, y)‖ ∂ν) = fun x => ∫ y, H (x, y) ∂ν := by
    funext x
    exact integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg (hH₀ (x, y)))
  have hi : Integrable H (μ.prod ν) := by
    apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
    refine ⟨hsection, ?_⟩
    rw [heNorm]
    exact (hF₂.const_mul C).mono' hH.aestronglyMeasurable.integral_prod_right' <|
      hrowH.mono fun x hx => (Real.norm_of_nonneg (integral_nonneg fun y => hH₀ (x, y))).trans_le hx
  refine ⟨hi, ?_⟩
  change (∫ z, H z ∂μ.prod ν) ≤ _
  rw [integral_prod _ hi, ← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left (hF₂.const_mul C) hrowH

/-- The scalar Schur inequality in its bilinear form. -/
private theorem schur_bilinear {W : X × Y → ℝ} (hW : Measurable W)
    (hW₀ : ∀ z, 0 ≤ W z) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y => W (x, y)) ν ∧ (∫ y, W (x, y) ∂ν) ≤ C)
    (hcol : ∀ᵐ y ∂ν, Integrable (fun x => W (x, y)) μ ∧ (∫ x, W (x, y) ∂μ) ≤ C)
    {F : X → ℝ} {G : Y → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ x, 0 ≤ F x) (hG₀ : ∀ y, 0 ≤ G y)
    (hF₂ : Integrable (fun x => F x ^ 2) μ) (hG₂ : Integrable (fun y => G y ^ 2) ν) :
    Integrable (fun z : X × Y => W z * F z.1 * G z.2) (μ.prod ν) ∧
      (∫ z : X × Y, W z * F z.1 * G z.2 ∂μ.prod ν) ≤
        C * Real.sqrt (∫ x, F x ^ 2 ∂μ) * Real.sqrt (∫ y, G y ^ 2 ∂ν) := by
  obtain ⟨hA, hAb⟩ := schur_weighted_square hW hW₀ hrow hF hF₂
  obtain ⟨hB', hBb'⟩ := schur_weighted_square (hW.comp measurable_swap)
    (fun z => hW₀ z.swap) hcol hG hG₂
  have hB : Integrable (fun z : X × Y => W z * G z.2 ^ 2) (μ.prod ν) := hB'.swap
  have hBb : (∫ z : X × Y, W z * G z.2 ^ 2 ∂μ.prod ν) ≤ C * ∫ y, G y ^ 2 ∂ν := by
    rw [← integral_prod_swap]
    exact hBb'
  let U (z : X × Y) := Real.sqrt (W z) * F z.1
  let V (z : X × Y) := Real.sqrt (W z) * G z.2
  have hmU : Measurable U := (Real.continuous_sqrt.measurable.comp hW).mul (hF.comp measurable_fst)
  have hmV : Measurable V := (Real.continuous_sqrt.measurable.comp hW).mul (hG.comp measurable_snd)
  have hU₂ (z : X × Y) : U z ^ 2 = W z * F z.1 ^ 2 := by
    dsimp only [U]
    rw [mul_pow, Real.sq_sqrt (hW₀ z)]
  have hV₂ (z : X × Y) : V z ^ 2 = W z * G z.2 ^ 2 := by
    dsimp only [V]
    rw [mul_pow, Real.sq_sqrt (hW₀ z)]
  have hUV (z : X × Y) : U z * V z = W z * F z.1 * G z.2 := by
    dsimp only [U, V]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hW₀ z), mul_assoc]
  have hU : MemLp U 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hmU.aestronglyMeasurable).mpr (by simpa only [hU₂] using hA)
  have hV : MemLp V 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hmV.aestronglyMeasurable).mpr (by simpa only [hV₂] using hB)
  refine ⟨(hU.integrable_mul hV).congr (Eventually.of_forall hUV), ?_⟩
  simp_rw [← hUV]
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := μ.prod ν) (f := U) (g := V) (Eventually.of_forall fun z => mul_nonneg (Real.sqrt_nonneg _) (hF₀ z.1))
    (Eventually.of_forall fun z => mul_nonneg (Real.sqrt_nonneg _) (hG₀ z.2))
    (by simpa using hU) (by simpa using hV)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, hU₂, hV₂] at hHolder
  refine hHolder.trans ?_
  calc
    _ ≤ Real.sqrt (C * ∫ x, F x ^ 2 ∂μ) * Real.sqrt (C * ∫ y, G y ^ 2 ∂ν) :=
      mul_le_mul (Real.sqrt_le_sqrt hAb) (Real.sqrt_le_sqrt hBb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC, mul_mul_mul_comm, Real.mul_self_sqrt hC, mul_assoc]

end Schur

private theorem integrable_of_continuous_on_compact
    {P F : Type*} [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] [SeminormedAddCommGroup F]
    {μ : Measure P} [IsFiniteMeasure μ] {A : Set P}
    (hA : IsCompact A) (hμ : ∀ᵐ p ∂μ, p ∈ A)
    {f : P → F} (hf : ContinuousOn f A) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hf
  have hm := hf.aestronglyMeasurable (μ := μ) hA.isClosed.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hm
  refine (integrable_const_enorm (μ := μ) (c := ENNReal.ofReal C) (by simp)).mono'_enorm hm ?_
  exact hμ.mono fun p hp => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC p hp)

section CompactIntegration

universe u

variable {E P F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def partialDerivative (J : E × P → F) (p : E × P) : E →L[ℝ] F :=
  (fderiv ℝ J p).comp (ContinuousLinearMap.inl ℝ E P)

private theorem partialDerivative_smooth {J : E × P → F} (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (partialDerivative J) :=
  (hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_comp contDiff_const

private theorem hasFDerivAt_slice {J : E × P → F} (hJ : Differentiable ℝ J)
    (x : E) (p : P) :
    HasFDerivAt (fun y => J (y, p)) (partialDerivative J (x, p)) x := by
  let incl := ContinuousLinearMap.inl ℝ E P
  have h : HasFDerivAt (fun y : E => (y, p)) incl x := by
    simpa only [incl, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
      using incl.hasFDerivAt.add_const (x := x) (0, p)
  exact (hJ (x, p)).hasFDerivAt.comp x h

private theorem partialJet_smooth {J : E × P → F} (hJ : ContDiff ℝ ∞ J) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × P => iteratedFDeriv ℝ n (fun x => J (x, p.2)) p.1) := by
  induction n generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp hJ
  | succ n ih =>
    have he (p : P) : fderiv ℝ (fun x => J (x, p)) = fun x => partialDerivative J (x, p) :=
      funext fun x => (hasFDerivAt_slice (hJ.differentiable (by simp)) x p).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, he]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.contDiff.comp
      (ih (partialDerivative_smooth hJ))

variable [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  {μ : Measure P} [IsFiniteMeasure μ] {A : Set P}

private theorem iteratedFDeriv_compactIntegral [FiniteDimensional ℝ E] [CompleteSpace F]
    (hA : IsCompact A) (hμ : ∀ᵐ p ∂μ, p ∈ A)
    {J : E × P → F} (hJ : ContDiff ℝ ∞ J) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun y => ∫ p, J (y, p) ∂μ) x =
      ∫ p, iteratedFDeriv ℝ n (fun y => J (y, p)) x ∂μ := by
  have hint {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E × P → V}
      (hG : Continuous G) (y : E) : Integrable (fun p => G (y, p)) μ :=
    integrable_of_continuous_on_compact hA hμ
      (hG.comp (continuous_const.prodMk continuous_id)).continuousOn
  induction n generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.integral_comp_comm (hint hJ.continuous x)).symm
  | succ n ih =>
    have hD := partialDerivative_smooth hJ
    have hder (y : E) : fderiv ℝ (fun z => ∫ p, J (z, p) ∂μ) y =
        ∫ p, partialDerivative J (y, p) ∂μ := by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall y 1).prod hA).exists_bound_of_continuousOn
        hD.continuous.continuousOn
      apply HasFDerivAt.fderiv
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le
        (s := Metric.ball y 1) (bound := fun _ => C) (Metric.ball_mem_nhds y one_pos)
      · exact Eventually.of_forall fun z => (hint hJ.continuous z).aestronglyMeasurable
      · exact hint hJ.continuous y
      · exact (hint hD.continuous y).aestronglyMeasurable
      · exact hμ.mono fun p hp z hz => hC (z, p) ⟨Metric.ball_subset_closedBall hz, hp⟩
      · exact integrable_const C
      · exact Eventually.of_forall fun p z _ => hasFDerivAt_slice (hJ.differentiable (by simp)) z p
    have hs (p : P) : fderiv ℝ (fun z => J (z, p)) = fun z => partialDerivative J (z, p) :=
      funext fun z => (hasFDerivAt_slice (hJ.differentiable (by simp)) z p).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hs]
    rw [funext hder]
    dsimp only
    rw [ih hD]
    let L := (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.integral_comp_comm (hint (partialJet_smooth hD n).continuous x)).symm

end CompactIntegration

section TestIntegration

open TopologicalSpace
open scoped BoundedContinuousFunction

open private integral_comp_simple from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

private abbrev SupportedTests (K : Compacts (Euclidean d)) :=
  ContDiffMapSupportedIn (Euclidean d) ℂ ⊤ K

local instance (K : Compacts (Euclidean d)) (n : ℕ) :
    SeminormedAddCommGroup (K →ᵇ (Euclidean d [×n]→L[ℝ] ℂ)) :=
  (inferInstance : NormedAddCommGroup _).toSeminormedAddCommGroup

private def testJet (K : Compacts (Euclidean d)) (n : ℕ) :
    SupportedTests K →L[ℝ] (K →ᵇ (Euclidean d [×n]→L[ℝ] ℂ)) :=
  BoundedContinuousFunction.compContinuousCLM _ ℝ ⟨Subtype.val, continuous_subtype_val⟩ ∘L
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n

private theorem testJet_apply (K : Compacts (Euclidean d)) (n : ℕ)
    (f : SupportedTests K) (x : K) :
    testJet K n f x = iteratedFDeriv ℝ n f x := by
  simp [testJet]

set_option maxHeartbeats 600000 in
private theorem tendsto_supported_of_jets {K : Compacts (Euclidean d)}
    {I : Type*} {l : Filter I} {U : I → SupportedTests K} {V : SupportedTests K}
    (h : ∀ n : ℕ, Tendsto (fun i => testJet K n (U i)) l (𝓝 (testJet K n V))) :
    Tendsto U l (𝓝 V) := by
  rw [(ContDiffMapSupportedIn.withSeminorms ℝ _ _ _ K).tendsto_nhds]
  intro n ε hε
  have ht := Metric.tendsto_nhds.mp (h n) (ε / 2) (half_pos hε)
  filter_upwards [ht] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (half_pos hε).le n _).mpr
  intro x hx
  rw [← testJet_apply K n (U i - V) ⟨x, hx⟩]
  have he : ‖testJet K n (U i - V)‖ = dist (testJet K n (U i)) (testJet K n V) := by
    rw [map_sub, dist_eq_norm]
  exact (BoundedContinuousFunction.norm_coe_le_norm (testJet K n (U i - V)) ⟨x, hx⟩).trans
    (he.trans_le hi.le)

private def asSupported (K : Compacts (Euclidean d)) (f : Test d)
    (hf : tsupport (f : Euclidean d → ℂ) ⊆ K) : SupportedTests K :=
  ⟨f, f.contDiff, fun _ hx => image_eq_zero_of_notMem_tsupport fun he => hx (hf he)⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
  {A : Set P} {μ : Measure P} [IsFiniteMeasure μ]

/-- Integration over compact parameter sets commutes with continuous linear
functionals on the test space when the slices are jointly smooth and share a
compact support. The integrals can be approximated in every derivative seminorm
by the same simple-function sums. -/
private theorem test_integral_compact (hA : IsCompact A) (hAn : A.Nonempty)
    (hμ : ∀ᵐ p ∂μ, p ∈ A)
    {J : Euclidean d × P → ℂ} (hJ : ContDiff ℝ ∞ J)
    {U : P → Test d} {R : Test d} {K : Compacts (Euclidean d)}
    (hU : ∀ p ∈ A, ∀ x, U p x = J (x, p))
    (hUK : ∀ p ∈ A, tsupport (U p : Euclidean d → ℂ) ⊆ K)
    (hR : ∀ x, R x = ∫ p, U p x ∂μ)
    (L : Test d →L[ℝ] ℂ) :
    Integrable (fun p => L (U p)) μ ∧ (∫ p, L (U p) ∂μ) = L R := by
  classical
  obtain ⟨p₀, hp₀⟩ := hAn
  let S (p : P) : SupportedTests K := if hp : p ∈ A then asSupported K (U p) (hUK p hp) else 0
  have hS (p : P) (hp : p ∈ A) (x : Euclidean d) : S p x = J (x, p) := by
    simp only [S, dite_eq_left hp]
    exact hU p hp x
  have hRK : tsupport (R : Euclidean d → ℂ) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) K.isCompact.isClosed
    by_contra h
    exact hx ((hR x).trans (integral_eq_zero_of_ae
      (hμ.mono fun p hp => image_eq_zero_of_notMem_tsupport (fun he => h (hUK p hp he)))))
  let R₀ := asSupported K R hRK
  let L₀ : SupportedTests K →L[ℝ] ℂ := L ∘L TestFunction.ofSupportedInCLM ℝ (subset_univ _)
  have hL (p : P) (hp : p ∈ A) : L₀ (S p) = L (U p) := by
    simp only [S, dite_eq_left hp]
    rfl
  let D₀ (n : ℕ) (p : P) : C(K, Euclidean d [×n]→L[ℝ] ℂ) :=
    ⟨fun x => iteratedFDeriv ℝ n (fun y => J (y, p)) x,
      (partialJet_smooth hJ n).continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩
  let D (n : ℕ) (p : P) := BoundedContinuousFunction.mkOfCompact (D₀ n p)
  have hDc (n : ℕ) : Continuous (D n) := by
    apply (ContinuousMap.isometryEquivBoundedOfCompact _ _).continuous.comp
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (partialJet_smooth hJ n).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have hDj (n : ℕ) (p : P) (hp : p ∈ A) : testJet K n (S p) = D n p := by
    ext1 x
    rw [testJet_apply]
    change iteratedFDeriv ℝ n (S p : Euclidean d → ℂ) x =
      iteratedFDeriv ℝ n (fun y => J (y, p)) x
    rw [funext (hS p hp)]
  have hcont : ContinuousOn S A := by
    intro p hp
    apply tendsto_supported_of_jets
    intro n
    rw [hDj n p hp]
    exact ((hDc n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin (s := A) (a := p)] with q hq; exact (hDj n q hq).symm)
  have hDjR (n : ℕ) : testJet K n R₀ = ∫ p, D n p ∂μ := by
    ext1 x
    let ev := BoundedContinuousFunction.evalCLM ℝ x (β := Euclidean d [×n]→L[ℝ] ℂ)
    change testJet K n R₀ x = ev (∫ p, D n p ∂μ)
    have hI : Integrable (D n) μ := integrable_of_continuous_on_compact hA hμ (hDc n).continuousOn
    have hEv := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (μ := μ) ev (φ := D n) hI
    rw [← hEv, testJet_apply]
    have he : (R₀ : Euclidean d → ℂ) = fun y => ∫ p, J (y, p) ∂μ :=
      funext fun y => (hR y).trans (integral_congr_ae (hμ.mono fun p hp => hU p hp y))
    rw [he, iteratedFDeriv_compactIntegral hA hμ hJ]
    rfl
  let points (j : ℕ) := SimpleFunc.approxOn id measurable_id A p₀ hp₀ j
  have hmem (j : ℕ) (p : P) : points j p ∈ A := SimpleFunc.approxOn_mem _ _ _ _
  have hpoint (p : P) (hp : p ∈ A) : Tendsto (fun j => points j p) atTop (𝓝 p) :=
    SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure hp)
  let sums (j : ℕ) : SupportedTests K :=
    ∑ p ∈ (points j).range, μ.real ((points j) ⁻¹' {p}) • S p
  have hmemRange (j : ℕ) {p : P} (hp : p ∈ (points j).range) : p ∈ A :=
    (SimpleFunc.forall_mem_range.mpr (hmem j)) p hp
  have hsum (j : ℕ) (n : ℕ) : testJet K n (sums j) = ∫ p, D n (points j p) ∂μ := by
    rw [integral_comp_simple μ (points j) (D n)]
    dsimp only [sums]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [map_smul, hDj n p (hmemRange j hp)]
  have hsumlim : Tendsto sums atTop (𝓝 R₀) := by
    apply tendsto_supported_of_jets
    intro n
    simp_rw [hsum, hDjR]
    obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn (hDc n).continuousOn
    exact tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
      (Eventually.of_forall fun j => ((points j).map (D n)).aestronglyMeasurable)
      (Eventually.of_forall fun j => Eventually.of_forall fun p => hC _ (hmem j p))
      (integrable_const C) (hμ.mono fun p hp => (hDc n).continuousAt.tendsto.comp (hpoint p hp))
  have hLcont : ContinuousOn (fun p => L₀ (S p)) A := L₀.continuous.comp_continuousOn hcont
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hLcont
  have hInt := integrable_of_continuous_on_compact hA hμ hLcont
  have hEq := hμ.mono fun p hp => hL p hp
  refine ⟨hInt.congr hEq, ?_⟩
  rw [← integral_congr_ae hEq]
  change (∫ p, L₀ (S p) ∂μ) = L₀ R₀
  have hlimit := tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
    (μ := μ) (l := atTop) (F := fun j p => L₀ (S (points j p)))
    (f := fun p => L₀ (S p))
    (Eventually.of_forall fun j => ((points j).map (fun p => L₀ (S p))).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun p => hC _ (hmem j p))
    (integrable_const C)
    (hμ.mono fun p hp => (hLcont p hp).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hpoint p hp, Eventually.of_forall fun j => hmem j p⟩))
  refine tendsto_nhds_unique hlimit ((L₀.continuous.continuousAt.tendsto.comp hsumlim).congr fun j => ?_)
  change L₀ (sums j) = ∫ p, (fun q => L₀ (S q)) (points j p) ∂μ
  rw [integral_comp_simple μ (points j) (fun q => L₀ (S q))]
  dsimp only [sums]
  simp only [map_sum, map_smul]

end TestIntegration

open private approximation approximation_smooth approximation_support support_in_ball
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingTestLimits
open private integral_scale_pair integrableOn_const_scaleMeasure exists_positive_scale_extension
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
open private centeredDilate_support from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CancellativeKernel

private def waveletCoefficient (ψ : Kernel d) (f : Test d) (p : ScaleSpace d) : ℂ :=
  approximation ψ f (p.2, p.1)

private theorem waveletCoefficient_smooth {ψ : Kernel d} (hψ : IsNormalizedKernel ψ)
    (f : Test d) : ContDiff ℝ ∞ (waveletCoefficient ψ f) :=
  (approximation_smooth ψ (Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ) f).comp
    (contDiff_snd.prodMk contDiff_fst)

private theorem waveletCoefficient_eq {ψ : Kernel d} (f : Test d) {t : ℝ} (ht : 0 < t)
    (x : Euclidean d) : waveletCoefficient ψ f (t, x) = convolution (scale ψ t) f x :=
  (integral_scale_pair ψ ht fun y => f (x - y)).symm

private theorem waveletCoefficient_energy {ψ : Kernel d} (hd : 0 < d)
    (hψ : IsNormalizedKernel ψ) (f : Test d) :
    Integrable (fun p => ‖waveletCoefficient ψ f p‖ ^ 2) (scaleSpaceMeasure d) ∧
      (∫ p, ‖waveletCoefficient ψ f p‖ ^ 2 ∂scaleSpaceMeasure d) = ‖testToL2 f‖ ^ 2 := by
  have hsection (t : ℝ) (ht : 0 < t) :
      ((convolutionL2 ψ t (testToL2 f) : L2 d) : Euclidean d → ℂ)
        =ᵐ[volume] fun x => waveletCoefficient ψ f (t, x) := by
    refine (convolution_memL2 d ψ t ht (testToL2 f)).2.trans ?_
    have he : convolution (scale ψ t) (testToL2 f : Euclidean d → ℂ) =
        convolution (scale ψ t) (f : Euclidean d → ℂ) :=
      convolution_congr (ContinuousLinearMap.mul ℂ ℂ) (EventuallyEq.rfl) (testToL2_coeFn f)
    rw [he]
    exact Eventually.of_forall fun x => (waveletCoefficient_eq f ht x).symm
  have hsecI : ∀ᵐ t ∂scaleMeasure,
      Integrable (fun x : Euclidean d => ‖waveletCoefficient ψ f (t, x)‖ ^ 2) volume := by
    filter_upwards [ae_scale_pos] with t ht
    let u := convolutionL2 ψ t (testToL2 f)
    have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    exact hu.congr ((hsection t ht).mono fun _ h => congrArg (fun c : ℂ => ‖c‖ ^ 2) h)
  have he : (fun t => ∫ x : Euclidean d, ‖waveletCoefficient ψ f (t, x)‖ ^ 2)
      =ᵐ[scaleMeasure] fun t => ‖convolutionL2 ψ t (testToL2 f)‖ ^ 2 := by
    filter_upwards [ae_scale_pos] with t ht
    rw [L2_norm_sq]
    exact integral_congr_ae ((hsection t ht).mono fun _ h => congrArg (fun c : ℂ => ‖c‖ ^ 2) h.symm)
  obtain ⟨hsq, hsqEq⟩ := square_identity_L2 d hd ψ hψ (testToL2 f)
  have hm : Measurable (fun p : ScaleSpace d => ‖waveletCoefficient ψ f p‖ ^ 2) :=
    ((waveletCoefficient_smooth hψ f).continuous.measurable.norm).pow_const 2
  have hi : Integrable (fun p : ScaleSpace d => ‖waveletCoefficient ψ f p‖ ^ 2)
      (scaleMeasure.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hsecI, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq.congr he.symm
  refine ⟨hi, ?_⟩
  change (∫ p : ScaleSpace d, ‖waveletCoefficient ψ f p‖ ^ 2 ∂scaleMeasure.prod volume) = _
  rw [integral_prod _ hi, integral_congr_ae he, hsqEq]

private def waveletAtom {ψ : Kernel d} (hψ : IsNormalizedKernel ψ) (p : ScaleSpace d) : Test d :=
  centeredDilate ψ (Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ) p.1 p.2

private def weightedWavelet {ψ : Kernel d} (hψ : IsNormalizedKernel ψ)
    (f : Test d) (p : ScaleSpace d) : Test d :=
  waveletCoefficient ψ f p • waveletAtom hψ p

private theorem wavelet_reconstruction_weak {ψ : Kernel d} (hψ : IsNormalizedKernel ψ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (f r : Test d)
    (hr : ∀ x, r x = ∫ t in Ioc a b, convolution (scale ψ t)
      (convolution (scale ψ t) f) x ∂scaleMeasure) :
    ∃ μ : Measure (ScaleSpace d), IsFiniteMeasure μ ∧ μ ≤ scaleSpaceMeasure d ∧
      ∀ L : Test d →L[ℝ] ℂ, Integrable (fun p => L (weightedWavelet hψ f p)) μ ∧
        (∫ p, L (weightedWavelet hψ f p) ∂μ) = L r := by
  obtain ⟨S, hS, hf⟩ := support_in_ball f.hasCompactSupport
  let B := Metric.closedBall (0 : Euclidean d) (S + b)
  let A := Icc a b ×ˢ B
  let μt := scaleMeasure.restrict (Ioc a b)
  let μx : Measure (Euclidean d) := volume.restrict B
  let μ := μt.prod μx
  let K : TopologicalSpace.Compacts (Euclidean d) :=
    ⟨Metric.closedBall 0 (S + 2 * b), isCompact_closedBall _ _⟩
  have hb : 0 < b := ha.trans hab
  let : IsFiniteMeasure μt :=
    (integrable_const_iff_isFiniteMeasure (μ := μt) one_ne_zero).mp
      (integrableOn_const_scaleMeasure ha hab 1)
  let : IsFiniteMeasure μx :=
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall (0 : Euclidean d) (S + b)).measure_lt_top.ne)
  have hμt : ∀ᵐ t ∂μt, t ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hμx : ∀ᵐ x ∂μx, x ∈ B := ae_restrict_mem Metric.isClosed_closedBall.measurableSet
  have hμ : ∀ᵐ p ∂μ, p ∈ A :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mpr
      (hμt.mono fun _ ht => hμx.mono fun _ hx => ⟨ht, hx⟩)
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hAn : A.Nonempty :=
    ⟨(a, 0), left_mem_Icc.mpr hab.le, Metric.mem_closedBall_self (by positivity)⟩
  refine ⟨μ, inferInstance, Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self, ?_⟩
  have hUK (p : ScaleSpace d) (hp : p ∈ A) :
      tsupport (weightedWavelet hψ f p : Euclidean d → ℂ) ⊆ K := by
    have ht : 0 < p.1 := ha.trans_le hp.1.1
    refine (tsupport_smul_subset_right (fun _ => waveletCoefficient ψ f p) _).trans
      ((centeredDilate_support ψ hψ ht p.2).trans ?_)
    intro x hx
    have hy : ‖p.2‖ ≤ S + b := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hx' : ‖x - p.2‖ ≤ p.1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    change x ∈ Metric.closedBall (0 : Euclidean d) (S + 2 * b)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le (x - p.2) p.2).trans' (by rw [sub_add_cancel]) |>.trans
      (by linarith [hp.1.2] : ‖x - p.2‖ + ‖p.2‖ ≤ S + 2 * b)
  obtain ⟨ρ, hρ, hρp, hρeq⟩ := exists_positive_scale_extension ha
  let J (q : Euclidean d × ScaleSpace d) :=
    waveletCoefficient ψ f q.2 * scale ψ (ρ q.2.1) (q.1 - q.2.2)
  have hJ : ContDiff ℝ ∞ J := by
    have hρ' : ContDiff ℝ ∞ (fun q : Euclidean d × ScaleSpace d => ρ q.2.1) :=
      hρ.comp (contDiff_fst.comp contDiff_snd)
    apply ((waveletCoefficient_smooth hψ f).comp contDiff_snd).mul
    unfold scale
    exact ((hρ'.pow d).inv (fun q => pow_ne_zero _ (hρp q.2.1).ne')).smul
      (ψ.smooth'.comp ((hρ'.inv (fun q => (hρp q.2.1).ne')).smul
        (contDiff_fst.sub (contDiff_snd.comp contDiff_snd))))
  have hU (p : ScaleSpace d) (hp : p ∈ A) (x : Euclidean d) :
      weightedWavelet hψ f p x = J (x, p) := by
    simp [J, weightedWavelet, waveletAtom, hρeq _ hp.1.1,
      centeredDilate_apply _ _ (ha.trans_le hp.1.1).ne', smul_eq_mul]
  have hR (x : Euclidean d) : r x = ∫ p, weightedWavelet hψ f p x ∂μ := by
    have hi : Integrable (fun p => weightedWavelet hψ f p x) μ :=
      (integrable_of_continuous_on_compact hA hμ
        (hJ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).congr
        (hμ.mono fun p hp => (hU p hp x).symm)
    rw [hr, integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hμt] with t ht
    have ht₀ : 0 < t := ha.trans_le ht.1
    have hzero (y : Euclidean d) (hy : y ∉ B) : waveletCoefficient ψ f (t, y) = 0 := by
      change approximation ψ f (y, t) = 0
      apply image_eq_zero_of_notMem_tsupport (f := fun y => approximation ψ f (y, t))
      intro hm
      have hh := approximation_support ψ f hψ.support hf t hm
      exact hy (by
        apply Metric.closedBall_subset_closedBall _ hh
        rw [Real.norm_of_nonneg ht₀.le, mul_one]
        linarith [ht.2])
    have he (y : Euclidean d) : weightedWavelet hψ f (t, y) x =
        scale ψ t (x - y) * waveletCoefficient ψ f (t, y) := by
      simp [weightedWavelet, waveletAtom, centeredDilate_apply _ _ ht₀.ne', smul_eq_mul, mul_comm]
    change convolution (scale ψ t) (convolution (scale ψ t) f) x =
      ∫ y in B, weightedWavelet hψ f (t, y) x
    simp_rw [he]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hzero y hy, mul_zero])]
    simp_rw [waveletCoefficient_eq f ht₀]
    exact convolution_mul_swap
  exact test_integral_compact hA hAn hμ hJ hU hUK hR

private def formLeftCLM (T : TestForm d) (g : Test d) : Test d →L[ℂ] ℂ where
  toFun f := T f g
  map_add' f₁ f₂ := T.add_left f₁ f₂ g
  map_smul' c f := T.smul_left c f g
  cont := T.continuous_left g

private def formRightRealCLM (T : TestForm d) (f : Test d) : Test d →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap ∘L (formLeftCLM T.adjoint f).restrictScalars ℝ

private theorem formRightRealCLM_apply (T : TestForm d) (f g : Test d) :
    formRightRealCLM T f g = T f g := by
  change star (star (T f g)) = T f g
  exact star_star _

private def schurConstant (d : ℕ) (α η : ℝ) (C : ℝ≥0) : ℝ :=
  (C : ℝ) * ((2 / η) * ∫ z, spatialProfile d α z)

private theorem schurConstant_nonneg {α η : ℝ} (hη : 0 < η) (C : ℝ≥0) :
    0 ≤ schurConstant d α η C := by
  unfold schurConstant
  apply mul_nonneg C.coe_nonneg (mul_nonneg (by positivity) _)
  apply integral_nonneg
  intro z
  unfold spatialProfile
  positivity

private theorem kernel_row_on_window {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (C : ℝ≥0)
    {μ : Measure (ScaleSpace d)} (hμ : μ ≤ scaleSpaceMeasure d)
    (p : ScaleSpace d) (hp : 0 < p.1) :
    Integrable (fun q => (C : ℝ) * scaleSpaceMajorant α η p q) μ ∧
      (∫ q, (C : ℝ) * scaleSpaceMajorant α η p q ∂μ) ≤ schurConstant d α η C := by
  obtain ⟨hi, he⟩ := scaleSpaceMajorant_integral hα hη p hp
  have hI := hi.const_mul (C : ℝ)
  refine ⟨hI.mono_measure hμ, (integral_mono_measure hμ (Eventually.of_forall fun q =>
    mul_nonneg C.coe_nonneg (scaleSpaceMajorant_nonneg α η p q)) hI).trans_eq ?_⟩
  rw [integral_const_mul, he, schurConstant]

/-- On positive finite windows the test form is the scale-space kernel
pairing of the two windowed coefficient functions. -/
private theorem window_form_bound (T : StandardKernelForm d)
    {ψ : Kernel d} (hψ : IsNormalizedKernel ψ)
    {η : ℝ} (hη : 0 < η) (C : ℝ≥0)
    (hk : ∀ p q : ScaleSpace d, 0 < p.1 → 0 < q.1 →
      ‖T (waveletAtom hψ p) (waveletAtom hψ q)‖ ≤
        (C : ℝ) * scaleSpaceMajorant T.α η p q)
    (f g rf rg : Test d)
    {a b c e : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hce : c < e)
    (hf : ∀ x, rf x = ∫ t in Ioc a b, convolution (scale ψ t)
      (convolution (scale ψ t) f) x ∂scaleMeasure)
    (hg : ∀ x, rg x = ∫ t in Ioc c e, convolution (scale ψ t)
      (convolution (scale ψ t) g) x ∂scaleMeasure) :
    ‖T rf rg‖ ≤ schurConstant d T.α η C * ‖testToL2 f‖ * ‖testToL2 g‖ := by
  obtain ⟨μ, hμfin, hμ, hRecF⟩ := wavelet_reconstruction_weak hψ ha hab f rf hf
  obtain ⟨ν, hνfin, hν, hRecG⟩ := wavelet_reconstruction_weak hψ hc hce g rg hg
  let W (z : ScaleSpace d × ScaleSpace d) := (C : ℝ) * scaleSpaceMajorant T.α η z.1 z.2
  let F (p : ScaleSpace d) := ‖waveletCoefficient ψ f p‖
  let G (q : ScaleSpace d) := ‖waveletCoefficient ψ g q‖
  have hW : Measurable W := (scaleSpaceMajorant_measurable T.α η).const_mul _
  have hW₀ (z) : 0 ≤ W z := mul_nonneg C.coe_nonneg (scaleSpaceMajorant_nonneg _ _ _ _)
  have hμp : ∀ᵐ p ∂μ, 0 < p.1 := ae_mono hμ ae_scaleSpace_pos
  have hνp : ∀ᵐ q ∂ν, 0 < q.1 := ae_mono hν ae_scaleSpace_pos
  have hrow : ∀ᵐ p ∂μ, Integrable (fun q => W (p, q)) ν ∧
      (∫ q, W (p, q) ∂ν) ≤ schurConstant d T.α η C :=
    hμp.mono fun p hp => kernel_row_on_window T.alpha_pos hη C hν p hp
  have hcol : ∀ᵐ q ∂ν, Integrable (fun p => W (p, q)) μ ∧
      (∫ p, W (p, q) ∂μ) ≤ schurConstant d T.α η C := by
    filter_upwards [hνp] with q hq
    have he : (fun p => W (p, q)) = fun p => (C : ℝ) * scaleSpaceMajorant T.α η q p :=
      funext fun p => congrArg ((C : ℝ) * ·) (scaleSpaceMajorant_swap _ _ p q)
    rw [he]
    exact kernel_row_on_window T.alpha_pos hη C hμ q hq
  have hF₀ p : 0 ≤ F p := norm_nonneg _
  have hG₀ q : 0 ≤ G q := norm_nonneg _
  obtain ⟨hF₂, hFint⟩ := waveletCoefficient_energy T.dimension_pos hψ f
  obtain ⟨hG₂, hGint⟩ := waveletCoefficient_energy T.dimension_pos hψ g
  let M (z : ScaleSpace d × ScaleSpace d) := W z * F z.1 * G z.2
  obtain ⟨hM, hMb⟩ := schur_bilinear hW hW₀ (schurConstant_nonneg hη C) hrow hcol
    (waveletCoefficient_smooth hψ f).continuous.measurable.norm
    (waveletCoefficient_smooth hψ g).continuous.measurable.norm
    hF₀ hG₀ (hF₂.mono_measure hμ) (hG₂.mono_measure hν)
  have hinner : ∀ᵐ q ∂ν, ‖T rf (weightedWavelet hψ g q)‖ ≤ ∫ p, M (p, q) ∂μ := by
    filter_upwards [hνp, hM.prod_left_ae] with q hq hqI
    have he := (hRecF ((formLeftCLM T.toTestForm (weightedWavelet hψ g q)).restrictScalars ℝ)).2
    change (∫ p, T (weightedWavelet hψ f p) (weightedWavelet hψ g q) ∂μ) =
      T rf (weightedWavelet hψ g q) at he
    rw [← he]
    apply norm_integral_le_of_norm_le hqI
    filter_upwards [hμp] with p hp
    change ‖T.toTestForm (waveletCoefficient ψ f p • waveletAtom hψ p)
      (waveletCoefficient ψ g q • waveletAtom hψ q)‖ ≤ M (p, q)
    rw [T.toTestForm.smul_left, T.toTestForm.smul_right, norm_mul, norm_mul, norm_star]
    have hk' := hk p q hp hq
    dsimp only [M, F, G, W, Prod.fst, Prod.snd]
    calc
      _ = ‖T (waveletAtom hψ p) (waveletAtom hψ q)‖ *
          ‖waveletCoefficient ψ f p‖ * ‖waveletCoefficient ψ g q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)) (norm_nonneg _)
  have houter := (hRecG (formRightRealCLM T.toTestForm rf)).2
  simp only [formRightRealCLM_apply] at houter
  change (∫ q, T rf (weightedWavelet hψ g q) ∂ν) = T rf rg at houter
  rw [← houter]
  refine (norm_integral_le_of_norm_le hM.integral_prod_right hinner).trans ?_
  rw [← integral_prod_symm M hM]
  refine hMb.trans ?_
  have hFs : Real.sqrt (∫ p, F p ^ 2 ∂μ) ≤ ‖testToL2 f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (testToL2 f)), ← hFint]
    exact Real.sqrt_le_sqrt
      (integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _) hF₂)
  have hGs : Real.sqrt (∫ q, G q ^ 2 ∂ν) ≤ ‖testToL2 g‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (testToL2 g)), ← hGint]
    exact Real.sqrt_le_sqrt
      (integral_mono_measure hν (Eventually.of_forall fun _ => sq_nonneg _) hG₂)
  have hD₀ : 0 ≤ schurConstant d T.α η C := schurConstant_nonneg hη C
  exact mul_le_mul (mul_le_mul_of_nonneg_left hFs hD₀) hGs (Real.sqrt_nonneg _)
    (mul_nonneg hD₀ (norm_nonneg _))

private theorem norm_bound_of_window_limits {H : ℝ → ℝ → ℂ} {J : ℝ → ℂ}
    {z : ℂ} {C : ℝ} (h : ∀ a b : ℝ, 0 < a → a < b → ‖H a b‖ ≤ C)
    (hJ : ∀ b : ℝ, 0 < b → Tendsto (fun a => H a b) (𝓝[>] 0) (𝓝 (J b)))
    (hz : Tendsto J atTop (𝓝 z)) : ‖z‖ ≤ C := by
  apply le_of_tendsto hz.norm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  apply le_of_tendsto (hJ b hb).norm
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds hb)] with a ha hab
  exact h a b ha hab

theorem cancellativeL2Bound : Specs.FourierAN06.Testing.cancellativeL2BoundType := by
  intro d T hWB hcancel hcancelAdj ψ Φ hpair
  let η := T.α / 2
  have hη : 0 < η := half_pos T.alpha_pos
  have hηα : η < T.α := half_lt_self T.alpha_pos
  have hη1 : η < 1 := hηα.trans_le T.alpha_le_one
  obtain ⟨C, hC⟩ := cancellativeKernelEstimate T hWB hcancel hcancelAdj ψ hpair.normalized η hη hηα hη1
  have hk (p q : ScaleSpace d) (hp : 0 < p.1) (hq : 0 < q.1) :
      ‖T (waveletAtom hpair.normalized p) (waveletAtom hpair.normalized q)‖ ≤
        (C : ℝ) * scaleSpaceMajorant T.α η p q := by
    rw [scaleSpaceMajorant_swap _ _ p q, scaleSpaceMajorant_of_pos _ _ hq hp]
    simpa only [waveletAtom, centeredDilate, scaleRatio, spatialMajorant, mul_assoc] using hC q.1 p.1 hq hp q.2 p.2
  let D := schurConstant d T.α η C
  refine ⟨⟨D, schurConstant_nonneg hη C⟩, ?_⟩
  obtain ⟨P, _, hWin, _, hLim⟩ := reproduce_test_limits d hpair
  let R := fun a b (f : Test d) => P a f - P b f
  intro f g
  change ‖T f g‖ ≤ D * ‖testToL2 f‖ * ‖testToL2 g‖
  have hfinite (a b c e : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hce : c < e) :
      ‖T (R a b f) (R c e g)‖ ≤ D * ‖testToL2 f‖ * ‖testToL2 g‖ :=
    window_form_bound T hpair.normalized hη C hk f g (R a b f) (R c e g) ha hab hc hce
      (fun x => (hWin a b ha hab f x).2) (fun x => (hWin c e hc hce g x).2)
  have hg (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      ‖T (R a b f) g‖ ≤ D * ‖testToL2 f‖ * ‖testToL2 g‖ := by
    obtain ⟨hsmall, _, hlarge⟩ := hLim T hWB (R a b f) g
    exact norm_bound_of_window_limits (fun c e => hfinite a b c e ha hab)
      (fun e he => (hsmall e he).2) hlarge
  obtain ⟨hsmall, hlarge, _⟩ := hLim T hWB f g
  exact norm_bound_of_window_limits hg (fun b hb => (hsmall b hb).1) hlarge

theorem cancellativeL2Extension : Specs.FourierAN06.Testing.cancellativeL2ExtensionType := by
  intro d T hWB hcancel hcancelAdj
  obtain ⟨ψ, Φ, hpair⟩ := exists_reproducing_pair d T.dimension_pos
  obtain ⟨C, hC⟩ := cancellativeL2Bound T hWB hcancel hcancelAdj hpair
  exact existsUnique_L2_extension_of_testBound T.toTestForm hC

end FourierAN06.Testing
