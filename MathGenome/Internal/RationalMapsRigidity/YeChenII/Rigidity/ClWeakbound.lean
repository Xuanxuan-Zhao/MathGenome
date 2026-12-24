import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWeakbound
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ContDiff InnerProductSpace

noncomputable section

namespace YeChenII.ClWeakbound

open DiskSpec QcSpec WeakTestSpec

open private testLinear dense_testLinear ae_testL2 derivTest derivTest_coe
  conjL2 ae_conjL2 inner_conjL2 locIntegrable_L2 from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest

private instance : IsLocallyFiniteMeasure planeArea :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))

private def dbarTest {U : Opens ℂ} : PlaneTest U ℂ →ₗ[ℂ] PlaneTest U ℂ :=
  (2 : ℂ)⁻¹ • ((derivTest (𝕜 := ℂ) (U := U) 1).toLinearMap +
    Complex.I • (derivTest (𝕜 := ℂ) (U := U) Complex.I).toLinearMap)

private theorem dbarTest_coe {U : Opens ℂ} (φ : PlaneTest U ℂ) :
    ⇑(dbarTest φ) = planeDbar φ := by
  funext z
  simp only [dbarTest, LinearMap.smul_apply, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe,
    FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, derivTest_coe, planeDbar, wirtingerBar,
    smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

private def distribution (U : Opens ℂ) (V : ℂ → ℂ) : PlaneTest U ℂ →ₗ[ℂ] ℂ :=
  -((TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    (planeArea.restrict U) V).toLinearMap.comp dbarTest)

private theorem distribution_apply {U : Opens ℂ} {V : ℂ → ℂ}
    (hV : LocallyIntegrableOn V U planeArea) (φ : PlaneTest U ℂ) :
    distribution U V φ = -planeTestPairing U V (planeDbar φ) := by
  change -TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    (planeArea.restrict U) V (dbarTest φ) = _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral (hV.mono_measure Measure.restrict_le_self)]
  simp only [planeTestPairing, dbarTest_coe]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => mul_comm _ _)

section FiniteMeasure

variable {μ : Measure ℂ} [IsFiniteMeasure μ]

private def toL1 (f : Lp ℂ 2 μ) : Lp ℂ 1 μ :=
  ((Lp.memLp f).mono_exponent (by norm_num)).toLp f

private theorem ae_toL1 (f : Lp ℂ 2 μ) : toL1 f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private def toL1Linear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 1 μ where
  toFun := toL1
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_toL1 (f + g), ae_toL1 f, ae_toL1 g,
      Lp.coeFn_add f g, Lp.coeFn_add (toL1 f) (toL1 g)] with z ha hf hg h₂ h₁
    rw [ha, h₂, h₁, Pi.add_apply, Pi.add_apply, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [ae_toL1 (c • f), ae_toL1 f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (toL1 f)] with z ha hf h₂ h₁
    rw [RingHom.id_apply, ha, h₂, h₁, Pi.smul_apply, Pi.smul_apply, hf]

private theorem ae_toL1Linear (f : Lp ℂ 2 μ) : toL1Linear f =ᵐ[μ] f :=
  ae_toL1 f

private def inclusionConstant (μ : Measure ℂ) : ℝ :=
  ((μ univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal

private theorem norm_toL1Linear_le (f : Lp ℂ 2 μ) :
    ‖toL1Linear f‖ ≤ inclusionConstant μ * ‖f‖ := by
  have hp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by norm_num
  have hfin : (μ univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg hp (measure_ne_top μ univ) |>.ne
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_toL1Linear f), Lp.norm_def, inclusionConstant,
    mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (Lp.aestronglyMeasurable f))

private theorem norm_toL1Linear (f : Lp ℂ 2 μ) :
    ‖toL1Linear f‖ = ∫ z, ‖f z‖ ∂μ := by
  rw [L1.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  congr 1
  exact lintegral_congr_ae ((ae_toL1Linear f).fun_comp enorm)

private theorem ae_norm_le_of_inner_bound (w : Lp ℂ 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : Lp ℂ 2 μ, ‖⟪w, t⟫_ℂ‖ ≤ B * ‖toL1Linear t‖) :
    ∀ᵐ z ∂μ, ‖w z‖ ≤ B := by
  classical
  -- The restriction of the Riesz representative to the superlevel set is an L² test.
  let s : Set ℂ := {z | B < ‖w z‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable w).norm.measurable
  let f : ℂ → ℂ := s.indicator w
  have hf : MemLp f 2 μ := (Lp.memLp w).indicator hs.nullMeasurableSet
  let t := hf.toLp f
  have ht : t =ᵐ[μ] f := MemLp.coeFn_toLp hf
  let q : ℂ → ℝ := fun z => ‖f z‖ ^ 2
  have hq : Integrable q μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hn : Integrable (fun z => ‖f z‖) μ :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))).norm
  have hinner : ⟪w, t⟫_ℂ = ((∫ z, q z ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    rw [hz]
    by_cases hz' : z ∈ s
    · simp only [q, f, indicator_of_mem hz', RCLike.inner_apply']
      rw [Complex.ofReal_pow, Complex.conj_mul']
    · simp [q, f, hz']
  have hnorm : ‖toL1Linear t‖ = ∫ z, ‖f z‖ ∂μ := by
    rw [norm_toL1Linear]
    exact integral_congr_ae (ht.fun_comp norm)
  have hle := h t
  rw [hinner, hnorm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun z => sq_nonneg ‖f z‖)] at hle
  have hpos (z : ℂ) : 0 ≤ q z - B * ‖f z‖ := by
    by_cases hz : z ∈ s
    · have hz' : B < ‖w z‖ := hz
      simpa [q, f, hz, sq, sub_nonneg] using
        (mul_le_mul_of_nonneg_right hz'.le (norm_nonneg (w z)))
    · simp [q, f, hz]
  have hzero : ∫ z, (q z - B * ‖f z‖) ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg hpos)
    rw [integral_sub hq (hn.const_mul B), integral_const_mul]
    exact sub_nonpos.mpr hle
  have hae := (integral_eq_zero_iff_of_nonneg hpos (hq.sub (hn.const_mul B))).mp hzero
  filter_upwards [hae] with z hz
  by_contra! hb
  have hz' : z ∈ s := hb
  change q z - B * ‖f z‖ = 0 at hz
  have hstrict := mul_lt_mul_of_pos_right hb (hB.trans_lt hb)
  simp [q, f, hz', sq] at hz
  linarith only [hz, hstrict]

end FiniteMeasure

theorem weakDbar_of_test_bound : ClWeakboundSpec.weakDbar_of_test_bound := by
  intro a r V B hV hB htest
  -- The entire disk has finite area, so a single L² representation suffices.
  let U : Opens ℂ := ⟨disk a r, Metric.isOpen_ball⟩
  let μ := planeArea.restrict U
  let : IsFiniteMeasure μ := ⟨by
    change planeArea.restrict (disk a r) univ < (∞ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hVloc : LocallyIntegrableOn V U planeArea := hV.locallyIntegrableOn U.isOpen.measurableSet
  let e : PlaneTest U ℂ →ₗ[ℂ] PlaneL2 ℂ U := testLinear U
  let F := distribution U V
  have hd : DenseRange e := dense_testLinear U
  have hsharp (φ : PlaneTest U ℂ) : ‖F φ‖ ≤ B * ‖toL1Linear (e φ)‖ := by
    have he : e φ =ᵐ[μ] φ := ae_testL2 φ
    rw [show F φ = _ from distribution_apply hVloc φ, norm_neg, norm_toL1Linear,
      show (∫ z, ‖e φ z‖ ∂μ) = ∫ z, ‖φ z‖ ∂μ from
        integral_congr_ae (he.fun_comp norm)]
    exact htest φ
  have hbounded (φ : PlaneTest U ℂ) : ‖F φ‖ ≤ B * inclusionConstant μ * ‖e φ‖ := by
    rw [mul_assoc]
    exact (hsharp φ).trans (mul_le_mul_of_nonneg_left (norm_toL1Linear_le (e φ)) hB)
  let L := F.extendOfNorm e
  have hL (φ : PlaneTest U ℂ) : L (e φ) = F φ :=
    LinearMap.extendOfNorm_eq hd ⟨_, hbounded⟩ φ
  let J : PlaneL2 ℂ U →L[ℂ] Lp ℂ 1 μ :=
    (toL1Linear (μ := μ)).mkContinuous (inclusionConstant μ) norm_toL1Linear_le
  have hLsharp (t : PlaneL2 ℂ U) : ‖L t‖ ≤ B * ‖toL1Linear t‖ := by
    change ‖L t‖ ≤ B * ‖J t‖
    refine hd.induction_on (p := fun x => ‖L x‖ ≤ B * ‖J x‖) t ?_ ?_
    · exact isClosed_le L.continuous.norm (continuous_const.mul J.continuous.norm)
    · intro φ
      exact (hL φ).symm ▸ hsharp φ
  let w := (InnerProductSpace.toDual ℂ (PlaneL2 ℂ U)).symm L
  have hw (t : PlaneL2 ℂ U) : ⟪w, t⟫_ℂ = L t := InnerProductSpace.toDual_symm_apply
  let g := conjL2 w
  refine ⟨g, ⟨U.isOpen, hVloc, locIntegrable_L2 g, ?_⟩, ?_⟩
  · intro φ hφ
    let ψ : PlaneTest U ℂ := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have he : e ψ =ᵐ[μ] φ := ae_testL2 ψ
    calc
      planeTestPairing U g φ = planeTestPairing U g (e ψ) :=
        integral_congr_ae (EventuallyEq.rfl.mul he.symm)
      _ = ⟪w, e ψ⟫_ℂ := by
        rw [← inner_conjL2]
        simp [g]
      _ = L (e ψ) := hw _
      _ = F ψ := hL ψ
      _ = -planeTestPairing U V (planeDbar φ) := distribution_apply hVloc ψ
  · have hbw : ∀ᵐ z ∂μ, ‖w z‖ ≤ B :=
      ae_norm_le_of_inner_bound w hB (fun t => by rw [hw]; exact hLsharp t)
    filter_upwards [hbw, ae_conjL2 w] with z hb hz
    rw [show g z = star (w z) from hz, norm_star]
    exact hb

end YeChenII.ClWeakbound
