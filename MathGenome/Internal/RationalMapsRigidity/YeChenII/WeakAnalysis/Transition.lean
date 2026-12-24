import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Transition
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weyl
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec CoefficientSpec QcSpec QcweakSpec TransitionSpec

open private coordinate_change pair_restrict tendsto_compact_l1 tendsto_test_integral
  locallyIntegrable_of_l2 from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private sphere_uniform_limit_chart sphere_chart_domain_open sphereCoefficientIn_eq
  norm_coefficientPhase_le
  sphereCoefficientIn_measurable sphere_chart_quasiMeasurePreserving sphereMapIn_continuousOn
  w12_mono eLpNorm_tendsto_of_uniformOn locallyL2_of_continuousOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass
open private smooth_in_charts smooth_beltrami_bound positive_smooth_jacobian measurable_coefficient_extension
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
open private homeChart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem memLp_wirtinger {μ : Measure ℂ} {x y : ℂ → ℂ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (s : ℂ) :
    MemLp (fun z => (x z + s * y z) / 2) 2 μ := by
  simpa only [div_eq_mul_inv, Pi.add_apply] using (hx.add (hy.const_mul s)).mul_const ((2 : ℂ)⁻¹)

private theorem memLp_dz {μ : Measure ℂ} {x y : ℂ → ℂ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    MemLp (fun z => QcSpec.wirtingerZ (x z) (y z)) 2 μ := by
  simpa [QcSpec.wirtingerZ, sub_eq_add_neg] using memLp_wirtinger hx hy (-Complex.I)

private theorem memLp_dbar {μ : Measure ℂ} {x y : ℂ → ℂ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    MemLp (fun z => QcSpec.wirtingerBar (x z) (y z)) 2 μ :=
  memLp_wirtinger hx hy Complex.I

private theorem energy_eq_norm_squared {μ : Measure ℂ} {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) ∂μ) = eLpNorm g 2 μ ^ 2 := by
  have he : (fun z => ENNReal.ofReal (‖g z‖ ^ 2)) = fun z => ‖g z‖ₑ ^ (2 : ℝ) := by
    funext z
    rw [show (2 : ℝ) = (2 : ℕ) from rfl, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) hg]
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : 0 < (2 : ℝ))]
  exact ENNReal.rpow_natCast _ 2

/-- The area factor cancels one power of the inverse Jacobian. -/
private theorem jacobian_error {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    {a b u v : ℂ} (hb : ‖b‖ ≤ k)
    (hJ : 0 < ‖a‖ ^ 2 - ‖b * a‖ ^ 2) :
    (‖a‖ ^ 2 - ‖b * a‖ ^ 2) *
      ‖(u * (v - b) * a) / ((‖a‖ ^ 2 - ‖b * a‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
        (1 - k ^ 2)⁻¹ * (‖u‖ ^ 2 * ‖v - b‖ ^ 2) := by
  let J := ‖a‖ ^ 2 - ‖b * a‖ ^ 2
  have hJ' : 0 < J := hJ
  change J * ‖(u * (v - b) * a) / (J : ℂ)‖ ^ 2 ≤ _
  have hC : 0 < 1 - k ^ 2 := by nlinarith
  have hlow : (1 - k ^ 2) * ‖a‖ ^ 2 ≤ J := by
    have hsq := pow_le_pow_left₀ (norm_nonneg b) hb 2
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖a‖)
    dsimp [J]
    rw [norm_mul, mul_pow]
    nlinarith
  have hratio : ‖a‖ ^ 2 / J ≤ (1 - k ^ 2)⁻¹ := by
    rw [div_le_iff₀ hJ', inv_eq_one_div, div_mul_eq_mul_div, le_div_iff₀ hC]
    linarith
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hJ'.le]
  calc
    _ = (‖u‖ ^ 2 * ‖v - b‖ ^ 2) * (‖a‖ ^ 2 / J) := by
      field_simp
    _ ≤ _ := by rw [mul_comm ((1 - k ^ 2)⁻¹)]; gcongr

private theorem plane_transition_estimate
    (T : OpenPartialHomeomorph ℂ ℂ) (hT : SmoothPlaneCoordinate T)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    {β b g dx dy : ℂ → ℂ}
    (hβ : AEMeasurable β (planeArea.restrict T.source))
    (hb : Measurable b)
    (hbound : ∀ z, ‖b z‖ ≤ k)
    (heq : ∀ z ∈ T.source, QcSpec.planeDbar T z = b z * QcSpec.planeDz T z)
    (hJ : ∀ z ∈ T.source, 0 < planeJacobian T z)
    (hg : HasW12Derivatives T.source g dx dy)
    (hgb : ∀ᵐ z ∂planeArea.restrict T.source,
      QcSpec.wirtingerBar (dx z) (dy z) = β z * QcSpec.wirtingerZ (dx z) (dy z))
    {K : Set ℂ} (hsub : T.source ⊆ K)
    (hLp : MemLp (fun z => QcSpec.wirtingerZ (dx z) (dy z)) 2 (planeArea.restrict K)) :
    ∃ dx' dy', HasW12Derivatives T.target (g ∘ T.symm) dx' dy' ∧
      (∫⁻ w in T.target, ENNReal.ofReal (‖QcSpec.wirtingerBar (dx' w) (dy' w)‖ ^ 2) ∂planeArea) ≤
        ENNReal.ofReal ((1 - k ^ 2)⁻¹) *
          (∫⁻ z in K, ENNReal.ofReal (‖QcSpec.wirtingerZ (dx z) (dy z)‖ ^ 2 *
            ‖β z - b z‖ ^ 2) ∂planeArea) := by
  obtain ⟨dx', dy', hreg, hformula⟩ := Qcweak.inverse_dbar T hT hJ hg
  refine ⟨dx', dy', hreg, ?_⟩
  let A := fun z => ENNReal.ofReal (‖QcSpec.wirtingerZ (dx z) (dy z)‖ ^ 2 * ‖β z - b z‖ ^ 2)
  have hA : AEMeasurable A (planeArea.restrict T.source) :=
    (((hLp.mono_measure (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable.norm.aemeasurable.pow_const _).mul
      ((hβ.sub hb.aemeasurable).norm.pow_const _)).ennreal_ofReal
  rw [← T.image_source_eq_target, coordinate_change hT T.open_source.measurableSet Subset.rfl]
  calc
    _ ≤ ∫⁻ z in T.source, ENNReal.ofReal ((1 - k ^ 2)⁻¹) * A z ∂planeArea := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem T.open_source.measurableSet (μ := planeArea), hformula, hgb]
        with z hz hf hg
      rw [← Qcweak.jacobian_eq_det T z, abs_of_pos (hJ z hz), hf, hg, heq z hz]
      rw [show β z * QcSpec.wirtingerZ (dx z) (dy z) * QcSpec.planeDz T z -
        QcSpec.wirtingerZ (dx z) (dy z) * (b z * QcSpec.planeDz T z) =
          QcSpec.wirtingerZ (dx z) (dy z) * (β z - b z) * QcSpec.planeDz T z by ring]
      rw [← ENNReal.ofReal_mul (hJ z hz).le, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by nlinarith : 0 ≤ 1 - k ^ 2))]
      apply ENNReal.ofReal_le_ofReal
      simpa [A, planeJacobian, heq z hz] using
        (jacobian_error hk hk' (a := QcSpec.planeDz T z) (u := QcSpec.wirtingerZ (dx z) (dy z))
          (v := β z) (hbound z) (by simpa [planeJacobian, heq z hz] using hJ z hz))
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ hA]
      exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le

private def chartMap (F : S ≃ₜ S) (c d : SphereCoordinate) : OpenPartialHomeomorph ℂ ℂ :=
  ((homeChart (M := .sphere) c).symm.trans F.toOpenPartialHomeomorph).trans
    (homeChart (M := .sphere) d)

private theorem chartMap_apply (F : S ≃ₜ S) (c d : SphereCoordinate) :
    (chartMap F c d : ℂ → ℂ) = QcSpec.sphereMapIn F c d := by
  cases c <;> cases d <;> rfl

private theorem chartMap_source (F : S ≃ₜ S) (c d : SphereCoordinate) :
    (chartMap F c d).source = QcSpec.sphereMapCoordinateDomain univ F c d := by
  cases c <;> cases d <;> rfl

private theorem chartMap_symm (F : S ≃ₜ S) (c d : SphereCoordinate) :
    (chartMap F c d).symm = chartMap F.symm d c := by
  simp only [chartMap, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, Homeomorph.symm_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.trans_assoc]

private theorem chart_coefficient_measurable (c : SphereCoordinate)
    (β : SphereCoefficient univ) : Measurable (CoefficientSpec.sphereCoefficientIn c β) :=
  sphereCoefficientIn_measurable c β.stronglyMeasurable.measurable

private theorem lifted_bound {k : ℝ} (hk : 0 ≤ k) {b : ℂ → ℂ}
    (hb : ∀ z, ‖b z‖ ≤ k) (c : SphereCoordinate) (z : ℂ) :
    ‖CoefficientSpec.sphereCoefficientIn c (fun x => OnePoint.elim x 0 b) z‖ ≤ k := by
  rw [sphereCoefficientIn_eq, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_coefficientPhase_le c z)).trans ?_
  generalize (sphereCoordinate c).symm z = x
  induction x using OnePoint.rec with
  | infty => simpa using hk
  | coe w => exact hb w

private theorem coefficient_error_tendsto {k β b F H}
    (ha : TransitionApproximation k β b F H) (c : SphereCoordinate)
    {K : Set ℂ} {v : ℂ → ℂ} (hv : MemLp v 2 (planeArea.restrict K)) :
    Tendsto (fun j => ∫⁻ z in K, ENNReal.ofReal (‖v z‖ ^ 2 *
      ‖CoefficientSpec.sphereCoefficientIn c β z -
        CoefficientSpec.sphereCoefficientIn c (fun x => OnePoint.elim x 0 (b j)) z‖ ^ 2) ∂planeArea)
      atTop (𝓝 0) := by
  let B := CoefficientSpec.sphereCoefficientIn c β
  let Bj := fun j => CoefficientSpec.sphereCoefficientIn c (fun x => OnePoint.elim x 0 (b j))
  have hk : 0 ≤ k := (norm_nonneg (b 0 0)).trans ((ha.2.1.1 0).2.2 0)
  have hBj (j : ℕ) : Measurable (Bj j) :=
    sphereCoefficientIn_measurable c
      (measurable_coefficient_extension (ha.2.1.1 j).1.continuous.measurable)
  have hbound (j : ℕ) (z : ℂ) : ‖Bj j z‖ ≤ k := lifted_bound hk (ha.2.1.1 j).2.2 c z
  have hlim := (ha.2.1.2.2 c).filter_mono
    (ae_restrict_le (μ := planeArea) (s := K))
  have hB : ∀ᵐ z ∂planeArea.restrict K, ‖B z‖ ≤ k :=
    hlim.mono fun z hz => le_of_tendsto' hz.norm (fun j => hbound j z)
  have hMeas : AEMeasurable (fun z => ENNReal.ofReal (‖v z‖ ^ 2)) (planeArea.restrict K) :=
    (hv.aestronglyMeasurable.norm.aemeasurable.pow_const _).ennreal_ofReal
  rw [← lintegral_zero (μ := planeArea.restrict K)]
  refine tendsto_lintegral_of_dominated_convergence'
    (fun z => ENNReal.ofReal ((2 * k) ^ 2) * ENNReal.ofReal (‖v z‖ ^ 2)) ?_ ?_ ?_ ?_
  · intro j
    exact ((hv.aestronglyMeasurable.norm.aemeasurable.pow_const _).mul
      ((((chart_coefficient_measurable c β).sub (hBj j)).norm.aemeasurable).pow_const _)).ennreal_ofReal
  · intro j
    filter_upwards [hB] with z hz
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hdiff : ‖B z - Bj j z‖ ≤ 2 * k := (norm_sub_le _ _).trans (by linarith [hbound j z])
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (sq_nonneg _)
  · rw [lintegral_const_mul'' _ hMeas, energy_eq_norm_squared hv.aestronglyMeasurable]
    simp only [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hv.eLpNorm_ne_top hv.eLpNorm_ne_top)
  · filter_upwards [hlim] with z hz
    have hseq : Tendsto (fun j => B z - Bj j z) atTop (𝓝 (0 : ℂ)) := by
      simpa only [B, Bj, sub_self] using (tendsto_const_nhds (x := B z)).sub hz
    have hm : Tendsto (fun j => ‖v z‖ ^ 2 * ‖B z - Bj j z‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := ‖v z‖ ^ 2)).mul (hseq.norm.pow 2)
    change Tendsto (fun j => ENNReal.ofReal (‖v z‖ ^ 2 * ‖B z - Bj j z‖ ^ 2)) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hm

private theorem integral_wirtinger {μ : Measure ℂ} {f x y : ℂ → ℂ}
    (hx : Integrable (fun z => f z * x z) μ) (hy : Integrable (fun z => f z * y z) μ) :
    (∫ z, f z * QcSpec.wirtingerBar (x z) (y z) ∂μ) =
      ((∫ z, f z * x z ∂μ) + Complex.I * (∫ z, f z * y z ∂μ)) / 2 := by
  have he : (fun z => f z * QcSpec.wirtingerBar (x z) (y z)) =
      fun z => (f z * x z + Complex.I * (f z * y z)) / 2 := by
    funext z
    unfold QcSpec.wirtingerBar
    ring
  rw [he]
  rw [integral_div, integral_add hx (hy.const_mul _), integral_const_mul]

private theorem weak_dbar_test {U : Set ℂ} {u dx dy : ℂ → ℂ}
    (h : HasW12Derivatives U u dx dy) (φ : PlaneTest (⊤ : Opens ℂ) ℂ)
    (hφU : tsupport (φ : ℂ → ℂ) ⊆ U) :
    QcSpec.planeTestPairing U (fun z => QcSpec.wirtingerBar (dx z) (dy z)) φ =
      -QcSpec.planeTestPairing U u (QcSpec.planeDbar φ) := by
  let K := tsupport (φ : ℂ → ℂ)
  have hcK : IsCompact K := φ.hasCompactSupport
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
  have hcont (e : ℂ) : Continuous (QcSpec.planePartial e φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs (e : ℂ) : support (QcSpec.planePartial e φ) ⊆ K :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ e)
  have hsbar : support (QcSpec.planeDbar φ) ⊆ K := by
    intro z hz
    by_contra hn
    exact (mem_support.mp hz) (by
      simp [QcSpec.planeDbar, QcSpec.wirtingerBar, notMem_support.mp (fun hp => hn (hs 1 hp)),
        notMem_support.mp (fun hp => hn (hs Complex.I hp))])
  have htest (e : ℂ) {de : ℂ → ℂ} (he : HasWeakPartial U e u de) :
      (∫ z in K, de z * φ z ∂planeArea) = -(∫ z in K, u z * QcSpec.planePartial e φ z ∂planeArea) := by
    simpa only [pair_restrict (subset_tsupport (φ : ℂ → ℂ)) hφU,
      pair_restrict (hs e) hφU] using he.2.2.2 φ hφU
  let : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hcK.measure_lt_top (μ := volume)⟩
  have hi {v ψ : ℂ → ℂ} (hv : MemLp v 2 (planeArea.restrict K)) (hψ : Continuous ψ) :
      Integrable (fun z => v z * ψ z) (planeArea.restrict K) := by
    have hLp : MemLp ψ 2 (planeArea.restrict K) :=
      locallyL2_of_continuousOn (U := univ) hψ.continuousOn K hcK (subset_univ _)
    exact hv.integrable_mul hLp
  rw [pair_restrict (subset_tsupport (φ : ℂ → ℂ)) hφU, pair_restrict hsbar hφU]
  simp_rw [mul_comm (QcSpec.wirtingerBar (dx _) (dy _))]
  have hx : Integrable (fun z => φ z * dx z) (planeArea.restrict K) := by
    simpa only [mul_comm] using hi (h.2.1 K hcK hφU) φ.contDiff.continuous
  have hy : Integrable (fun z => φ z * dy z) (planeArea.restrict K) := by
    simpa only [mul_comm] using hi (h.2.2.1 K hcK hφU) φ.contDiff.continuous
  change (∫ z in K, φ z * QcSpec.wirtingerBar (dx z) (dy z) ∂planeArea) =
    -(∫ z in K, u z * QcSpec.wirtingerBar (QcSpec.planePartial 1 φ z) (QcSpec.planePartial Complex.I φ z) ∂planeArea)
  rw [integral_wirtinger hx hy,
    integral_wirtinger (hi (h.1 K hcK hφU) (hcont 1)) (hi (h.1 K hcK hφU) (hcont Complex.I))]
  conv_lhs =>
    rw [show (∫ z in K, φ z * dx z ∂planeArea) = ∫ z in K, dx z * φ z ∂planeArea by simp_rw [mul_comm],
      show (∫ z in K, φ z * dy z ∂planeArea) = ∫ z in K, dy z * φ z ∂planeArea by simp_rw [mul_comm]]
  rw [htest 1 h.2.2.2.1, htest Complex.I h.2.2.2.2]
  ring

/-- Test the weak derivatives on compact supports and use the resulting distributional equation. -/
private theorem dbar_limit {D : Set ℂ} (hD : IsOpen D) {u : ℕ → ℂ → ℂ}
    {v : ℂ → ℂ} {dx dy : ℕ → ℂ → ℂ} {B : ℕ → ℝ≥0∞}
    (hv : ContinuousOn v D) (hu : ∀ᶠ j in atTop, ContinuousOn (u j) D)
    (huv : TendstoUniformlyOn u v atTop D) (hB : Tendsto B atTop (𝓝 0))
    (hreg : ∀ᶠ j in atTop, HasW12Derivatives D (u j) (dx j) (dy j) ∧
      (∫⁻ z in D, ENNReal.ofReal (‖QcSpec.wirtingerBar (dx j z) (dy j z)‖ ^ 2) ∂planeArea) ≤ B j) :
    HolomorphicOn D v := by
  classical
  apply Weyl.holomorphic_of_continuous ?_ hv
  refine ⟨hD, locallyIntegrable_of_l2 hD (locallyL2_of_continuousOn hv),
    locallyIntegrable_of_l2 hD (fun _ _ _ => MemLp.zero), ?_⟩
  intro φ hφD
  let K := tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  let μ := planeArea.restrict K
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top (μ := volume)⟩
  have hlp {f : ℂ → ℂ} (hf : ContinuousOn f K) : MemLp f 2 μ :=
    locallyL2_of_continuousOn hf K hK Subset.rfl
  have hV := hlp (hv.mono hφD)
  have huLp : ∀ᶠ j in atTop, MemLp (u j) 2 μ :=
    hu.mono fun j hj => hlp (hj.mono hφD)
  let u' := fun j => if ContinuousOn (u j) D then u j else v
  have hu' : ∀ j, ContinuousOn (u' j) K := fun j => by
    unfold u'
    split
    · rename_i h
      exact h.mono hφD
    · exact hv.mono hφD
  have heq : u =ᶠ[atTop] u' := hu.mono fun j hj => by simp [u', hj]
  have huv' : TendstoUniformlyOn u' v atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (huv.mono hφD) ε hε, heq] with j hj he z hz
    rw [← he]
    exact hj z hz
  have htu : Tendsto (fun j => eLpNorm (u j - v) 2 μ) atTop (𝓝 0) :=
    (eLpNorm_tendsto_of_uniformOn hK.measurableSet Subset.rfl
    (hK.measure_lt_top (μ := planeArea)) hu' (hv.mono hφD) huv').congr'
      (heq.mono fun j h => by rw [← h])
  let d := fun j z => QcSpec.wirtingerBar (dx j z) (dy j z)
  have hdLp : ∀ᶠ j in atTop, MemLp (d j) 2 μ :=
    hreg.mono fun _ h => memLp_dbar (h.1.2.1 K hK hφD) (h.1.2.2.1 K hK hφD)
  have htd : Tendsto (fun j => eLpNorm (d j - 0) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun j => B j ^ (1 / 2 : ℝ)) atTop (𝓝 0) from by
        simpa using hB.ennrpow_const (1 / 2 : ℝ))
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hreg, hdLp] with j hj hd
    have hsq : eLpNorm (d j) 2 μ ^ 2 ≤ B j := by
      rw [← energy_eq_norm_squared hd.aestronglyMeasurable]
      exact (lintegral_mono_set hφD).trans hj.2
    have hsq' := ENNReal.rpow_le_rpow hsq (by norm_num : 0 ≤ (1 / 2 : ℝ))
    have hp : (eLpNorm (d j) 2 μ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm (d j) 2 μ := by
      rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
      norm_num
    rw [hp] at hsq'
    simpa only [sub_zero] using hsq'
  have hφbar : Continuous (QcSpec.planeDbar φ) := by
    have hh : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
    have hc (e : ℂ) : Continuous (QcSpec.planePartial e φ) :=
      (hh.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hc 1).add (continuous_const.mul (hc Complex.I))).div_const (2 : ℂ)
  have hsbar : support (QcSpec.planeDbar φ) ⊆ K := by
    intro z hz
    by_contra hn
    have hs (e : ℂ) : QcSpec.planePartial e φ z = 0 :=
      notMem_support.mp fun hp => hn ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ e) hp)
    exact (mem_support.mp hz) (by simp [QcSpec.planeDbar, QcSpec.wirtingerBar, hs])
  have hleft := tendsto_test_integral hK φ.contDiff.continuous.continuousOn
    (f := (0 : ℂ → ℂ)) (integrable_zero _ _ _)
    (hdLp.mono fun _ hj => hj.integrable (by norm_num)) (tendsto_compact_l1 hK MemLp.zero hdLp htd)
  have hright := (tendsto_test_integral hK hφbar.continuousOn (hV.integrable (by norm_num))
    (huLp.mono fun _ hj => hj.integrable (by norm_num)) (tendsto_compact_l1 hK hV huLp htu)).neg
  rw [pair_restrict (subset_tsupport (φ : ℂ → ℂ)) hφD, pair_restrict hsbar hφD]
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright <| hreg.mono fun j hj => by
    simpa only [d, pair_restrict (subset_tsupport (φ : ℂ → ℂ)) hφD, pair_restrict hsbar hφD]
      using weak_dbar_test hj.1 φ hφD

private theorem chart_disk_estimate {k β b F H} (ha : TransitionApproximation k β b F H)
    (j : ℕ) (c d : SphereCoordinate) {V D K : Set ℂ} (hD : IsOpen D)
    (hdom : D ⊆ QcSpec.sphereMapCoordinateDomain univ (F j).symm d c)
    (himg : MapsTo (QcSpec.sphereMapIn (F j).symm d c) D K) (hK : IsCompact K) (hKV : K ⊆ V)
    {g dx dy : ℂ → ℂ} (hg : HasW12Derivatives V g dx dy)
    (heq : ∀ᵐ z ∂planeArea.restrict V,
      QcSpec.wirtingerBar (dx z) (dy z) = CoefficientSpec.sphereCoefficientIn c β z * QcSpec.wirtingerZ (dx z) (dy z)) :
    ∃ dx' dy', HasW12Derivatives D (g ∘ QcSpec.sphereMapIn (F j).symm d c) dx' dy' ∧
      (∫⁻ z in D, ENNReal.ofReal (‖QcSpec.wirtingerBar (dx' z) (dy' z)‖ ^ 2) ∂planeArea) ≤
        ENNReal.ofReal ((1 - k ^ 2)⁻¹) *
          (∫⁻ z in K, ENNReal.ofReal (‖QcSpec.wirtingerZ (dx z) (dy z)‖ ^ 2 *
            ‖CoefficientSpec.sphereCoefficientIn c β z -
              CoefficientSpec.sphereCoefficientIn c (fun x => OnePoint.elim x 0 (b j)) z‖ ^ 2) ∂planeArea) := by
  let A := chartMap (F j).symm d c
  let T := (A.restrOpen D hD).symm
  have hsourceA : A.source = QcSpec.sphereMapCoordinateDomain univ (F j).symm d c :=
    chartMap_source ..
  have htD : T.target = D := by
    change (A.restrOpen D hD).source = _
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr (hsourceA.symm ▸ hdom)]
  have hTinv : (T.symm : ℂ → ℂ) = QcSpec.sphereMapIn (F j).symm d c := chartMap_apply ..
  have hTf : (T : ℂ → ℂ) = QcSpec.sphereMapIn (F j) c d := by
    change (A.symm : ℂ → ℂ) = _
    simp only [A, chartMap_symm, Homeomorph.symm_symm, chartMap_apply]
  have hts : T.source ⊆ QcSpec.sphereMapCoordinateDomain univ (F j) c d := by
    change (A.restrOpen D hD).symm.source ⊆ _
    have htarget : A.target = QcSpec.sphereMapCoordinateDomain univ (F j) c d := by
      dsimp only [A]
      rw [← OpenPartialHomeomorph.symm_source, chartMap_symm, Homeomorph.symm_symm,
        chartMap_source]
    rw [← htarget]
    exact inter_subset_left
  have hTK : T.source ⊆ K := fun z hz => by
    have hm := T.map_source hz
    rw [htD] at hm
    simpa only [← hTinv, T.left_inv hz] using himg hm
  have hSm := (ha.2.2.1 j).1
  have hInv := (ha.2.2.1 j).2
  have hT : SmoothPlaneCoordinate T :=
    ⟨hTf.symm ▸ (hSm.1.2 c d).mono hts, hTinv.symm ▸
      (hInv.2 d c).mono (htD.symm ▸ hdom)⟩
  have hk : 0 ≤ k := (norm_nonneg (b j 0)).trans ((ha.2.1.1 j).2.2 0)
  have hjac := positive_smooth_jacobian (smooth_in_charts hSm.1)
    (smooth_in_charts hInv) ha.1 (smooth_beltrami_bound hSm hk (ha.2.1.1 j).2.2)
  have hJ (z : ℂ) (hz : z ∈ T.source) : 0 < planeJacobian T z := by
    rw [Qcweak.jacobian_eq_det, hTf]
    have hm := hts hz
    let x := (sphereCoordinate c).symm z
    have hx := (sphereCoordinate c).map_target hm.1.1
    simpa only [x, (sphereCoordinate c).right_inv hm.1.1] using hjac c d x hx hm.2
  obtain ⟨dx', dy', hxy, hest⟩ := plane_transition_estimate T hT hk ha.1
    (chart_coefficient_measurable c β).aemeasurable
    (sphereCoefficientIn_measurable c
      (measurable_coefficient_extension (ha.2.1.1 j).1.continuous.measurable))
    (lifted_bound hk (ha.2.1.1 j).2.2 c)
    (fun z hz => by simpa only [hTf] using hSm.2 c d z (hts hz))
    hJ (w12_mono hg T.open_source (hTK.trans hKV))
    (heq.filter_mono (ae_mono (Measure.restrict_mono (hTK.trans hKV) le_rfl)))
    hTK (memLp_dz (hg.2.1 K hK hKV) (hg.2.2.1 K hK hKV))
  exact ⟨dx', dy', by simpa only [htD, hTinv] using hxy, by simpa only [htD] using hest⟩

theorem local_conformal_transition : local_conformal_transition_type := by
  intro k β b F H ha c d V g dx dy hgc hg heq w hw hcw hvw
  classical
  let f := QcSpec.sphereMapIn H.symm d c
  let fj := fun j => QcSpec.sphereMapIn (F j).symm d c
  let U := QcSpec.sphereMapCoordinateDomain univ H.symm d c
  have hwU : w ∈ U := ⟨⟨hw, mem_univ _⟩, hcw⟩
  have hU : IsOpen U := sphere_chart_domain_open H.symm.continuous d c
  have hf : ContinuousOn f U := sphereMapIn_continuousOn H.symm H.symm.continuous d c
  have hv : IsOpen V := hg.2.2.2.1.1
  -- Leave a margin inside the common compact source disk for the approximating inverses.
  obtain ⟨s₀, hs₀, hsV⟩ := Metric.isOpen_iff.mp hv (f w) hvw
  let s := s₀ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let K := Metric.closedBall (f w) s
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKV' : K ⊆ V := (Metric.closedBall_subset_ball (by dsimp [s]; linarith)).trans hsV
  have hnear : U ∩ f ⁻¹' Metric.ball (f w) (s / 2) ∈ 𝓝 w := by
    have hc := (hf w hwU).continuousAt (hU.mem_nhds hwU)
    exact inter_mem (hU.mem_nhds hwU) (hc (Metric.ball_mem_nhds _ (by positivity)))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 hnear
  refine ⟨R / 2, by positivity, K, hK, hKV', ?_⟩
  have herr := coefficient_error_tendsto ha c
    (memLp_dz (hg.2.1 K hK hKV') (hg.2.2.1 K hK hKV'))
  refine ⟨herr, ?_⟩
  intro r hr hrR
  dsimp only
  let L := Metric.closedBall w r
  let D := Metric.ball w r
  have hLh : L ⊆ U ∩ f ⁻¹' Metric.ball (f w) (s / 2) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hRsub
  have hLU : L ⊆ U := fun _ hz => (hLh hz).1
  have hLK : MapsTo f L K := fun z hz => by
    have hh := (hLh hz).2
    exact Metric.mem_closedBall.2 ((Metric.mem_ball.1 hh).le.trans (by linarith))
  obtain ⟨hcharts, hlim⟩ :=
    sphere_uniform_limit_chart (fun j => (F j).symm.continuous) ha.2.2.2 d c
      (isCompact_closedBall w r) hLU
  have hmaps : ∀ᶠ j in atTop, MapsTo (fj j) L K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (s / 2) (by positivity)] with j hj z hz
    apply Metric.mem_closedBall.2
    have h₁ := hj z hz
    have h₂ := Metric.mem_ball.1 (hLh hz).2
    have h₃ := dist_triangle (fj j z) (f z) (f w)
    rw [dist_comm (fj j z) (f z)] at h₃
    linarith
  have hest := (hcharts.and hmaps).mono fun j hj =>
    chart_disk_estimate ha j c d Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hj.1) (hj.2.mono_left Metric.ball_subset_closedBall)
      hK hKV' hg heq
  refine ⟨?_, ?_⟩
  · have hcont := hgc.mono hKV'
    have hcu := hK.uniformContinuousOn_of_continuous hcont
    have hlim' : TendstoUniformlyOn (fun j => g ∘ fj j) (g ∘ f) atTop D := by
      apply Metric.tendstoUniformlyOn_iff.2
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hcu ε hε
      filter_upwards [hmaps, Metric.tendstoUniformlyOn_iff.1 hlim δ hδ] with j hm hl z hz
      exact hδ' _ (hLK (Metric.ball_subset_closedBall hz)) _ (hm (Metric.ball_subset_closedBall hz))
        (hl z (Metric.ball_subset_closedBall hz))
    have hgc' : ContinuousOn (g ∘ f) D :=
      (hgc.mono hKV').comp (hf.mono (Metric.ball_subset_closedBall.trans hLU))
        (hLK.mono_left Metric.ball_subset_closedBall)
    have hgj : ∀ᶠ j in atTop, ContinuousOn (g ∘ fj j) D := by
      filter_upwards [hcharts, hmaps] with j hc hm
      exact (hgc.mono hKV').comp
        ((sphereMapIn_continuousOn (F j).symm (F j).symm.continuous d c).mono
          (Metric.ball_subset_closedBall.trans hc)) (hm.mono_left Metric.ball_subset_closedBall)
    let C := ENNReal.ofReal ((1 - k ^ 2)⁻¹)
    let B := fun j => C * (∫⁻ z in K, ENNReal.ofReal (‖QcSpec.wirtingerZ (dx z) (dy z)‖ ^ 2 *
      ‖CoefficientSpec.sphereCoefficientIn c β z -
        CoefficientSpec.sphereCoefficientIn c (fun x => OnePoint.elim x 0 (b j)) z‖ ^ 2) ∂planeArea)
    have hb : Tendsto B atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul herr
        (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ C ≠ ⊤)
    let P j a b' := HasW12Derivatives D (g ∘ fj j) a b' ∧
      (∫⁻ z in D, ENNReal.ofReal (‖QcSpec.wirtingerBar (a z) (b' z)‖ ^ 2) ∂planeArea) ≤ B j
    have hex (j : ℕ) : ∃ a b', (∃ a' b'', P j a' b'') → P j a b' := by
      by_cases h : ∃ a' b'', P j a' b''
      · obtain ⟨a, b', hp⟩ := h
        exact ⟨a, b', fun _ => hp⟩
      · exact ⟨0, 0, fun h' => (h h').elim⟩
    choose dx' dy' hchoice using hex
    exact dbar_limit Metric.isOpen_ball hgc' hgj hlim' hb
      (hest.mono fun j hj => hchoice j hj)
  · filter_upwards [hcharts, hmaps, hest] with j hc hm he
    exact ⟨hc, hm, he⟩

private theorem in_some_chart (x : S) : ∃ c : SphereCoordinate, x ∈ (sphereCoordinate c).source := by
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨.reciprocal, ?_⟩
    change (OnePoint.infty : OnePoint ℂ) ≠ (0 : ℂ)
    exact (OnePoint.coe_ne_infty _).symm
  | coe z => exact ⟨.finite, OnePoint.coe_ne_infty z⟩

private theorem chart_open_source (c : SphereCoordinate) : IsOpen (sphereCoordinate c).source := by
  cases c
  · exact D12Complex.finiteChart_homeomorph.1
  · exact D12Complex.infinityChart_homeomorph.1

open private coordinate_inv_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem restricted_coefficient_chart_ae (β : SphereCoefficient univ)
    {U : Set S} (hU : IsOpen U) (c : SphereCoordinate)
    {V : Set ℂ} (hV : IsOpen V) (hVU : V ⊆ QcSpec.sourceCoordinateDomain U c) :
    CoefficientSpec.sphereCoefficientIn c (restrictCoefficient β U) =ᵐ[planeArea.restrict V]
      CoefficientSpec.sphereCoefficientIn c β := by
  have he : (restrictCoefficient β U : S → ℂ) =ᵐ[sphericalArea.restrict U] β :=
    AEEqFun.coeFn_mk ..
  have he' := (sphere_chart_quasiMeasurePreserving c).ae
    ((ae_restrict_iff' hU.measurableSet).1 he)
  filter_upwards [he'.filter_mono (ae_restrict_le (μ := planeArea) (s := V)),
    ae_restrict_mem hV.measurableSet (μ := planeArea)] with z hz hzV
  rw [sphereCoefficientIn_eq, sphereCoefficientIn_eq, hz (hVU hzV).2]

theorem sphere_conformal_transition : sphere_conformal_transition_type := by
  intro k β b F H ha U g hg
  obtain ⟨hU, hgc, hcharts⟩ := hg
  have hOpen : IsOpen (H '' U) := H.isOpenMap U hU
  refine ⟨hOpen, ?_⟩
  intro y hy
  have hxy : H.symm y ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  have hc' : ContinuousOn (g ∘ H.symm) (H '' U) :=
    hgc.comp H.symm.continuous.continuousOn (fun _ hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using hx)
  obtain ⟨c, hc⟩ := in_some_chart (H.symm y)
  obtain ⟨d, hd⟩ := in_some_chart y
  obtain ⟨e, he⟩ := in_some_chart (g (H.symm y))
  refine ⟨(hc' y hy).continuousAt (hOpen.mem_nhds hy), d, e, hd, he, ?_⟩
  let V := QcSpec.sphereMapCoordinateDomain U g c e
  obtain ⟨dx, dy, hxy', heq⟩ := hcharts c e
  have hV : IsOpen V := hxy'.2.2.2.1.1
  have hcv : ContinuousOn (QcSpec.sphereMapIn g c e) V := by
    have hec : ContinuousOn (sphereCoordinate e) (sphereCoordinate e).source := by
      cases e
      · exact D12Complex.continuousOn_finiteCoordinate
      · exact D12Complex.continuousOn_infinityCoordinate
    exact hec.comp (hgc.comp (coordinate_inv_continuous c).continuousOn
      (fun _ hz => hz.1.2)) (fun _ hz => hz.2)
  have heq' := heq.and (restricted_coefficient_chart_ae β hU c hV inter_subset_left)
  have hw := (sphereCoordinate d).map_source hd
  have hinv := (sphereCoordinate d).left_inv hd
  have hmem : QcSpec.sphereMapIn H.symm d c (sphereCoordinate d y) ∈ V := by
    change sphereCoordinate c (H.symm ((sphereCoordinate d).symm (sphereCoordinate d y))) ∈ V
    rw [hinv]
    refine ⟨⟨(sphereCoordinate c).map_source hc, ?_⟩, ?_⟩
    · simpa only [mem_preimage, (sphereCoordinate c).left_inv hc] using hxy
    · simpa only [mem_preimage, Function.comp_apply, (sphereCoordinate c).left_inv hc] using he
  obtain ⟨R, hR, K, hK, hKV, _, hout⟩ :=
    local_conformal_transition ha c d hcv hxy'
      (heq'.mono fun z hz => hz.2 ▸ hz.1) _ hw (by simpa only [hinv] using hc) hmem
  let D := Metric.ball (sphereCoordinate d y) R
  have hh := (hout R hR le_rfl).1
  let O := D ∩ (H.symm ∘ (sphereCoordinate d).symm) ⁻¹' (sphereCoordinate c).source
  have hO : IsOpen O := Metric.isOpen_ball.inter
    ((chart_open_source c).preimage (H.symm.continuous.comp (coordinate_inv_continuous d)))
  have hcenter : sphereCoordinate d y ∈ O := ⟨Metric.mem_ball_self hR, by
    simpa only [mem_preimage, Function.comp_apply, hinv] using hc⟩
  refine ⟨O, hcenter, hO, ?_⟩
  intro z hz
  apply (hh.2 z hz.1).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with z hz
  change _ = sphereCoordinate e (g ((sphereCoordinate c).symm
    (sphereCoordinate c (H.symm ((sphereCoordinate d).symm z)))))
  have hz' : H.symm ((sphereCoordinate d).symm z) ∈ (sphereCoordinate c).source := hz.2
  rw [(sphereCoordinate c).left_inv hz']
  rfl

theorem plane_conformal_transition : plane_conformal_transition_type := by
  intro k β b F H ha U g hgc hg
  obtain ⟨hU, hcharts⟩ := hg
  have hOpen : IsOpen (H '' U) := H.isOpenMap U hU
  refine ⟨hOpen, ?_⟩
  intro y hy
  have hxy : H.symm y ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  have hc' : ContinuousOn (sphereFinite ∘ g ∘ H.symm) (H '' U) :=
    D12Complex.continuous_sphereFinite.continuousOn.comp
      (hgc.comp H.symm.continuous.continuousOn (fun _ hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        simpa using hx)) (mapsTo_univ _ _)
  obtain ⟨c, hc⟩ := in_some_chart (H.symm y)
  obtain ⟨d, hd⟩ := in_some_chart y
  refine ⟨(hc' y hy).continuousAt (hOpen.mem_nhds hy), d, .finite, hd,
    OnePoint.coe_ne_infty _, ?_⟩
  let V := QcSpec.sourceCoordinateDomain U c
  obtain ⟨dx, dy, hxy', heq⟩ := hcharts c
  have hV : IsOpen V := hxy'.2.2.2.1.1
  have hcv : ContinuousOn (g ∘ (sphereCoordinate c).symm) V :=
    hgc.comp (coordinate_inv_continuous c).continuousOn (fun _ hz => hz.2)
  have heq' := heq.and (restricted_coefficient_chart_ae β hU c hV Subset.rfl)
  have hw := (sphereCoordinate d).map_source hd
  have hinv := (sphereCoordinate d).left_inv hd
  have hmem : QcSpec.sphereMapIn H.symm d c (sphereCoordinate d y) ∈ V := by
    change sphereCoordinate c (H.symm ((sphereCoordinate d).symm (sphereCoordinate d y))) ∈ V
    rw [hinv]
    exact ⟨(sphereCoordinate c).map_source hc, by
      simpa only [mem_preimage, (sphereCoordinate c).left_inv hc] using hxy⟩
  obtain ⟨R, hR, K, hK, hKV, _, hout⟩ :=
    local_conformal_transition ha c d hcv hxy'
      (heq'.mono fun z hz => hz.2 ▸ hz.1) _ hw (by simpa only [hinv] using hc) hmem
  let D := Metric.ball (sphereCoordinate d y) R
  have hh := (hout R hR le_rfl).1
  let O := D ∩ (H.symm ∘ (sphereCoordinate d).symm) ⁻¹' (sphereCoordinate c).source
  have hO : IsOpen O := Metric.isOpen_ball.inter
    ((chart_open_source c).preimage (H.symm.continuous.comp (coordinate_inv_continuous d)))
  have hcenter : sphereCoordinate d y ∈ O := ⟨Metric.mem_ball_self hR, by
    simpa only [mem_preimage, Function.comp_apply, hinv] using hc⟩
  refine ⟨O, hcenter, hO, ?_⟩
  intro z hz
  apply (hh.2 z hz.1).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with z hz
  change g (H.symm ((sphereCoordinate d).symm z)) =
    g ((sphereCoordinate c).symm (sphereCoordinate c (H.symm ((sphereCoordinate d).symm z))))
  have hz' : H.symm ((sphereCoordinate d).symm z) ∈ (sphereCoordinate c).source := hz.2
  rw [(sphereCoordinate c).left_inv hz']

end YeChenII
