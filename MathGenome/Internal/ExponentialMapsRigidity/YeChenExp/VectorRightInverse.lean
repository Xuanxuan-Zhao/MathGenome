import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VectorRightInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PotentialModulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Weyl
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.VectorRightInverse

open private integrable_test from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
open private continuous_differential compact_differential from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak

private def subVector (V W : SphereVectorField) : SphereVectorField :=
  ⟨V.finite - W.finite, V.atInfinity - W.atInfinity⟩

private theorem vectorInChart_sub (c : SphereChart) (V W : SphereVectorField) :
    vectorInChart c (subVector V W) = vectorInChart c V - vectorInChart c W := by
  cases c with
  | finite => rfl
  | reciprocal =>
    funext z
    by_cases hz : z = 0
    · simp [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, subVector, hz]
    · simp [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, subVector, hz, mul_sub]

private theorem weak_dbar_sub_univ {f g a b : ℂ → ℂ}
    (hf : HasWeakDbarOn univ f a) (hg : HasWeakDbarOn univ g b) :
    HasWeakDbarOn univ (f - g) (a - b) := by
  refine ⟨isOpen_univ, hf.2.1.sub hg.2.1, hf.2.2.1.sub hg.2.2.1, ?_⟩
  intro φ hφ
  have testInt {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    integrable_test (locallyIntegrableOn_univ.mp hv) hφ.1.continuous hφ.2.1
  have dbarInt {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :
      Integrable (fun z => v z * Specs.YeChenExp.WeakData.wirtingerBar
        (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I)) planeArea :=
    integrable_test (locallyIntegrableOn_univ.mp hv)
      (continuous_differential Complex.I hφ.1) (compact_differential Complex.I hφ.2.1)
  have ha := hf.2.2.2 φ hφ
  have hb := hg.2.2.2 φ hφ
  simp only [Measure.restrict_univ] at ha hb ⊢
  simp_rw [Pi.sub_apply, sub_mul]
  rw [integral_sub (testInt hf.2.2.1) (testInt hg.2.2.1), ha, hb,
    integral_sub (dbarInt hf.2.1) (dbarInt hg.2.1), neg_sub]
  ring

theorem normalized_vector_solution_unique : normalized_vector_solution_unique_type := by
  intro ν V W hV hW hνV hνW hnV hnW
  have h := Weyl.normalized_weak_vector_field_eq_zero (subVector V W)
    (fun c => by
      change Continuous (vectorInChart c (subVector V W))
      rw [vectorInChart_sub]
      exact (hV c).sub (hW c))
    (fun c => by
      change HasWeakDbarOn univ (vectorInChart c (subVector V W)) 0
      rw [vectorInChart_sub]
      simpa only [sub_self] using weak_dbar_sub_univ (hνV c) (hνW c))
    (by
      obtain ⟨hv₀, hvₐ, hvi⟩ := hnV
      obtain ⟨hw₀, hwₐ, hwi⟩ := hnW
      exact ⟨by simp [subVector, hv₀, hw₀], by simp [subVector, hvₐ, hwₐ],
        by simp [subVector, hvi, hwi]⟩)
  cases V with
  | mk f a =>
    cases W with
    | mk g b =>
      have hf := congrArg Specs.YeChenExp.WeakData.SphereVectorField.finite h
      have hi := congrArg Specs.YeChenExp.WeakData.SphereVectorField.atInfinity h
      change f - g = 0 at hf
      change a - b = 0 at hi
      rw [sub_eq_zero.mp hf, sub_eq_zero.mp hi]


private def chartBump : ContDiffBump (0 : ℂ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def chartWeight (c : SphereChart) (z : ℂ) : ℝ :=
  match c with
  | .finite => chartBump z
  | .reciprocal => if z = 0 then 1 else 1 - chartBump z⁻¹

private theorem chartWeight_nonneg (c : SphereChart) (z : ℂ) :
    0 ≤ chartWeight c z := by
  cases c with
  | finite => exact chartBump.nonneg
  | reciprocal =>
    by_cases hz : z = 0
    · simp [chartWeight, hz]
    · simpa [chartWeight, hz] using sub_nonneg.mpr (chartBump.le_one (x := z⁻¹))

private theorem chartWeight_le_one (c : SphereChart) (z : ℂ) :
    chartWeight c z ≤ 1 := by
  cases c with
  | finite => exact chartBump.le_one
  | reciprocal =>
    by_cases hz : z = 0
    · simp [chartWeight, hz]
    · simpa [chartWeight, hz] using chartBump.nonneg (x := z⁻¹)

private theorem chartWeight_support (c : SphereChart) {z : ℂ}
    (hz : z ∉ Metric.closedBall 0 2) : chartWeight c z = 0 := by
  have hnorm : 2 < ‖z‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  cases c with
  | finite => exact chartBump.zero_of_le_dist (by simpa [chartBump, dist_zero_right] using hnorm.le)
  | reciprocal =>
    have hn : z ≠ 0 := fun h => by norm_num [h] at hnorm
    have hh : z⁻¹ ∈ Metric.closedBall (0 : ℂ) chartBump.rIn := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_inv, chartBump]
      exact inv_le_one_of_one_le₀ (by linarith)
    simp [chartWeight, hn, chartBump.one_of_mem_closedBall hh]

private theorem chartWeight_measurable (c : SphereChart) : Measurable (chartWeight c) := by
  cases c with
  | finite => exact chartBump.continuous.measurable
  | reciprocal =>
    exact measurable_const.piecewise (measurableSet_singleton 0)
      (measurable_const.sub (chartBump.continuous.measurable.comp measurable_inv))

private def chartData (c : SphereChart) (ν : BoundedCoefficient) (z : ℂ) : ℂ :=
  (chartWeight c z : ℂ) * beltramiInChart c (ν : ℂ → ℂ) z

private theorem coefficient_ae_norm (ν : BoundedCoefficient) :
    ∀ᵐ z ∂planeArea, ‖ν z‖ ≤ ‖ν‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (ν : ℂ → ℂ)) (μ := planeArea)] with z hz
  have hz' : ‖ν z‖ₑ ≤ eLpNorm ν ∞ planeArea := by
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable ν)]
  rw [← ofReal_norm] at hz'
  have h := ENNReal.toReal_mono (Lp.eLpNorm_ne_top ν) hz'
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ← Lp.norm_def] using h

private theorem chartData_aestronglyMeasurable (c : SphereChart) (ν : BoundedCoefficient) :
    AEStronglyMeasurable (chartData c ν) planeArea := by
  apply AEMeasurable.aestronglyMeasurable
  exact (Complex.continuous_ofReal.measurable.comp (chartWeight_measurable c)).aemeasurable.mul
    ((beltrami_chart_measurable c _).mpr (Lp.aestronglyMeasurable ν).aemeasurable)

private theorem chartData_bound (c : SphereChart) (ν : BoundedCoefficient) :
    ∀ᵐ z ∂planeArea, ‖chartData c ν z‖ ≤ ‖ν‖ := by
  filter_upwards [(beltrami_chart_bound c (ν : ℂ → ℂ) ‖ν‖).mpr (coefficient_ae_norm ν)] with z hz
  calc
    ‖chartData c ν z‖ ≤ ‖beltramiInChart c (ν : ℂ → ℂ) z‖ := by
      rw [chartData, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (chartWeight_nonneg c z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (chartWeight_le_one c z)
    _ ≤ ‖ν‖ := hz

private theorem chartData_memLp (c : SphereChart) (ν : BoundedCoefficient) :
    MemLp (chartData c ν) 2 planeArea := by
  let K : Set ℂ := Metric.closedBall 0 2
  have hK : IsCompact K := isCompact_closedBall _ _
  let _ : IsFiniteMeasure (planeArea.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have h := MemLp.of_bound (p := 2) (chartData_aestronglyMeasurable c ν).restrict ‖ν‖
    (ae_restrict_of_ae (s := K) (chartData_bound c ν))
  refine MemLp.ae_eq ?_ ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr h)
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : z ∈ K
  · simp [hz]
  · simp [hz, chartData, chartWeight_support c hz]

private theorem chartData_estimate :
    Specs.YeChenExp.PotentialModulus.UniformPotentialEstimate
      (fun i : {ν : BoundedCoefficient // ‖ν‖ ≤ 1} × SphereChart =>
        chartData i.2 i.1.1) 1 := by
  apply cauchyPotential_bounded_modulus _ (Metric.closedBall 0 2)
    (isCompact_closedBall _ _)
  · intro i
    exact chartData_aestronglyMeasurable _ _
  · intro i
    exact Filter.Eventually.of_forall fun z hz => by simp [chartData, chartWeight_support i.2 hz]
  · refine ⟨1, zero_le_one, fun i => ?_⟩
    exact (chartData_bound i.2 i.1.1).mono fun z hz => hz.trans i.1.2

private theorem chartPotential_integrable (c : SphereChart) (ν : BoundedCoefficient) (z : ℂ) :
    Integrable (fun w => chartData c ν w * cauchyKernel (z - w)) planeArea := by
  have h := cauchyPotential_bounded_modulus
    (fun _ : Unit => chartData c ν) (Metric.closedBall 0 2) (isCompact_closedBall _ _)
    (fun _ => chartData_aestronglyMeasurable c ν)
    (fun _ => Filter.Eventually.of_forall fun _ hw => by simp [chartData, chartWeight_support c hw])
    ⟨‖ν‖, norm_nonneg _, fun _ => chartData_bound c ν⟩
  exact h.1 () z

private def chartPotential (c : SphereChart) (ν : BoundedCoefficient) : ℂ → ℂ :=
  cauchyPotential (chartData c ν)

private theorem chartPotential_weak (c : SphereChart) (ν : BoundedCoefficient) :
    SobolevOn univ (chartPotential c ν) ∧ HasWeakDbarOn univ (chartPotential c ν) (chartData c ν) := by
  have h := cauchyPotential_weak (chartData c ν) (Metric.closedBall 0 2)
    (chartData_memLp c ν) (isCompact_closedBall _ _)
    (Filter.Eventually.of_forall fun z hz => by simp [chartData, chartWeight_support c hz])
  exact ⟨h.2.1, h.2.2.2⟩


open private ae_inv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

private theorem chartData_add (c : SphereChart) (ν μ : BoundedCoefficient) :
    chartData c (ν + μ) =ᵐ[planeArea] chartData c ν + chartData c μ := by
  have h := Lp.coeFn_add ν μ
  cases c with
  | finite =>
    filter_upwards [h] with z hz
    change _ * (ν + μ) z = _ * ν z + _ * μ z
    rw [hz, Pi.add_apply, mul_add]
  | reciprocal =>
    filter_upwards [ae_inv h] with z hz
    change _ * ((ν + μ) z⁻¹ * _) = _ * (ν z⁻¹ * _) + _ * (μ z⁻¹ * _)
    rw [hz, Pi.add_apply]
    ring

private theorem chartData_smul (c : SphereChart) (a : ℂ) (ν : BoundedCoefficient) :
    chartData c (a • ν) =ᵐ[planeArea] a • chartData c ν := by
  have h := Lp.coeFn_smul a ν
  cases c with
  | finite =>
    filter_upwards [h] with z hz
    change _ * (a • ν) z = a * (_ * ν z)
    rw [hz, Pi.smul_apply, smul_eq_mul]
    ring
  | reciprocal =>
    filter_upwards [ae_inv h] with z hz
    change _ * ((a • ν) z⁻¹ * _) = a * (_ * (ν z⁻¹ * _))
    rw [hz, Pi.smul_apply, smul_eq_mul]
    ring

private def chartPotentialLinear (c : SphereChart) : BoundedCoefficient →ₗ[ℂ] (ℂ → ℂ) where
  toFun := chartPotential c
  map_add' ν μ := by
    funext z
    change (∫ w, chartData c (ν + μ) w * cauchyKernel (z - w) ∂planeArea) =
      (∫ w, chartData c ν w * cauchyKernel (z - w) ∂planeArea) +
        ∫ w, chartData c μ w * cauchyKernel (z - w) ∂planeArea
    rw [← integral_add (chartPotential_integrable c ν z) (chartPotential_integrable c μ z)]
    apply integral_congr_ae
    filter_upwards [chartData_add c ν μ] with w hw
    rw [hw, Pi.add_apply, add_mul]
  map_smul' a ν := by
    funext z
    change (∫ w, chartData c (a • ν) w * cauchyKernel (z - w) ∂planeArea) =
      a * ∫ w, chartData c ν w * cauchyKernel (z - w) ∂planeArea
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [chartData_smul c a ν] with w hw
    rw [hw, Pi.smul_apply, smul_eq_mul, mul_assoc]

private def flipVector (f : ℂ → ℂ) (z : ℂ) : ℂ := -(z ^ 2) * f z⁻¹

private def flipVectorLinear : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun := flipVector
  map_add' f g := by
    funext z
    exact mul_add _ _ _
  map_smul' a f := by
    funext z
    change -(z ^ 2) * (a * f z⁻¹) = a * (-(z ^ 2) * f z⁻¹)
    ring

private def rawVectorOperator : BoundedCoefficient →ₗ[ℂ] VectorCoordinates :=
  (chartPotentialLinear .finite + flipVectorLinear.comp (chartPotentialLinear .reciprocal)).prod
    ((LinearMap.proj (R := ℂ) (0 : ℂ)).comp (chartPotentialLinear .reciprocal))

private theorem rawVector_finite (ν : BoundedCoefficient) :
    vectorInChart .finite (asVectorField (rawVectorOperator ν)) =
      chartPotential .finite ν + flipVector (chartPotential .reciprocal ν) := rfl

private theorem rawVector_reciprocal (ν : BoundedCoefficient) :
    vectorInChart .reciprocal (asVectorField (rawVectorOperator ν)) =
      chartPotential .reciprocal ν + flipVector (chartPotential .finite ν) := by
  funext z
  by_cases hz : z = 0
  · subst z
    change (if (0 : ℂ) = 0 then chartPotential .reciprocal ν 0 else _) =
      chartPotential .reciprocal ν 0 + flipVector (chartPotential .finite ν) 0
    simp [flipVector]
  · change (if z = 0 then _ else -(z ^ 2) *
        (chartPotential .finite ν z⁻¹ + flipVector (chartPotential .reciprocal ν) z⁻¹)) =
      chartPotential .reciprocal ν z + flipVector (chartPotential .finite ν) z
    simp only [ite_eq_right hz, flipVector, inv_inv]
    rw [mul_add]
    have hinv : -(z ^ 2) * -(z⁻¹ ^ 2) = 1 := by
      field_simp
    rw [← mul_assoc, hinv, one_mul, add_comm]


private theorem fixedCoefficient_estimate (c : SphereChart) (ν : BoundedCoefficient) :
    Specs.YeChenExp.PotentialModulus.UniformPotentialEstimate
      (fun _ : Unit => chartData c ν) 1 := by
  exact cauchyPotential_bounded_modulus (fun _ : Unit => chartData c ν)
    (Metric.closedBall 0 2) (isCompact_closedBall _ _)
    (fun _ => chartData_aestronglyMeasurable c ν)
    (fun _ => Filter.Eventually.of_forall fun _ hw => by simp [chartData, chartWeight_support c hw])
    ⟨‖ν‖, norm_nonneg _, fun _ => chartData_bound c ν⟩

private theorem chartPotential_continuous (c : SphereChart) (ν : BoundedCoefficient) :
    Continuous (chartPotential c ν) := by
  obtain ⟨_, B, C, δ, _, _, hδ, _, hmod⟩ := fixedCoefficient_estimate c ν
  let logMod : ℝ → ℝ := fun r => C * (r + |r * Real.log r|)
  have hω : Continuous logMod :=
    (continuous_id.add Real.continuous_mul_log.abs).const_mul C
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨η, hη, hbound⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := 0)) ε hε
  refine ⟨min η δ, lt_min hη hδ, fun w hw => ?_⟩
  by_cases h : w = z
  · simpa [h]
  have hdist : 0 < dist w z := dist_pos.mpr h
  have hb := hmod () w z hdist (lt_of_lt_of_le hw (min_le_right _ _)).le
  have hb' := hbound (x := dist w z)
    (by simpa [Real.dist_eq, abs_of_nonneg hdist.le] using hw.trans_le (min_le_left η δ))
  have hωeq : logMod (dist w z) = C * (dist w z * (1 + |Real.log (dist w z)|)) := by
    dsimp [logMod]
    rw [abs_mul, abs_of_nonneg hdist.le]
    ring
  rw [Real.dist_eq] at hb'
  simp only [logMod, Real.log_zero, mul_zero, abs_zero, add_zero, sub_zero] at hb'
  rw [dist_eq_norm]
  exact (by simpa [chartPotential] using hb : _ ≤ _).trans_lt
    (by
      have hlt : logMod (dist w z) < ε := (le_abs_self _).trans_lt hb'
      rwa [hωeq] at hlt)

private theorem flipVector_continuous {f : ℂ → ℂ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) : Continuous (flipVector f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hc : Continuous (fun r : ℝ => r ^ 2 * B) := (continuous_id.pow 2).mul_const B
    obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    have hn := hbound (x := ‖w‖) (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hw)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, Real.dist_eq, sub_zero] at hn
    have ht : ‖w‖ ^ 2 * ‖f w⁻¹‖ ≤ ‖w‖ ^ 2 * B :=
      mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)
    simpa [flipVector, dist_zero_right, norm_mul] using ht.trans_lt ((le_abs_self _).trans_lt hn)
  · exact ((continuousAt_id.pow 2).neg).mul
      (hf.continuousAt.comp (continuousAt_inv₀ hz))

private theorem rawVector_continuous (ν : BoundedCoefficient) :
    ContinuousSphereVectorField (asVectorField (rawVectorOperator ν)) := by
  have h (c : SphereChart) : Continuous (flipVector (chartPotential c ν)) := by
    obtain ⟨_, B, _, _, _, _, _, hB, _⟩ := fixedCoefficient_estimate c ν
    exact flipVector_continuous (chartPotential_continuous c ν) (hB ())
  intro c
  change Continuous (vectorInChart c (asVectorField (rawVectorOperator ν)))
  cases c with
  | finite => rw [rawVector_finite]; exact (chartPotential_continuous .finite ν).add (h .reciprocal)
  | reciprocal => rw [rawVector_reciprocal]; exact (chartPotential_continuous .reciprocal ν).add (h .finite)



open private integral_test_restrict from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
open private fderiv_apply_zero_off weak_dbar_congr from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

private theorem weak_dbar_restrict_univ {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (h : HasWeakDbarOn univ f g) : HasWeakDbarOn U f g := by
  refine ⟨hU, h.2.1.mono_set (subset_univ _), h.2.2.1.mono_set (subset_univ _), ?_⟩
  intro φ hφ
  have htest := h.2.2.2 φ ⟨hφ.1, hφ.2.1, subset_univ _⟩
  simp only [Measure.restrict_univ] at htest
  have hD : Function.support (fun z => wirtingerBar (fderiv ℝ φ z 1)
      (fderiv ℝ φ z Complex.I)) ⊆ U := by
    intro z hz
    apply hφ.2.2
    by_contra hno
    exact hz (by simp [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar,
      fderiv_apply_zero_off hno])
  rw [integral_test_restrict hU.measurableSet ((subset_tsupport _).trans hφ.2.2)]
  change _ = -(∫ z in U, f z * wirtingerBar (fderiv ℝ φ z 1)
    (fderiv ℝ φ z Complex.I) ∂planeArea)
  rw [integral_test_restrict hU.measurableSet hD]
  exact htest

private theorem chartPotential_holomorphic_outside (c : SphereChart) (ν : BoundedCoefficient) :
    D12Complex.HolomorphicOn (Metric.closedBall (0 : ℂ) 2)ᶜ (chartPotential c ν) := by
  apply Weyl.holomorphic_of_continuous (chartPotential_continuous c ν).continuousOn
  refine weak_dbar_congr
    (weak_dbar_restrict_univ Metric.isClosed_closedBall.isOpen_compl (chartPotential_weak c ν).2)
    (fun _ _ => rfl) ?_
  intro z hz
  simp [chartData, chartWeight_support c hz]

private theorem flipVector_differentiableAt_zero {f : ℂ → ℂ}
    {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    DifferentiableAt ℂ (flipVector f) 0 := by
  apply HasDerivAt.differentiableAt (f' := 0)
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Filter.Tendsto (fun z : ℂ => ‖z‖ * B) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((continuous_norm.mul_const B).continuousAt (x := (0 : ℂ))).tendsto.mono_left
      nhdsWithin_le_nhds)
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  have hs : slope (flipVector f) 0 z = -z * f z⁻¹ := by
    simp [slope_def_module, flipVector, smul_eq_mul]
    field_simp
  rw [hs, norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem flipVector_holomorphic_near_zero (c : SphereChart) (ν : BoundedCoefficient) :
    D12Complex.HolomorphicOn (Metric.ball (0 : ℂ) (1 / 2)) (flipVector (chartPotential c ν)) := by
  refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
  by_cases h : z = 0
  · subst z
    obtain ⟨_, B, _, _, _, _, _, hB, _⟩ := fixedCoefficient_estimate c ν
    exact flipVector_differentiableAt_zero (hB ())
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr h
    have hz' : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hi : z⁻¹ ∈ (Metric.closedBall (0 : ℂ) 2)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
      rw [← one_div, lt_div_iff₀ hnorm]
      linarith
    have hd := (chartPotential_holomorphic_outside c ν).2 _ hi
    exact ((differentiableAt_id.pow 2).neg).mul
      (hd.comp z (hasDerivAt_inv h).differentiableAt)



private def innerBall : Set ℂ := Metric.ball 0 (1 / 2)

private def puncturedPlane : Set ℂ := {0}ᶜ

private def splitBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def splitWeight (z : ℂ) : ℂ := splitBump z

private theorem splitWeight_smooth : ContDiff ℝ ∞ splitWeight :=
  Complex.ofRealCLM.contDiff.comp splitBump.contDiff

private theorem splitWeight_support : tsupport splitWeight ⊆ innerBall := by
  have hincl : tsupport splitWeight ⊆ tsupport splitBump := by
    apply closure_mono
    intro z hz
    contrapose! hz
    simpa [splitWeight, Function.mem_support] using hz
  apply hincl.trans
  rw [splitBump.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [splitBump, innerBall])

private theorem splitComplement_support : tsupport ((1 : ℂ → ℂ) - splitWeight) ⊆ puncturedPlane := by
  have hsub : tsupport ((1 : ℂ → ℂ) - splitWeight) ⊆
      (Metric.ball (0 : ℂ) splitBump.rIn)ᶜ := by
    apply closure_minimal _ Metric.isOpen_ball.isClosed_compl
    intro z hz
    change z ∉ Metric.ball (0 : ℂ) splitBump.rIn
    intro h
    have ho := splitBump.one_of_mem_closedBall (Metric.ball_subset_closedBall h)
    exact hz (by simp [splitWeight, ho])
  intro z hz
  change z ≠ 0
  rintro rfl
  exact hsub hz (Metric.mem_ball_self splitBump.rIn_pos)

private theorem test_split {φ : ℂ → ℂ} (hφ : IsWeakTest univ φ) :
    IsWeakTest innerBall (splitWeight * φ) ∧
    IsWeakTest puncturedPlane ((1 - splitWeight) * φ) := by
  have hc (v : ℂ → ℂ) : HasCompactSupport (v * φ) :=
    hφ.2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  exact ⟨⟨splitWeight_smooth.mul hφ.1, hc _, tsupport_mul_subset_left.trans splitWeight_support⟩,
    ⟨(contDiff_const.sub splitWeight_smooth).mul hφ.1, hc _,
      tsupport_mul_subset_left.trans splitComplement_support⟩⟩

private def testDbar (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  wirtingerBar (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I)

private theorem testDbar_support (φ : ℂ → ℂ) : Function.support (testDbar φ) ⊆ tsupport φ := by
  intro z hz
  by_contra hno
  exact hz (by simp [testDbar, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar,
    fderiv_apply_zero_off hno])

private theorem testDbar_add {φ ψ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    testDbar (φ + ψ) = testDbar φ + testDbar ψ := by
  funext z
  have h := ((hφ.differentiable (by simp) z).hasFDerivAt.add
    (hψ.differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [testDbar, h, _root_.add_apply, Pi.add_apply,
    wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
  ring

private theorem testDbar_integrable {f φ : ℂ → ℂ}
    (hf : LocallyIntegrable f planeArea) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z => f z * testDbar φ z) planeArea :=
  integrable_test hf (continuous_differential Complex.I hφ) (compact_differential Complex.I hφc)

private theorem weak_dbar_pairing_unrestricted {U : Set ℂ} {f g φ : ℂ → ℂ}
    (h : HasWeakDbarOn U f g) (hφ : IsWeakTest U φ) :
    (∫ z, g z * φ z ∂planeArea) = -(∫ z, f z * testDbar φ z ∂planeArea) := by
  have hp := h.2.2.2 φ hφ
  change (∫ z in U, g z * φ z ∂planeArea) = -(∫ z in U, f z * testDbar φ z ∂planeArea) at hp
  rw [integral_test_restrict h.1.measurableSet ((subset_tsupport _).trans hφ.2.2),
    integral_test_restrict h.1.measurableSet ((testDbar_support _).trans hφ.2.2)] at hp
  exact hp

private theorem weak_dbar_glue {f g : ℂ → ℂ}
    (hf : LocallyIntegrable f planeArea) (hg : LocallyIntegrable g planeArea)
    (h₀ : HasWeakDbarOn innerBall f g) (h₁ : HasWeakDbarOn puncturedPlane f g) :
    HasWeakDbarOn univ f g := by
  refine ⟨isOpen_univ, locallyIntegrableOn_univ.mpr hf, locallyIntegrableOn_univ.mpr hg, ?_⟩
  intro φ hφ
  let φ₀ : ℂ → ℂ := splitWeight * φ
  let φ₁ : ℂ → ℂ := (1 - splitWeight) * φ
  obtain ⟨hφ₀, hφ₁⟩ := test_split hφ
  have heq : φ = φ₀ + φ₁ := by
    funext z
    change φ z = splitWeight z * φ z + (1 - splitWeight z) * φ z
    ring
  have h₀p := weak_dbar_pairing_unrestricted h₀ hφ₀
  have h₁p := weak_dbar_pairing_unrestricted h₁ hφ₁
  simp only [Measure.restrict_univ]
  change (∫ z, g z * φ z ∂planeArea) = -(∫ z, f z * testDbar φ z ∂planeArea)
  rw [heq, testDbar_add hφ₀.1 hφ₁.1]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (integrable_test hg hφ₀.1.continuous hφ₀.2.1)
      (integrable_test hg hφ₁.1.continuous hφ₁.2.1),
    integral_add (testDbar_integrable hf hφ₀.1 hφ₀.2.1)
      (testDbar_integrable hf hφ₁.1 hφ₁.2.1), h₀p, h₁p, neg_add]



open private classical_dbar_pairing holomorphic_smooth_complex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

private theorem holomorphic_weak_dbar {U : Set ℂ} {f : ℂ → ℂ}
    (hf : D12Complex.HolomorphicOn U f) : HasWeakDbarOn U f 0 := by
  have hfs := (holomorphic_smooth_complex hf).restrict_scalars ℝ
  refine ⟨hf.1, hfs.continuousOn.locallyIntegrableOn hf.1.measurableSet,
    locallyIntegrableOn_zero, ?_⟩
  intro φ hφ
  have hp := classical_dbar_pairing hf.1 hfs hφ
  have hd (z : ℂ) (hz : z ∈ tsupport φ) :
      wirtingerBar (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I) = 0 := by
    have hh : HasFDerivAt f _ z :=
      (hf.2 z (hφ.2.2 hz)).hasDerivAt.restrictScalars (𝕜 := ℝ)
    rw [hh.fderiv]
    change (1 * deriv f z + Complex.I * (Complex.I * deriv f z)) / 2 = 0
    rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    ring
  change (∫ z in tsupport φ, wirtingerBar (fderiv ℝ f z 1)
    (fderiv ℝ f z Complex.I) * φ z ∂planeArea) =
      -(∫ z in tsupport φ, f z * testDbar φ z ∂planeArea) at hp
  have hz : (∫ z in tsupport φ, wirtingerBar (fderiv ℝ f z 1)
      (fderiv ℝ f z Complex.I) * φ z ∂planeArea) =
      ∫ z in tsupport φ, (0 : ℂ) ∂planeArea := by
    exact setIntegral_congr_fun hφ.2.1.measurableSet (fun z hz => by rw [hd z hz, zero_mul])
  rw [hz, integral_zero] at hp
  change (∫ z in U, (0 : ℂ) * φ z ∂planeArea) = -(∫ z in U, f z * testDbar φ z ∂planeArea)
  rw [integral_test_restrict hf.1.measurableSet ((testDbar_support _).trans hφ.2.2),
    ← integral_test_restrict hφ.2.1.measurableSet (testDbar_support _)]
  simpa using hp

private def flipData (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else beltramiInChart .reciprocal g z

open private ae_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

private theorem flipData_ae (g : ℂ → ℂ) :
    flipData g =ᵐ[planeArea] beltramiInChart .reciprocal g :=
  ae_ne_zero.mono fun z hz => by simp [flipData, hz]

private theorem flipData_locallyIntegrable (c : SphereChart) (ν : BoundedCoefficient) :
    LocallyIntegrable (flipData (chartData c ν)) planeArea := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hKfin : IsFiniteMeasure (planeArea.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hm : AEMeasurable (flipData (chartData c ν)) planeArea :=
    ((beltrami_chart_measurable .reciprocal _).mpr
      (chartData_aestronglyMeasurable c ν).aemeasurable).congr (flipData_ae _).symm
  have hb : ∀ᵐ z ∂planeArea, ‖flipData (chartData c ν) z‖ ≤ ‖ν‖ := by
    filter_upwards [(beltrami_chart_bound .reciprocal (chartData c ν) ‖ν‖).mpr
      (chartData_bound c ν), flipData_ae (chartData c ν)] with z hz he
    exact he ▸ hz
  exact Integrable.of_bound hm.aestronglyMeasurable.restrict ‖ν‖ (ae_restrict_of_ae hb)

private theorem flipPotential_weak (c : SphereChart) (ν : BoundedCoefficient) :
    HasWeakDbarOn univ (flipVector (chartPotential c ν)) (flipData (chartData c ν)) := by
  let f := chartPotential c ν
  have hcont := chartPotential_continuous c ν
  have hflip : Continuous (flipVector f) := by
    obtain ⟨_, B, _, _, _, _, _, hB, _⟩ := fixedCoefficient_estimate c ν
    exact flipVector_continuous hcont (hB ())
  apply weak_dbar_glue hflip.locallyIntegrable (flipData_locallyIntegrable c ν)
  · refine weak_dbar_congr (holomorphic_weak_dbar (flipVector_holomorphic_near_zero c ν))
      (fun _ _ => rfl) ?_
    intro z hz
    by_cases hn : z = 0
    · simp [flipData, hn]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hn
      have hz' : ‖z‖ < 1 / 2 := by simpa [innerBall, Metric.mem_ball, dist_zero_right] using hz
      have hi : z⁻¹ ∉ Metric.closedBall (0 : ℂ) 2 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
        rw [← one_div, lt_div_iff₀ hzn]
        linarith
      simp [flipData, hn, reciprocal_beltrami (chartData c ν) z hn, chartData,
        chartWeight_support c hi]
  · have h := WeakCoordinates.weak_sphere_vector_overlap ⟨f, 0⟩
      (chartData c ν) hcont (chartPotential_weak c ν).2
    refine weak_dbar_congr h ?_ ?_
    · intro z hz
      have hn : z ≠ 0 := hz
      simp [Specs.YeChenExp.WeakData.vectorInChart, flipVector, hn]
    · intro z hz
      have hn : z ≠ 0 := hz
      simp [flipData, hn]



private theorem weak_dbar_add_univ {f g a b : ℂ → ℂ}
    (hf : HasWeakDbarOn univ f a) (hg : HasWeakDbarOn univ g b) :
    HasWeakDbarOn univ (f + g) (a + b) := by
  refine ⟨isOpen_univ, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, ?_⟩
  intro φ hφ
  have testInt {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    integrable_test (locallyIntegrableOn_univ.mp hv) hφ.1.continuous hφ.2.1
  have dbarInt {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    testDbar_integrable (locallyIntegrableOn_univ.mp hv) hφ.1 hφ.2.1
  simp only [Measure.restrict_univ]
  change (∫ z, (a + b) z * φ z ∂planeArea) =
    -(∫ z, (f + g) z * testDbar φ z ∂planeArea)
  simp_rw [Pi.add_apply, add_mul]
  rw [integral_add (testInt hf.2.2.1) (testInt hg.2.2.1),
    integral_add (dbarInt hf.2.1) (dbarInt hg.2.1),
    weak_dbar_pairing_unrestricted hf hφ, weak_dbar_pairing_unrestricted hg hφ, neg_add]

private theorem weak_dbar_ae_rhs {f g g' : ℂ → ℂ} (h : HasWeakDbarOn univ f g)
    (he : g =ᵐ[planeArea] g') : HasWeakDbarOn univ f g' := by
  refine ⟨isOpen_univ, h.2.1, h.2.2.1.congr (ae_restrict_of_ae he), ?_⟩
  intro φ hφ
  simp only [Measure.restrict_univ]
  change (∫ z, (g' * φ) z ∂planeArea) = -(∫ z, f z * testDbar φ z ∂planeArea)
  rw [← integral_congr_ae (he.mul (Filter.EventuallyEq.rfl (f := φ)))]
  exact weak_dbar_pairing_unrestricted h hφ

private theorem double_reciprocal (g : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    beltramiInChart .reciprocal (beltramiInChart .reciprocal g) z = g z := by
  let j : ℂ → ℂ := fun z => z⁻¹
  have hj : j ∘ j = id := funext inv_inv
  have hn (t : ℂ) (ht : t ≠ 0) : -(t ^ 2)⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ ht))
  have h := beltrami_pullback_comp j j g z _ _ (hasDerivAt_inv hz)
    (hasDerivAt_inv (inv_ne_zero hz)) (hn z hz) (hn z⁻¹ (inv_ne_zero hz))
  change Specs.YeChenExp.Field.pullback (j ∘ j) g z =
    beltramiInChart .reciprocal (beltramiInChart .reciprocal g) z at h
  rw [← h, hj]
  simp [Specs.YeChenExp.Field.pullback]

private theorem reciprocal_formula (g : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    beltramiInChart .reciprocal g z =
      g z⁻¹ * (starRingEnd ℂ (reciprocalDerivative z) / reciprocalDerivative z) :=
  reciprocal_beltrami g z hz

private theorem flip_chartData_finite (ν : BoundedCoefficient) {z : ℂ} (hz : z ≠ 0) :
    flipData (chartData .reciprocal ν) z =
      (1 - (chartWeight .finite z : ℂ)) * ν z := by
  rw [flipData, ite_eq_right hz]
  rw [reciprocal_formula (chartData .reciprocal ν) z hz]
  have hphase := double_reciprocal (ν : ℂ → ℂ) hz
  rw [reciprocal_formula _ z hz] at hphase
  rw [chartData, mul_assoc, hphase]
  simp [chartWeight, inv_ne_zero hz]

private theorem flip_chartData_reciprocal (ν : BoundedCoefficient) {z : ℂ} (hz : z ≠ 0) :
    flipData (chartData .finite ν) z =
      (1 - (chartWeight .reciprocal z : ℂ)) * beltramiInChart .reciprocal (ν : ℂ → ℂ) z := by
  rw [flipData, ite_eq_right hz, reciprocal_formula (chartData .finite ν) z hz,
    reciprocal_formula (ν : ℂ → ℂ) z hz, chartData, mul_assoc]
  simp [chartWeight, hz, beltramiInChart, Specs.YeChenExp.WeakData.beltramiInChart]

private theorem rawVector_dbar (ν : BoundedCoefficient) :
    VectorDbarEquation (asVectorField (rawVectorOperator ν)) (ν : ℂ → ℂ) := by
  intro c
  change HasWeakDbarOn univ (vectorInChart c (asVectorField (rawVectorOperator ν)))
    (beltramiInChart c (ν : ℂ → ℂ))
  cases c with
  | finite =>
    rw [rawVector_finite]
    apply weak_dbar_ae_rhs (weak_dbar_add_univ (chartPotential_weak .finite ν).2
      (flipPotential_weak .reciprocal ν))
    filter_upwards [ae_ne_zero] with z hz
    rw [Pi.add_apply, flip_chartData_finite ν hz, chartData]
    change _ * ν z + (1 - _) * ν z = ν z
    ring
  | reciprocal =>
    rw [rawVector_reciprocal]
    apply weak_dbar_ae_rhs (weak_dbar_add_univ (chartPotential_weak .reciprocal ν).2
      (flipPotential_weak .finite ν))
    filter_upwards [ae_ne_zero] with z hz
    rw [Pi.add_apply, flip_chartData_reciprocal ν hz, chartData]
    ring



open private classical_partial_pairing locallyL2_locallyIntegrable continuousOn_memLp_top
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
open private continuous_column compact_column from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak

private theorem column_support (φ : ℂ → ℂ) (e : ℂ) :
    Function.support (fun z => fderiv ℝ φ z e) ⊆ tsupport φ :=
  by
    intro z hz
    by_contra hn
    exact hz (fderiv_apply_zero_off hn e)

private theorem smooth_locallyL2 {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f U) : LocallyL2On U f := by
  intro K hK hKU
  have : IsFiniteMeasure (planeArea.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (continuousOn_memLp_top hK (hf.mono hKU)).mono_exponent le_top

private theorem smooth_weakGradient {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    HasWeakGradientOn U f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) := by
  have hfv := smooth_locallyL2 hf.continuousOn
  have hfe (e : ℂ) : LocallyL2On U (fun z => fderiv ℝ f z e) :=
    smooth_locallyL2 ((hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const)
  have hp (e : ℂ) : HasWeakPartialOn U e f (fun z => fderiv ℝ f z e) := by
    refine ⟨hU, locallyL2_locallyIntegrable hU hfv, locallyL2_locallyIntegrable hU (hfe e), ?_⟩
    intro φ hφ
    rw [integral_test_restrict hU.measurableSet ((subset_tsupport _).trans hφ.2.2),
      integral_test_restrict hU.measurableSet ((column_support _ _).trans hφ.2.2),
      ← integral_test_restrict hφ.2.1.measurableSet (subset_tsupport _),
      ← integral_test_restrict hφ.2.1.measurableSet (column_support _ _)]
    exact classical_partial_pairing e hU hf hφ
  exact ⟨hfv, hfe 1, hfe Complex.I, hp 1, hp Complex.I⟩

private theorem weakGradient_restrict {U : Set ℂ} {f dx dy : ℂ → ℂ}
    (hU : IsOpen U) (h : HasWeakGradientOn univ f dx dy) :
    HasWeakGradientOn U f dx dy := by
  have l2 {v : ℂ → ℂ} (hv : LocallyL2On univ v) : LocallyL2On U v :=
    fun K hK _ => hv K hK (subset_univ _)
  have hp {v : ℂ → ℂ} {e : ℂ} (hv : HasWeakPartialOn univ e f v) :
      HasWeakPartialOn U e f v := by
    refine ⟨hU, hv.2.1.mono_set (subset_univ _), hv.2.2.1.mono_set (subset_univ _), ?_⟩
    intro φ hφ
    have hp := hv.2.2.2 φ ⟨hφ.1, hφ.2.1, subset_univ _⟩
    simp only [Measure.restrict_univ] at hp
    rw [integral_test_restrict hU.measurableSet ((subset_tsupport _).trans hφ.2.2),
      integral_test_restrict hU.measurableSet ((column_support _ _).trans hφ.2.2)]
    exact hp
  exact ⟨l2 h.1, l2 h.2.1, l2 h.2.2.1, hp h.2.2.2.1, hp h.2.2.2.2⟩

private theorem puncturedPlane_open : IsOpen puncturedPlane := isOpen_compl_singleton

private def inversionPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := puncturedPlane
  target := puncturedPlane
  map_source' := fun _ hz => inv_ne_zero hz
  map_target' := fun _ hz => inv_ne_zero hz
  left_inv' := fun z _ => inv_inv z
  right_inv' := fun z _ => inv_inv z
  continuousOn_toFun := continuousOn_id.inv₀ (fun _ hz => hz)
  continuousOn_invFun := continuousOn_id.inv₀ (fun _ hz => hz)
  open_source := puncturedPlane_open
  open_target := puncturedPlane_open

private theorem flipPotential_sobolev_punctured (c : SphereChart) (ν : BoundedCoefficient) :
    SobolevOn puncturedPlane (flipVector (chartPotential c ν)) := by
  let j := inversionPartialHomeomorph
  have hj : ContDiffOn ℝ ∞ j j.source :=
    contDiffOn_id.inv (fun z hz => show z ≠ 0 from hz)
  have hj' : ContDiffOn ℝ ∞ j.symm j.target :=
    contDiffOn_id.inv (fun z hz => show z ≠ 0 from hz)
  have hcont := chartPotential_continuous c ν
  obtain ⟨dx, dy, hgrad⟩ := (chartPotential_weak c ν).1
  have hchain := WeakCoordinates.weak_source_chain j hj hj' hcont.continuousOn
    (weakGradient_restrict j.open_target hgrad)
  have hsm : ContDiffOn ℝ ∞ (fun z : ℂ => -(z ^ 2)) puncturedPlane :=
    (contDiff_id.pow 2).neg.contDiffOn
  have h := WeakCoordinates.weak_product hsm.continuousOn
    (hcont.continuousOn.comp j.continuousOn j.mapsTo) (smooth_weakGradient puncturedPlane_open hsm) hchain
  exact ⟨_, _, h⟩

private theorem integrable_local_test {U : Set ℂ} {g φ : ℂ → ℂ}
    (hU : IsOpen U) (hg : LocallyIntegrableOn g U planeArea) (hφ : IsWeakTest U φ) :
    Integrable (fun z => g z * φ z) planeArea := by
  have hmul := hg.continuousOn_mul hφ.1.continuous.continuousOn hU.isLocallyClosed
  have hi := ((hmul.mono_set hφ.2.2).integrableOn_isCompact hφ.2.1).integrable_of_forall_notMem_eq_zero
    (fun z hz => by simp [show φ z = 0 from Function.notMem_support.mp (fun h => hz (subset_tsupport _ h))])
  simpa only [mul_comm] using hi

private theorem locallyL2_weight {U : Set ℂ} {g w : ℂ → ℂ}
    (hg : LocallyL2On U g) (hw : Continuous w) (hsub : tsupport w ⊆ U) :
    LocallyL2On univ (w * g) := by
  intro K hK _
  let L := K ∩ tsupport w
  have hL : IsCompact L := hK.inter_right (isClosed_tsupport _)
  have hLU : L ⊆ U := fun _ h => hsub h.2
  have hLp : MemLp (w * g) 2 (planeArea.restrict L) :=
    (continuousOn_memLp_top hL hw.continuousOn).mul (hg L hL hLU)
  have hm : MeasurableSet (tsupport w) := (isClosed_tsupport _).measurableSet
  rw [show L = tsupport w ∩ K from inter_comm _ _,
    ← Measure.restrict_restrict hm] at hLp
  refine MemLp.ae_eq (Filter.Eventually.of_forall fun z => ?_)
    ((memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hLp)
  by_cases hz : z ∈ tsupport w
  · simp [hz]
  · simp [hz, show w z = 0 from Function.notMem_support.mp (fun h => hz (subset_tsupport _ h))]

private theorem weak_partial_pairing_unrestricted {U : Set ℂ} {e : ℂ} {f g φ : ℂ → ℂ}
    (h : HasWeakPartialOn U e f g) (hφ : IsWeakTest U φ) :
    (∫ z, g z * φ z ∂planeArea) = -(∫ z, f z * fderiv ℝ φ z e ∂planeArea) := by
  have hp := h.2.2.2 φ hφ
  rw [integral_test_restrict h.1.measurableSet ((subset_tsupport _).trans hφ.2.2),
    integral_test_restrict h.1.measurableSet ((column_support _ _).trans hφ.2.2)] at hp
  exact hp

private def patchDerivative (g₀ g₁ : ℂ → ℂ) : ℂ → ℂ :=
  splitWeight * g₀ + (1 - splitWeight) * g₁

private theorem patch_locallyL2 {g₀ g₁ : ℂ → ℂ} (h₀ : LocallyL2On innerBall g₀)
    (h₁ : LocallyL2On puncturedPlane g₁) : LocallyL2On univ (patchDerivative g₀ g₁) :=
  fun K hK hKU =>
    (locallyL2_weight h₀ splitWeight_smooth.continuous splitWeight_support K hK hKU).add
      (locallyL2_weight h₁ (continuous_const.sub splitWeight_smooth.continuous)
        splitComplement_support K hK hKU)

private theorem weak_partial_glue {f g₀ g₁ : ℂ → ℂ} {e : ℂ}
    (hf : LocallyIntegrable f planeArea)
    (hg : LocallyIntegrableOn (patchDerivative g₀ g₁) univ planeArea)
    (h₀ : HasWeakPartialOn innerBall e f g₀) (h₁ : HasWeakPartialOn puncturedPlane e f g₁) :
    HasWeakPartialOn univ e f (patchDerivative g₀ g₁) := by
  refine ⟨isOpen_univ, locallyIntegrableOn_univ.mpr hf, hg, ?_⟩
  intro φ hφ
  let φ₀ : ℂ → ℂ := splitWeight * φ
  let φ₁ : ℂ → ℂ := (1 - splitWeight) * φ
  obtain ⟨hφ₀, hφ₁⟩ := test_split hφ
  have heq : φ = φ₀ + φ₁ := by
    funext z
    change φ z = splitWeight z * φ z + (1 - splitWeight z) * φ z
    ring
  have hder (z : ℂ) : fderiv ℝ φ z = fderiv ℝ φ₀ z + fderiv ℝ φ₁ z := by
    rw [heq]
    exact ((hφ₀.1.differentiable (by simp) z).hasFDerivAt.add
      (hφ₁.1.differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [Measure.restrict_univ]
  calc
    _ = ∫ z, g₀ z * φ₀ z + g₁ z * φ₁ z ∂planeArea := by
      congr 1
      funext z
      change (splitWeight z * g₀ z + (1 - splitWeight z) * g₁ z) * φ z =
        g₀ z * (splitWeight z * φ z) + g₁ z * ((1 - splitWeight z) * φ z)
      ring
    _ = _ := by
      rw [integral_add (integrable_local_test h₀.1 h₀.2.2.1 hφ₀)
        (integrable_local_test h₁.1 h₁.2.2.1 hφ₁),
        weak_partial_pairing_unrestricted h₀ hφ₀, weak_partial_pairing_unrestricted h₁ hφ₁]
      have hi {ψ : ℂ → ℂ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
          Integrable (fun z => f z * fderiv ℝ ψ z e) planeArea :=
        integrable_test hf (continuous_column e hs) (compact_column e hc)
      simp_rw [hder, _root_.add_apply, mul_add]
      rw [integral_add (hi hφ₀.1 hφ₀.2.1) (hi hφ₁.1 hφ₁.2.1), neg_add]

private theorem flipPotential_sobolev (c : SphereChart) (ν : BoundedCoefficient) :
    SobolevOn univ (flipVector (chartPotential c ν)) := by
  let f := flipVector (chartPotential c ν)
  have hf : Continuous f := by
    obtain ⟨_, B, _, _, _, _, _, hB, _⟩ := fixedCoefficient_estimate c ν
    exact flipVector_continuous (chartPotential_continuous c ν) (hB ())
  obtain ⟨dx₁, dy₁, h₁⟩ := flipPotential_sobolev_punctured c ν
  have h₀ := smooth_weakGradient Metric.isOpen_ball
    ((holomorphic_smooth_complex (flipVector_holomorphic_near_zero c ν)).restrict_scalars ℝ)
  have hx := patch_locallyL2 h₀.2.1 h₁.2.1
  have hy := patch_locallyL2 h₀.2.2.1 h₁.2.2.1
  exact ⟨_, _, smooth_locallyL2 hf.continuousOn, hx, hy,
    weak_partial_glue hf.locallyIntegrable (locallyL2_locallyIntegrable isOpen_univ hx)
      h₀.2.2.2.1 h₁.2.2.2.1,
    weak_partial_glue hf.locallyIntegrable (locallyL2_locallyIntegrable isOpen_univ hy)
      h₀.2.2.2.2 h₁.2.2.2.2⟩



private theorem sobolev_add_univ {f g : ℂ → ℂ}
    (hf : SobolevOn univ f) (hg : SobolevOn univ g) : SobolevOn univ (f + g) := by
  obtain ⟨fx, fy, hf₁, hfx, hfy, hfx', hfy'⟩ := hf
  obtain ⟨gx, gy, hg₁, hgx, hgy, hgx', hgy'⟩ := hg
  have hl2 {u v : ℂ → ℂ} (hu : LocallyL2On univ u) (hv : LocallyL2On univ v) :
      LocallyL2On univ (u + v) := fun K hK hKU => (hu K hK hKU).add (hv K hK hKU)
  have hp {e : ℂ} {a b : ℂ → ℂ} (ha : HasWeakPartialOn univ e f a)
      (hb : HasWeakPartialOn univ e g b) : HasWeakPartialOn univ e (f + g) (a + b) := by
    refine ⟨isOpen_univ, ha.2.1.add hb.2.1, ha.2.2.1.add hb.2.2.1, ?_⟩
    intro φ hφ
    have testInt {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
      integrable_test (locallyIntegrableOn_univ.mp hv) hφ.1.continuous hφ.2.1
    have partInt {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :
        Integrable (fun z => v z * fderiv ℝ φ z e) planeArea :=
      integrable_test (locallyIntegrableOn_univ.mp hv)
        (continuous_column e hφ.1) (compact_column e hφ.2.1)
    simp only [Measure.restrict_univ]
    simp_rw [Pi.add_apply, add_mul]
    rw [integral_add (testInt ha.2.2.1) (testInt hb.2.2.1),
      integral_add (partInt ha.2.1) (partInt hb.2.1),
      weak_partial_pairing_unrestricted ha hφ, weak_partial_pairing_unrestricted hb hφ, neg_add]
  exact ⟨fx + gx, fy + gy, hl2 hf₁ hg₁, hl2 hfx hgx, hl2 hfy hgy, hp hfx' hgx', hp hfy' hgy'⟩

private theorem rawVector_sobolev (ν : BoundedCoefficient) :
    SobolevSphereVectorField (asVectorField (rawVectorOperator ν)) := by
  intro c
  change SobolevOn univ (vectorInChart c (asVectorField (rawVectorOperator ν)))
  cases c with
  | finite =>
    rw [rawVector_finite]
    exact sobolev_add_univ (chartPotential_weak .finite ν).1 (flipPotential_sobolev .reciprocal ν)
  | reciprocal =>
    rw [rawVector_reciprocal]
    exact sobolev_add_univ (chartPotential_weak .reciprocal ν).1 (flipPotential_sobolev .finite ν)

private theorem normalizationMark_ne_zero : normalizationMark ≠ 0 :=
  mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
    Complex.I_ne_zero

private def interpolationSlope (p : VectorCoordinates) : ℂ :=
  (p.1 normalizationMark - p.1 0 + p.2 * normalizationMark ^ 2) / normalizationMark

private def interpolationField : VectorCoordinates →ₗ[ℂ] VectorCoordinates where
  toFun p := (fun z => p.1 0 + interpolationSlope p * z - p.2 * z ^ 2, p.2)
  map_add' p q := by
    apply Prod.ext
    · funext z
      change (p.1 0 + q.1 0) + interpolationSlope (p + q) * z -
          (p.2 + q.2) * z ^ 2 =
        (p.1 0 + interpolationSlope p * z - p.2 * z ^ 2) +
          (q.1 0 + interpolationSlope q * z - q.2 * z ^ 2)
      simp only [interpolationSlope, Prod.fst_add, Prod.snd_add, Pi.add_apply, div_eq_mul_inv]
      ring
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · funext z
      change a * p.1 0 + interpolationSlope (a • p) * z - a * p.2 * z ^ 2 =
        a * (p.1 0 + interpolationSlope p * z - p.2 * z ^ 2)
      simp only [interpolationSlope, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        div_eq_mul_inv]
      ring
    · rfl

private theorem interpolated_chart_finite (p : VectorCoordinates) :
    vectorInChart .finite (asVectorField (interpolationField p)) =
      fun z => p.1 0 + interpolationSlope p * z - p.2 * z ^ 2 := rfl

private theorem interpolated_chart_reciprocal (p : VectorCoordinates) :
    vectorInChart .reciprocal (asVectorField (interpolationField p)) =
      fun z => p.2 - interpolationSlope p * z - p.1 0 * z ^ 2 := by
  funext z
  by_cases hz : z = 0
  · subst z
    change (if (0 : ℂ) = 0 then p.2 else _) = _
    simp
  · change (if z = 0 then p.2 else -(z ^ 2) *
        (p.1 0 + interpolationSlope p * z⁻¹ - p.2 * z⁻¹ ^ 2)) = _
    rw [ite_eq_right hz]
    field_simp
    ring

private theorem interpolation_holomorphic (p : VectorCoordinates) (c : SphereChart) :
    D12Complex.HolomorphicOn univ (vectorInChart c (asVectorField (interpolationField p))) := by
  refine ⟨isOpen_univ, fun z _ => ?_⟩
  cases c with
  | finite =>
    change DifferentiableAt ℂ (vectorInChart .finite (asVectorField (interpolationField p))) z
    rw [interpolated_chart_finite]
    fun_prop
  | reciprocal =>
    change DifferentiableAt ℂ (vectorInChart .reciprocal (asVectorField (interpolationField p))) z
    rw [interpolated_chart_reciprocal]
    fun_prop

private def normalizedVectorOperator : BoundedCoefficient →ₗ[ℂ] VectorCoordinates :=
  rawVectorOperator - interpolationField.comp rawVectorOperator

private theorem normalizedVectorOperator_normalized (ν : BoundedCoefficient) :
    NormalizedVectorField (asVectorField (normalizedVectorOperator ν)) := by
  let p := rawVectorOperator ν
  change p.1 0 - (p.1 0 + interpolationSlope p * 0 - p.2 * 0 ^ 2) = 0 ∧
    p.1 normalizationMark - (p.1 0 + interpolationSlope p * normalizationMark -
      p.2 * normalizationMark ^ 2) = 0 ∧ p.2 - p.2 = 0
  refine ⟨by simp, ?_, sub_self _⟩
  rw [interpolationSlope, div_mul_cancel₀ _ normalizationMark_ne_zero]
  ring

private theorem normalized_chart (c : SphereChart) (ν : BoundedCoefficient) :
    vectorInChart c (asVectorField (normalizedVectorOperator ν)) =
      vectorInChart c (asVectorField (rawVectorOperator ν)) -
        vectorInChart c (asVectorField (interpolationField (rawVectorOperator ν))) :=
  vectorInChart_sub c (asVectorField (rawVectorOperator ν))
    (asVectorField (interpolationField (rawVectorOperator ν)))

private theorem normalizedVector_continuous (ν : BoundedCoefficient) :
    ContinuousSphereVectorField (asVectorField (normalizedVectorOperator ν)) := by
  intro c
  change Continuous (vectorInChart c (asVectorField (normalizedVectorOperator ν)))
  rw [normalized_chart]
  exact (rawVector_continuous ν c).sub
    (continuousOn_univ.mp fun z hz => ((interpolation_holomorphic _ c).2 z hz).continuousAt.continuousWithinAt)

private theorem normalizedVector_dbar (ν : BoundedCoefficient) :
    VectorDbarEquation (asVectorField (normalizedVectorOperator ν)) (ν : ℂ → ℂ) := by
  intro c
  change HasWeakDbarOn univ (vectorInChart c (asVectorField (normalizedVectorOperator ν)))
    (beltramiInChart c (ν : ℂ → ℂ))
  rw [normalized_chart]
  simpa only [sub_zero] using
    weak_dbar_sub_univ (rawVector_dbar ν c) (holomorphic_weak_dbar (interpolation_holomorphic _ c))

private theorem normalizedVector_sobolev (ν : BoundedCoefficient) :
    SobolevSphereVectorField (asVectorField (normalizedVectorOperator ν)) := by
  intro c
  change SobolevOn univ (vectorInChart c (asVectorField (normalizedVectorOperator ν)))
  rw [normalized_chart, sub_eq_add_neg]
  have h := smooth_weakGradient isOpen_univ
    (((holomorphic_smooth_complex (interpolation_holomorphic (rawVectorOperator ν) c)).restrict_scalars ℝ).neg)
  exact sobolev_add_univ (rawVector_sobolev ν c) ⟨_, _, h⟩



private def logModulus (s : ℝ) : ℝ := s * (1 + |Real.log s|)

private theorem le_logModulus {s : ℝ} (hs : 0 ≤ s) : s ≤ logModulus s :=
  le_mul_of_one_le_right hs (by linarith [abs_nonneg (Real.log s)])

private theorem logModulus_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hle : t ≤ 64 * s) (hsmall : 64 * s ≤ 1) :
    logModulus t ≤ 64 * logModulus s := by
  let u := 64 * s
  have hu : 0 < u := by dsimp [u]; positivity
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le hsmall
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht.le (hle.trans hsmall)
  have hs₁ : s ≤ 1 := by linarith
  have hlogs : Real.log s ≤ 0 := Real.log_nonpos hs.le hs₁
  have hlogratio := Real.log_le_sub_one_of_pos (div_pos hu ht)
  rw [Real.log_div hu.ne' ht.ne'] at hlogratio
  have hmul := mul_le_mul_of_nonneg_left hlogratio ht.le
  have hh : t * (u / t - 1) = u - t := by field_simp
  rw [hh] at hmul
  have hmono : logModulus t ≤ logModulus u := by
    unfold logModulus
    rw [abs_of_nonpos hlogt, abs_of_nonpos hlog]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show t ≤ u from hle)) (neg_nonneg.mpr hlog)]
  refine hmono.trans ?_
  unfold logModulus
  rw [abs_of_nonpos hlog, abs_of_nonpos hlogs]
  have hlogcompare : Real.log s ≤ Real.log u :=
    Real.log_le_log hs (by dsimp [u]; linarith)
  dsimp [u]
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hlogcompare)]

private theorem near_zero_tail_lipschitz {f : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, ‖f z‖ ≤ B)
    (hhol : D12Complex.HolomorphicOn innerBall (flipVector f))
    {z w : ℂ} (hz : ‖z‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 4) :
    ‖flipVector f z - flipVector f w‖ ≤ 8 * B * dist z w := by
  let K := Metric.closedBall (0 : ℂ) (1 / 4)
  have hKsub : K ⊆ innerBall := Metric.closedBall_subset_ball (by norm_num)
  have hclose (p : ℂ) (hp : p ∈ K) : Metric.closedBall p (1 / 8) ⊆ innerBall := by
    intro x hx
    have ht := dist_triangle x p 0
    have hx' := Metric.mem_closedBall.mp hx
    have hp' := Metric.mem_closedBall.mp hp
    exact Metric.mem_ball.mpr (by linarith)
  have hb' (p : ℂ) (hp : p ∈ K) : ‖fderiv ℂ (flipVector f) p‖ ≤ 8 * B := by
    rw [← norm_deriv_eq_norm_fderiv]
    have hd : DiffContOnCl ℂ (flipVector f) (Metric.ball p (1 / 8)) := by
      exact DifferentiableOn.diffContOnCl_ball
        (fun x hx => (hhol.2 x hx).differentiableWithinAt) (hclose p hp)
    have hD := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
      hd (C := B) (fun x hx => by
        have hxn : ‖x‖ < 1 / 2 :=
          by simpa [innerBall, Metric.mem_ball, dist_zero_right] using
            hclose p hp (Metric.sphere_subset_closedBall hx)
        rw [flipVector, norm_mul, norm_neg, norm_pow]
        calc
          _ ≤ ‖x‖ ^ 2 * B := mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)
          _ ≤ B := mul_le_of_le_one_left hB (by nlinarith [norm_nonneg x]))
    convert hD using 1
    ring
  rw [dist_eq_norm]
  exact (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => hhol.2 p (hKsub hp)) hb'
    (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hw)
    (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz)

private theorem norm_sub_sq_le {z w : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖z ^ 2 - w ^ 2‖ ≤ 2 * M * dist z w := by
  have h : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
  rw [h, norm_mul, dist_eq_norm, mul_comm (2 * M)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)

private theorem away_zero_tail_modulus {f : ℂ → ℂ} {B C δ M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hb : ∀ z, ‖f z‖ ≤ B)
    (hm : ∀ z w, 0 < dist z w → dist z w ≤ δ → ‖f z - f w‖ ≤ C * logModulus (dist z w))
    {z w : ℂ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M)
    (hz₀ : 1 / 8 ≤ ‖z‖) (hw₀ : 1 / 8 ≤ ‖w‖)
    (hs : 0 < dist z w) (hδ : 64 * dist z w ≤ δ) (h₁ : 64 * dist z w ≤ 1) :
    ‖flipVector f z - flipVector f w‖ ≤ (M ^ 2 * C * 64 + 2 * M * B) * logModulus (dist z w) := by
  have hzn : z ≠ 0 := fun h => by norm_num [h] at hz₀
  have hwn : w ≠ 0 := fun h => by norm_num [h] at hw₀
  have ht : 0 < dist z⁻¹ w⁻¹ := dist_pos.mpr (fun h => hs.ne' (dist_eq_zero.mpr (inv_injective h)))
  have hdist : dist z⁻¹ w⁻¹ ≤ 64 * dist z w := by
    rw [dist_inv_inv₀ hzn hwn]
    have hp : 1 / 64 ≤ ‖z‖ * ‖w‖ := by
      calc
        _ = (1 / 8 : ℝ) * (1 / 8) := by norm_num
        _ ≤ _ := mul_le_mul hz₀ hw₀ (by norm_num) (norm_nonneg _)
    exact (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hzn) (norm_pos_iff.mpr hwn))).mpr
      (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hp)])
  have hh : flipVector f z - flipVector f w =
      -(z ^ 2) * (f z⁻¹ - f w⁻¹) - (z ^ 2 - w ^ 2) * f w⁻¹ := by
    unfold flipVector
    ring
  rw [hh]
  have ha : ‖-(z ^ 2) * (f z⁻¹ - f w⁻¹)‖ ≤
      M ^ 2 * (C * (64 * logModulus (dist z w))) := by
    rw [norm_mul, norm_neg, norm_pow]
    apply mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hM (norm_nonneg z))]) _
      (norm_nonneg _) (sq_nonneg _)
    exact (hm _ _ ht (hdist.trans hδ)).trans
      (mul_le_mul_of_nonneg_left (logModulus_scale hs ht hdist h₁) hC)
  have hb'' : ‖(z ^ 2 - w ^ 2) * f w⁻¹‖ ≤ 2 * M * logModulus (dist z w) * B := by
    rw [norm_mul]
    exact mul_le_mul ((norm_sub_sq_le hz hw).trans
      (mul_le_mul_of_nonneg_left (le_logModulus hs.le) (by positivity))) (hb _)
      (norm_nonneg _) (by unfold logModulus; positivity)
  exact (norm_sub_le _ _).trans (by nlinarith only [ha, hb''])

private theorem unit_vector_estimates :
    ∃ B C δ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 < δ ∧
      (∀ (ν : BoundedCoefficient), ‖ν‖ ≤ 1 → ∀ c z, ‖chartPotential c ν z‖ ≤ B) ∧
      ∀ (ν : BoundedCoefficient), ‖ν‖ ≤ 1 → ∀ c z w,
        0 < dist z w → dist z w ≤ δ →
        ‖chartPotential c ν z - chartPotential c ν w‖ ≤ C * logModulus (dist z w) := by
  obtain ⟨_, B, C, δ, hB, hC, hδ, hb, hm⟩ := chartData_estimate
  refine ⟨B, C, δ, hB, hC, hδ, ?_, ?_⟩
  · intro ν hν c z
    exact hb (⟨ν, hν⟩, c) z
  · intro ν hν c z w hz hw
    simpa [logModulus, chartPotential] using hm (⟨ν, hν⟩, c) z w hz hw

private theorem unit_tail_estimate {B C δ M : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {c : SphereChart} {ν : BoundedCoefficient}
    (hb : ∀ z, ‖chartPotential c ν z‖ ≤ B)
    (hm : ∀ z w, 0 < dist z w → dist z w ≤ δ →
      ‖chartPotential c ν z - chartPotential c ν w‖ ≤ C * logModulus (dist z w))
    {z w : ℂ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (hs : 0 < dist z w)
    (h₀ : dist z w ≤ 1 / 8) (hδ : 64 * dist z w ≤ δ) (h₁ : 64 * dist z w ≤ 1) :
    ‖flipVector (chartPotential c ν) z - flipVector (chartPotential c ν) w‖ ≤
      max (8 * B) (M ^ 2 * C * 64 + 2 * M * B) * logModulus (dist z w) := by
  have hn := (le_logModulus hs.le).trans' hs.le
  have hlip {p q : ℂ} (hp : ‖p‖ ≤ 1 / 4) (hq : ‖q‖ ≤ 1 / 4) :
      ‖flipVector (chartPotential c ν) p - flipVector (chartPotential c ν) q‖ ≤
        8 * B * dist p q :=
    near_zero_tail_lipschitz hB hb (flipVector_holomorphic_near_zero c ν) hp hq
  have hclose {p q : ℂ} (hp : ‖p‖ ≤ 1 / 8) (h : dist p q ≤ 1 / 8) : ‖q‖ ≤ 1 / 4 := by
    have ht := dist_triangle q p 0
    rw [dist_zero_right, dist_comm q p, dist_zero_right] at ht
    linarith
  have hnear (h : ‖z‖ ≤ 1 / 4 ∧ ‖w‖ ≤ 1 / 4) :
      ‖flipVector (chartPotential c ν) z - flipVector (chartPotential c ν) w‖ ≤
        max (8 * B) (M ^ 2 * C * 64 + 2 * M * B) * logModulus (dist z w) :=
    (hlip h.1 h.2).trans
    (mul_le_mul (le_max_left _ _) (le_logModulus hs.le) hs.le (by positivity))
  by_cases hz₀ : ‖z‖ ≤ 1 / 8
  · exact hnear ⟨by linarith, hclose hz₀ h₀⟩
  by_cases hw₀ : ‖w‖ ≤ 1 / 8
  · exact hnear ⟨hclose hw₀ (dist_comm z w ▸ h₀), by linarith⟩
  exact (away_zero_tail_modulus hC hM hb hm hz hw
    (le_of_not_ge hz₀) (le_of_not_ge hw₀) hs hδ h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)



private def UnitVectorModulus (R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates) : Prop :=
  ∀ (c : SphereChart) (M : ℝ), 0 ≤ M →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (ν : BoundedCoefficient) (z w : ℂ), ‖ν‖ ≤ 1 → ‖z‖ ≤ M → ‖w‖ ≤ M →
        0 < dist z w → dist z w ≤ δ →
        ‖vectorInChart c (asVectorField (R ν)) z - vectorInChart c (asVectorField (R ν)) w‖ ≤
          C * logModulus (dist z w)

private theorem rawVector_unit_modulus : UnitVectorModulus rawVectorOperator := by
  intro c M hM
  obtain ⟨B, C, δ, hB, hC, hδ, hb, hm⟩ := unit_vector_estimates
  let A := max (8 * B) (M ^ 2 * C * 64 + 2 * M * B)
  refine ⟨C + A, min (δ / 64) (1 / 64), by dsimp [A]; positivity,
    lt_min (by positivity) (by norm_num), ?_⟩
  intro ν z w hν hz hw hs hd
  have hd₀ : dist z w ≤ 1 / 8 := (hd.trans (min_le_right _ _)).trans (by norm_num)
  have hdδ : 64 * dist z w ≤ δ := by linarith [hd.trans (min_le_left _ _)]
  have hd₁ : 64 * dist z w ≤ 1 := by linarith [hd.trans (min_le_right _ _)]
  have hdir (d : SphereChart) := hm ν hν d z w hs (by linarith : dist z w ≤ δ)
  have htail (d : SphereChart) :=
    unit_tail_estimate hB hC hM (hb ν hν d) (hm ν hν d) hz hw hs hd₀ hdδ hd₁
  have hadd (d e : SphereChart) :
      ‖(chartPotential d ν + flipVector (chartPotential e ν)) z -
        (chartPotential d ν + flipVector (chartPotential e ν)) w‖ ≤
        (C + A) * logModulus (dist z w) := by
    simp only [Pi.add_apply]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith only [hdir d, htail e, show A = _ from rfl])
  cases c with
  | finite => rw [rawVector_finite]; exact hadd .finite .reciprocal
  | reciprocal => rw [rawVector_reciprocal]; exact hadd .reciprocal .finite

private theorem rawVector_value_bounds {B : ℝ} {ν : BoundedCoefficient}
    (hb : ∀ c z, ‖chartPotential c ν z‖ ≤ B) :
    (∀ z : ℂ, ‖(rawVectorOperator ν).1 z‖ ≤ B + ‖z‖ ^ 2 * B) ∧
    ‖(rawVectorOperator ν).2‖ ≤ B := by
  constructor
  · intro z
    change ‖chartPotential .finite ν z + flipVector (chartPotential .reciprocal ν) z‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (hb .finite z) (by
      rw [flipVector, norm_mul, norm_neg, norm_pow]
      exact mul_le_mul_of_nonneg_left (hb .reciprocal z⁻¹) (sq_nonneg _)))
  · exact hb .reciprocal 0

private theorem interpolation_unit_modulus :
    UnitVectorModulus (interpolationField.comp rawVectorOperator) := by
  intro c M hM
  obtain ⟨B, C, δ, hB, _, _, hb, _⟩ := unit_vector_estimates
  let L := (B + ‖normalizationMark‖ ^ 2 * B + B + B * ‖normalizationMark‖ ^ 2) /
    ‖normalizationMark‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L + 2 * M * B, 1, by positivity, one_pos, ?_⟩
  intro ν z w hν hz hw hs _
  let p := rawVectorOperator ν
  obtain ⟨hp, hpInf⟩ := rawVector_value_bounds (hb ν hν)
  have hp₀ : ‖p.1 0‖ ≤ B := by simpa [p] using hp 0
  have hpa : ‖p.1 normalizationMark‖ ≤ B + ‖normalizationMark‖ ^ 2 * B := hp _
  have hps : ‖interpolationSlope p‖ ≤ L := by
    dsimp only [L]
    rw [interpolationSlope, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hpa hp₀)) (by rw [norm_mul, norm_pow]; gcongr))
  have hpoly (a b d : ℂ) (ha : ‖a‖ ≤ L) (hd : ‖d‖ ≤ B) :
      ‖(b + a * z - d * z ^ 2) - (b + a * w - d * w ^ 2)‖ ≤
        (L + 2 * M * B) * logModulus (dist z w) := by
    have he : (b + a * z - d * z ^ 2) - (b + a * w - d * w ^ 2) =
        a * (z - w) - d * (z ^ 2 - w ^ 2) := by ring
    rw [he]
    have h₁ : ‖a * (z - w)‖ ≤ L * dist z w := by rw [norm_mul, dist_eq_norm]; gcongr
    have h₂ : ‖d * (z ^ 2 - w ^ 2)‖ ≤ B * (2 * M * dist z w) := by
      rw [norm_mul]
      exact mul_le_mul hd (norm_sub_sq_le hz hw) (norm_nonneg _) hB
    exact (norm_sub_le _ _).trans ((by nlinarith only [h₁, h₂] :
      _ ≤ (L + 2 * M * B) * dist z w).trans
      (mul_le_mul_of_nonneg_left (le_logModulus hs.le) (by positivity)))
  change ‖vectorInChart c (asVectorField (interpolationField p)) z -
    vectorInChart c (asVectorField (interpolationField p)) w‖ ≤ _
  cases c with
  | finite =>
    rw [interpolated_chart_finite]
    exact hpoly _ _ _ hps hpInf
  | reciprocal =>
    rw [interpolated_chart_reciprocal]
    simpa only [neg_mul, ← sub_eq_add_neg, norm_neg] using
      hpoly (-interpolationSlope p) p.2 (p.1 0) ((norm_neg _).trans_le hps) hp₀

private theorem normalizedVector_unit_modulus : UnitVectorModulus normalizedVectorOperator := by
  intro c M hM
  obtain ⟨C, δ, hC, hδ, hr⟩ := rawVector_unit_modulus c M hM
  obtain ⟨D, η, hD, hη, hi⟩ := interpolation_unit_modulus c M hM
  refine ⟨C + D, min δ η, add_nonneg hC hD, lt_min hδ hη, ?_⟩
  intro ν z w hν hz hw hs hd
  have hr' := hr ν z w hν hz hw hs (hd.trans (min_le_left _ _))
  have hi' := hi ν z w hν hz hw hs (hd.trans (min_le_right _ _))
  simp only [LinearMap.comp_apply] at hi'
  rw [normalized_chart]
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hr' hi')

private theorem vectorInChart_smul (c : SphereChart) (a : ℂ) (p : VectorCoordinates) :
    vectorInChart c (asVectorField (a • p)) = a • vectorInChart c (asVectorField p) := by
  cases c with
  | finite => rfl
  | reciprocal =>
    funext z
    by_cases hz : z = 0
    · simp [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, asVectorField, hz]
    · change (if z = 0 then a * p.2 else -(z ^ 2) * (a * p.1 z⁻¹)) =
        a * (if z = 0 then p.2 else -(z ^ 2) * p.1 z⁻¹)
      rw [ite_eq_right hz, ite_eq_right hz]
      ring

private theorem modulus_of_unit_modulus {R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates}
    (h : UnitVectorModulus R) : HasVectorModulus R := by
  intro c K hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn (s := K))
  have hM' (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
  obtain ⟨C, δ, hC, hδ, hunit⟩ := h c (max M 0) (le_max_right _ _)
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro ν z w hz hw hs hd
  by_cases hν : ν = 0
  · subst ν
    simp only [map_zero, norm_zero, mul_zero, zero_mul]
    change ‖vectorInChart c (asVectorField 0) z - vectorInChart c (asVectorField 0) w‖ ≤ 0
    cases c with
    | finite => simp [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, asVectorField]
    | reciprocal =>
      simp [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, asVectorField]
  · have hnorm : 0 < ‖ν‖ := norm_pos_iff.mpr hν
    let a : ℂ := ‖ν‖
    have hna : ‖a‖ = ‖ν‖ := by simp [a]
    have ha : a ≠ 0 := norm_ne_zero_iff.mp (hna.symm ▸ hnorm.ne')
    let μ : BoundedCoefficient := a⁻¹ • ν
    have hμ : ‖μ‖ ≤ 1 := by
      dsimp [μ]
      rw [norm_smul, norm_inv, hna, inv_mul_cancel₀ hnorm.ne']
    have hrepr : ν = a • μ := by
      change ν = a • (a⁻¹ • ν)
      rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    have h' := hunit μ z w hμ (hM' z hz) (hM' w hw) hs hd
    change ‖vectorInChart c (asVectorField (R ν)) z -
        vectorInChart c (asVectorField (R ν)) w‖ ≤ C * ‖ν‖ * logModulus (dist z w)
    conv_lhs => rw [hrepr, map_smul, vectorInChart_smul]
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, hna]
    exact (mul_le_mul_of_nonneg_left h' hnorm.le).trans_eq (by ring)

/-- A complex-linear right inverse for the distributional sphere equation. -/
theorem vector_right_inverse : vector_right_inverse_type :=
  ⟨rawVectorOperator, fun ν => ⟨rawVector_continuous ν, rawVector_sobolev ν, rawVector_dbar ν⟩,
    modulus_of_unit_modulus rawVector_unit_modulus⟩

/-- The right inverse normalized at zero, (2pi i), and infinity. -/
theorem normalized_vector_right_inverse : normalized_vector_right_inverse_type :=
  ⟨normalizedVectorOperator, ⟨fun ν =>
    ⟨normalizedVector_continuous ν, normalizedVector_sobolev ν, normalizedVector_dbar ν⟩,
    modulus_of_unit_modulus normalizedVector_unit_modulus⟩, normalizedVectorOperator_normalized⟩


end YeChenExp
