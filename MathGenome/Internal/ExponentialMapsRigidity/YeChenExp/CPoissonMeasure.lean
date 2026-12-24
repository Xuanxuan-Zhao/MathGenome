import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MeasureLimit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPoissonMeasure
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.SchwarzIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ElementaryMaps

open D12Complex Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

noncomputable section

namespace YeChenExp

open Specs.YeChenExp.CPoissonMeasure
open D12Complex.PoissonHarmonic

abbrev circleArcMeasure : Measure Circle := Specs.YeChenExp.CPoissonMeasure.circleArcMeasure
abbrev circlePoissonKernel : ℂ → Circle → ℝ := Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel

private theorem mem_unitDisk {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 :=
  mem_ball_zero_iff

private theorem circle_ne_disk (ξ : Circle) {z : ℂ} (hz : z ∈ unitDisk) : (ξ : ℂ) ≠ z := by
  intro he
  exact (mem_unitDisk.mp hz).ne (he ▸ ξ.norm_coe)

private theorem continuous_circlePoissonKernel {z : ℂ} (hz : z ∈ unitDisk) :
    Continuous (circlePoissonKernel z) :=
  continuous_const.div ((continuous_subtype_val.sub continuous_const).norm.pow 2)
    (fun ξ => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (circle_ne_disk ξ hz))))

private theorem continuous_complexKernel {z : ℂ} (hz : z ∈ unitDisk) :
    Continuous (fun ξ : Circle => complexKernel z ξ) :=
  (continuous_subtype_val.add continuous_const).div
    (continuous_subtype_val.sub continuous_const) (fun ξ => sub_ne_zero.mpr (circle_ne_disk ξ hz))

private theorem circleMap_eq_scaled (r t : ℝ) :
    circleMap 0 r t = (r : ℂ) * (Circle.exp t : ℂ) := by
  simp [circleMap, Circle.coe_exp]

private theorem arc_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Circle → E} (hf : Continuous f) :
    (∫ ξ, f ξ ∂circleArcMeasure) =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, f (Circle.exp t) := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  unfold circleArcMeasure Specs.YeChenExp.CPoissonMeasure.circleArcMeasure
  rw [integral_smul_measure, integral_map Circle.exp.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable, intervalIntegral.integral_of_le hp, ENNReal.toReal_ofReal]
  positivity

instance circleArcMeasure_isProbability : IsProbabilityMeasure circleArcMeasure := by
  constructor
  have hp : 0 < 2 * Real.pi := by positivity
  simp only [circleArcMeasure, Specs.YeChenExp.CPoissonMeasure.circleArcMeasure,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply Circle.exp.continuous.measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

private theorem density_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Circle → ℝ} (hf : Continuous f) (hn : ∀ ξ, 0 ≤ f ξ) (g : Circle → E) :
    (∫ ξ, g ξ ∂(circleArcMeasure.withDensity fun ξ => ENNReal.ofReal (f ξ))) =
      ∫ ξ, f ξ • g ξ ∂circleArcMeasure := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

private theorem kernel_scaled {r : ℝ} (hr : 0 < r) (z : ℂ) (ξ : Circle) :
    kernel r ((r : ℂ) * z) ((r : ℂ) * ξ) = circlePoissonKernel z ξ := by
  unfold kernel circlePoissonKernel Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [mul_pow, mul_pow, show r ^ 2 - r ^ 2 * ‖z‖ ^ 2 = r ^ 2 * (1 - ‖z‖ ^ 2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')

private theorem scaled_mem_disk {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (ξ : Circle) : (r : ℂ) * (ξ : ℂ) ∈ unitDisk := by
  simpa [mem_unitDisk, norm_mul, abs_of_nonneg hr] using hr₁

private theorem scaled_mem_ball {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ unitDisk) :
    (r : ℂ) * z ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simpa using mul_lt_mul_of_pos_left (mem_unitDisk.mp hz) hr

private theorem radial_continuous {u : ℂ → ℝ} (hu : ContinuousOn u unitDisk)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Continuous (fun ξ : Circle => u ((r : ℂ) * (ξ : ℂ))) :=
  hu.comp_continuous (continuous_const.mul continuous_subtype_val) (scaled_mem_disk hr.le hr₁)

private theorem harmonic_continuous {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u) :
    ContinuousOn u unitDisk := hu.2.1.continuousOn

private theorem radial_formula {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : z ∈ unitDisk) :
    u ((r : ℂ) * z) =
      ∫ ξ : Circle, circlePoissonKernel z ξ * u ((r : ℂ) * (ξ : ℂ)) ∂circleArcMeasure := by
  have hsub : closedBall (0 : ℂ) r ⊆ unitDisk := closedBall_subset_ball hr₁
  rw [arc_integral (f := fun ξ => circlePoissonKernel z ξ * u ((r : ℂ) * (ξ : ℂ)))
    ((continuous_circlePoissonKernel hz).mul
    (radial_continuous (harmonic_continuous hu) hr hr₁))]
  have h := YeChenExp.harmonic_poisson_representation unitDisk u 0 r hu hr hsub _
    (scaled_mem_ball hr hz)
  simp only [sub_zero] at h
  change u ((r : ℂ) * z) = (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi,
    kernel r ((r : ℂ) * z) (circleMap 0 r t) * u (circleMap 0 r t)) at h
  simpa only [circleMap_eq_scaled, kernel_scaled hr, smul_eq_mul] using h

theorem poisson_continuous_boundary : poisson_continuous_boundary_type := by
  intro f hf ξ
  classical
  let φ : ℂ → ℝ := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then f ⟨z, hz⟩ else 0
  have hφ : ContinuousOn φ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun η : Circle => φ (η : ℂ))
    have heq : (fun η : Circle => φ (η : ℂ)) = f :=
      funext fun η => dite_eq_left η.2
    rwa [heq]
  have h := DiskDirichlet.poissonIntegral_boundary_limit 1 φ zero_lt_one hφ ξ ξ.2
  have hval : φ ξ = f ξ := dite_eq_left ξ.2
  rw [hval] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ∈ unitDisk := hz
  change poissonIntegral 1 φ z = _
  rw [arc_integral (f := fun η => circlePoissonKernel z η * f η)
    ((continuous_circlePoissonKernel hz').mul hf)]
  symm
  unfold poissonIntegral
  rw [smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp [circleMap_eq_scaled, φ, kernel,
    circlePoissonKernel, Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel]
  left
  rfl

theorem poisson_measure_continuous_data : poisson_measure_continuous_data_type := by
  intro φ hφ hnonneg
  dsimp only
  intro ξ
  simpa only [density_integral hφ hnonneg, smul_eq_mul, mul_comm] using
    poisson_continuous_boundary φ hφ ξ

private def radialRadius (n : ℕ) : ℝ := 1 - ((n : ℝ) + 2)⁻¹

private theorem radialRadius_pos (n : ℕ) : 0 < radialRadius n := by
  have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold radialRadius
  linarith [inv_lt_one_of_one_lt₀ hn]

private theorem radialRadius_lt_one (n : ℕ) : radialRadius n < 1 :=
  sub_lt_self _ (by positivity)

private theorem radialRadius_tendsto : Tendsto radialRadius atTop (𝓝 1) := by
  have ht := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  change Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1)
  simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub ht

private theorem radial_tendsto (z : ℂ) :
    Tendsto (fun n => (radialRadius n : ℂ) * z) atTop (𝓝 z) := by
  simpa using (continuous_ofReal.continuousAt.tendsto.comp radialRadius_tendsto).mul
    (tendsto_const_nhds (x := z))

private theorem radial_kernel_symm (r : ℝ) (ξ η : Circle) :
    circlePoissonKernel ((r : ℂ) * (ξ : ℂ)) η =
      circlePoissonKernel ((r : ℂ) * (η : ℂ)) ξ := by
  have hn (ζ : Circle) : normSq (ζ : ℂ) = 1 := ζ.normSq_coe
  have hden : ‖(η : ℂ) - (r : ℂ) * (ξ : ℂ)‖ ^ 2 =
      ‖(ξ : ℂ) - (r : ℂ) * (η : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero]
    simp only [normSq_apply] at hn
    linear_combination (r ^ 2 - 1) * (hn ξ - hn η)
  simp only [circlePoissonKernel, Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel,
    hden, norm_mul, Circle.norm_coe, mul_one]

private theorem arc_kernel_mass {z : ℂ} (hz : z ∈ unitDisk) :
    (∫ ξ, circlePoissonKernel z ξ ∂circleArcMeasure) = 1 := by
  rw [arc_integral (continuous_circlePoissonKernel hz)]
  have h := kernel_normalized 1 zero_lt_one z (mem_unitDisk.mp hz)
  change (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi,
    kernel 1 z (circleMap 0 1 t)) = 1 at h
  simpa [circleMap_eq_scaled, kernel, circlePoissonKernel,
    Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel, smul_eq_mul] using h

private theorem circlePoissonKernel_nonneg {z : ℂ} (hz : z ∈ unitDisk) (ξ : Circle) :
    0 ≤ circlePoissonKernel z ξ := by
  change 0 ≤ (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2
  exact div_nonneg (sub_nonneg.mpr (by nlinarith [mem_unitDisk.mp hz, norm_nonneg z]))
    (sq_nonneg _)

/-- Recover integration against a finite measure from the radial values of its
Poisson integral, by symmetry of the kernel and dominated convergence. -/
private theorem radial_test_limit (μ : Measure Circle) [IsFiniteMeasure μ]
    (f : Circle → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ ξ : Circle, f ξ *
      (∫ η, circlePoissonKernel ((radialRadius n : ℂ) * (ξ : ℂ)) η ∂μ)
        ∂circleArcMeasure) atTop (𝓝 (∫ η, f η ∂μ)) := by
  have hdisk (n : ℕ) (ξ : Circle) :=
    scaled_mem_disk (radialRadius_pos n).le (radialRadius_lt_one n) ξ
  let g (n : ℕ) (η : Circle) := ∫ ξ : Circle,
    circlePoissonKernel ((radialRadius n : ℂ) * (η : ℂ)) ξ * f ξ ∂circleArcMeasure
  have hcont (n : ℕ) : Continuous (Function.uncurry (fun ξ η : Circle => f ξ *
      circlePoissonKernel ((radialRadius n : ℂ) * (ξ : ℂ)) η)) := by
    have hξ : Continuous fun x : Circle × Circle => (x.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have hη : Continuous fun x : Circle × Circle => (x.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    dsimp only [Function.uncurry, circlePoissonKernel,
      Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel]
    exact (hf.comp continuous_fst).mul
      ((continuous_const.sub ((continuous_const.mul hξ).norm.pow 2)).div
        (((hη.sub (continuous_const.mul hξ)).norm).pow 2)
        (fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr (circle_ne_disk x.2 (hdisk n x.1))))))
  have hint (n : ℕ) : Integrable (Function.uncurry (fun ξ η : Circle => f ξ *
      circlePoissonKernel ((radialRadius n : ℂ) * (ξ : ℂ)) η))
        (circleArcMeasure.prod μ) :=
    (hcont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap (n : ℕ) : (∫ ξ : Circle, f ξ *
      (∫ η, circlePoissonKernel ((radialRadius n : ℂ) * (ξ : ℂ)) η ∂μ)
        ∂circleArcMeasure) = ∫ η, g n η ∂μ := by
    simp only [← integral_const_mul]
    rw [integral_integral_swap (hint n)]
    congr 1
    funext η
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by dsimp only; rw [radial_kernel_symm, mul_comm]
  simp_rw [hswap]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const _) ?_ ?_
  · intro n
    refine (hint n).integral_prod_right.aestronglyMeasurable.congr
      (Eventually.of_forall fun η => ?_)
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by
      dsimp only [Function.uncurry]
      rw [radial_kernel_symm, mul_comm]
  · intro n
    refine Eventually.of_forall fun η => ?_
    let K := circlePoissonKernel ((radialRadius n : ℂ) * (η : ℂ))
    have hK := continuous_circlePoissonKernel (hdisk n η)
    calc
      ‖g n η‖ ≤ ∫ ξ, ‖K ξ * f ξ‖ ∂circleArcMeasure := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, K ξ * M ∂circleArcMeasure := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((hK.mul (continuous_const (y := M))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        exact Eventually.of_forall fun ξ => by
          change ‖K ξ * f ξ‖ ≤ K ξ * M
          rw [norm_mul, Real.norm_of_nonneg (circlePoissonKernel_nonneg (hdisk n η) ξ)]
          exact mul_le_mul_of_nonneg_left (hM ξ (mem_univ ξ))
            (circlePoissonKernel_nonneg (hdisk n η) ξ)
      _ = M := by rw [integral_mul_const, arc_kernel_mass (hdisk n η), one_mul]
  · refine Eventually.of_forall fun η => (poisson_continuous_boundary f hf η).comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨radial_tendsto η, Eventually.of_forall fun n => hdisk n η⟩

theorem poisson_measure_unique : poisson_measure_unique_type := by
  intro μ ν hμ hν heq
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply tendsto_nhds_unique (radial_test_limit μ f f.continuous)
  convert radial_test_limit ν f f.continuous using 1
  funext n
  congr 1
  funext ξ
  rw [heq _ (scaled_mem_disk (radialRadius_pos n).le (radialRadius_lt_one n) ξ)]

private theorem radial_density_mass {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    (hn : ∀ z ∈ unitDisk, 0 ≤ u z) (h0 : 0 < u 0) (n : ℕ) :
    (circleArcMeasure.withDensity (fun ξ : Circle =>
      ENNReal.ofReal (u ((radialRadius n : ℂ) * (ξ : ℂ)) / u 0))) univ = 1 := by
  have hr := radialRadius_pos n
  have hr₁ := radialRadius_lt_one n
  have hf := (radial_continuous (harmonic_continuous hu) hr hr₁).div_const (u 0)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun ξ => div_nonneg (hn _ (scaled_mem_disk hr.le hr₁ ξ)) h0.le),
    integral_div]
  have hcenter := radial_formula hu hr hr₁ (z := 0) (mem_ball_self zero_lt_one)
  simp only [mul_zero, circlePoissonKernel, Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel,
    norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, Circle.norm_coe, one_pow,
    div_one, one_mul] at hcenter
  rw [← hcenter, div_self h0.ne', ENNReal.ofReal_one]

private def radialProbability {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    (hn : ∀ z ∈ unitDisk, 0 ≤ u z) (h0 : 0 < u 0) (n : ℕ) : ProbabilityMeasure Circle :=
  ⟨_, ⟨radial_density_mass hu hn h0 n⟩⟩

private theorem radialProbability_integral {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    (hn : ∀ z ∈ unitDisk, 0 ≤ u z) (h0 : 0 < u 0) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Circle → E) :
    (∫ ξ, f ξ ∂(radialProbability hu hn h0 n : Measure Circle)) =
      ∫ ξ : Circle, (u ((radialRadius n : ℂ) * (ξ : ℂ)) / u 0) • f ξ ∂circleArcMeasure :=
  density_integral ((radial_continuous (harmonic_continuous hu)
    (radialRadius_pos n) (radialRadius_lt_one n)).div_const (u 0))
    (fun ξ => div_nonneg (hn _ (scaled_mem_disk (radialRadius_pos n).le
      (radialRadius_lt_one n) ξ)) h0.le) f

private theorem weak_integral {𝕜 : Type*} [RCLike 𝕜]
    {μs : ℕ → ProbabilityMeasure Circle} {μ : ProbabilityMeasure Circle}
    (h : Tendsto μs atTop (𝓝 μ)) (f : Circle → 𝕜) (hf : Continuous f) :
    Tendsto (fun n => ∫ ξ, f ξ ∂(μs n : Measure Circle)) atTop
      (𝓝 (∫ ξ, f ξ ∂(μ : Measure Circle))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp h
    (ofCompactSupport f hf (HasCompactSupport.of_compactSpace _))

private theorem radial_limit_formula {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    (hn : ∀ z ∈ unitDisk, 0 ≤ u z) (h0 : 0 < u 0)
    {μ : ProbabilityMeasure Circle} {k : ℕ → ℕ} (hk : StrictMono k)
    (hμ : Tendsto (radialProbability hu hn h0 ∘ k) atTop (𝓝 μ)) {z : ℂ}
    (hz : z ∈ unitDisk) :
    u z = u 0 * (∫ ξ, circlePoissonKernel z ξ ∂(μ : Measure Circle)) := by
  have hv := weak_integral hμ _ (continuous_circlePoissonKernel hz)
  have hlim := (harmonic_continuous hu z hz).tendsto.comp
    ((tendsto_nhdsWithin_iff.mpr ⟨radial_tendsto z, Eventually.of_forall fun n =>
      ball_subset_ball (radialRadius_lt_one n).le (scaled_mem_ball (radialRadius_pos n) hz)⟩).comp
        hk.tendsto_atTop)
  apply tendsto_nhds_unique hlim
  refine (tendsto_const_nhds.mul hv).congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [radialProbability_integral,
    radial_formula hu (radialRadius_pos (k n)) (radialRadius_lt_one (k n)) hz,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  simp only [smul_eq_mul]
  field_simp

theorem harmonic_poisson_measure : harmonic_poisson_measure_type := by
  intro u hu hn
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hex : ∃ μ : Measure Circle, μ univ = ENNReal.ofReal (u 0) ∧
      ∀ z ∈ unitDisk, u z = ∫ ξ, circlePoissonKernel z ξ ∂μ := by
    rcases (hn 0 hzero).eq_or_lt with h0 | h0
    · refine ⟨0, by simp [← h0], fun z hz => ?_⟩
      have hb := (YeChenExp.harnack_disk u 0 1 zero_lt_one hu hn z hz).2
      simpa using (le_antisymm (by simpa [← h0] using hb) (hn z hz))
    · obtain ⟨μ, k, hk, hμ⟩ := weak_subsequence (radialProbability hu hn h0)
      refine ⟨ENNReal.ofReal (u 0) • (μ : Measure Circle), by simp, fun z hz => ?_⟩
      rw [integral_smul_measure, ENNReal.toReal_ofReal h0.le, smul_eq_mul]
      exact radial_limit_formula hu hn h0 hk hμ hz
  obtain ⟨μ, hm, hμ⟩ := hex
  refine ⟨μ, ⟨hm, hμ⟩, fun ν ⟨hnm, hν⟩ => ?_⟩
  have : IsFiniteMeasure μ := ⟨hm ▸ ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := ⟨hnm ▸ ENNReal.ofReal_lt_top⟩
  exact poisson_measure_unique ν μ fun z hz => (hν z hz).symm.trans (hμ z hz)

private theorem complex_radial_formula {p : ℂ → ℂ} (hp : HolomorphicOn unitDisk p)
    (hp0 : p 0 = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : z ∈ unitDisk) :
    p ((r : ℂ) * z) = ∫ ξ : Circle, ((p ((r : ℂ) * (ξ : ℂ))).re : ℂ) *
      complexKernel z ξ ∂circleArcMeasure := by
  have hpcont : ContinuousOn (fun z => (p z).re) unitDisk :=
    continuous_re.comp_continuousOn (fun w hw => (hp.2 w hw).continuousAt.continuousWithinAt)
  have hclosed : closedBall (0 : ℂ) r ⊆ unitDisk := closedBall_subset_ball hr₁
  have hp' : HolomorphicOn (ball 0 r) p :=
    ⟨isOpen_ball, fun w hw => hp.2 w (hclosed (ball_subset_closedBall hw))⟩
  have h := SchwarzIntegral.schwarz_integral r p (fun z => (p z).re) hr hp'
    ⟨_, hpcont.mono hclosed, fun _ _ => rfl, fun _ _ => rfl⟩ _ (mem_ball_zero_iff.mp
      (scaled_mem_ball hr hz))
  rw [arc_integral (f := fun ξ : Circle => ((p ((r : ℂ) * (ξ : ℂ))).re : ℂ) *
      complexKernel z ξ)
    ((continuous_ofReal.comp (radial_continuous hpcont hr hr₁)).mul (continuous_complexKernel hz))]
  rw [hp0, one_im, ofReal_zero, mul_zero, add_zero] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [circleMap_eq_scaled, ← mul_add, ← mul_sub, mul_div_mul_left _ _
    (ofReal_ne_zero.mpr hr.ne')]
  exact mul_comm _ _

private theorem complex_poisson_real (μ : ProbabilityMeasure Circle) {z : ℂ}
    (hz : z ∈ unitDisk) :
    (∫ ξ : Circle, complexKernel z ξ ∂(μ : Measure Circle)).re =
      ∫ ξ, circlePoissonKernel z ξ ∂(μ : Measure Circle) := by
  have hi : Integrable (fun ξ : Circle => complexKernel z ξ) (μ : Measure Circle) :=
    (continuous_complexKernel hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  have h := kernel_eq_re 1 z ξ ξ.norm_coe
  change kernel 1 z ξ = (complexKernel z ξ).re at h
  simpa [kernel, circlePoissonKernel, Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel]
    using h.symm

theorem herglotz_representation : herglotz_representation_type := by
  intro p hp hn h0
  let u : ℂ → ℝ := fun z => (p z).re
  have hu : HarmonicOn unitDisk u := HarmonicFoundation.holomorphic_harmonic_re _ _ hp
  have hm : u 0 = 1 := by simp [u, h0]
  have hpos : 0 < u 0 := hm ▸ zero_lt_one
  obtain ⟨μ, k, hk, hμ⟩ := weak_subsequence (radialProbability hu hn hpos)
  have hf (z : ℂ) (hz : z ∈ unitDisk) :
      p z = ∫ ξ : Circle, complexKernel z ξ ∂(μ : Measure Circle) := by
    have ht := (hp.2 z hz).continuousAt.tendsto.comp ((radial_tendsto z).comp hk.tendsto_atTop)
    apply tendsto_nhds_unique ht
    refine (weak_integral hμ _ (continuous_complexKernel hz)).congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [radialProbability_integral hu hn hpos, complex_radial_formula hp h0
      (radialRadius_pos (k n)) (radialRadius_lt_one (k n)) hz]
    simp only [hm, div_one, Complex.real_smul, u]
  refine ⟨μ, hf, fun ν hν => ProbabilityMeasure.toMeasure_injective ?_⟩
  apply poisson_measure_unique
  intro z hz
  rw [← complex_poisson_real ν hz, ← complex_poisson_real μ hz, ← hf z hz]
  exact (congrArg Complex.re (hν z hz)).symm

/-- A finite boundary value of zero on the circle away from one forces every
weak limit of the normalized radial measures to be concentrated at one. -/
private theorem radial_support_at_one {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    (hn : ∀ z ∈ unitDisk, 0 ≤ u z) (h0 : 0 < u 0)
    (hb : ∀ ξ : Circle, ξ ≠ 1 → Tendsto u (𝓝[unitDisk] (ξ : ℂ)) (𝓝 0))
    {μ : ProbabilityMeasure Circle} {k : ℕ → ℕ} (hk : StrictMono k)
    (hμ : Tendsto (radialProbability hu hn h0 ∘ k) atTop (𝓝 μ)) :
    (μ : Measure Circle).support ⊆ {1} := by
  intro ξ hξ
  by_contra hnot
  have hne : ξ ≠ (1 : Circle) := hnot
  have hl : {w | u w < 1} ∈ 𝓝[unitDisk] (ξ : ℂ) :=
    hb ξ hne (Iio_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hl
  let δ := min (ε / 2) (dist ξ 1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos (dist_pos.mpr hne))
  let G := ball ξ δ
  have hG : IsOpen G := isOpen_ball
  have hGc (η : Circle) (hη : η ∈ G) : η ≠ 1 := by
    rintro rfl
    have hh : dist (1 : Circle) ξ < δ := hη
    have hd := min_le_right (ε / 2) (dist ξ 1 / 2)
    rw [dist_comm] at hh
    linarith [dist_nonneg (x := ξ) (y := (1 : Circle))]
  let f (n : ℕ) (η : Circle) := u ((radialRadius (k n) : ℂ) * (η : ℂ)) / u 0
  have hfdisk (n : ℕ) (η : Circle) :=
    scaled_mem_disk (radialRadius_pos (k n)).le (radialRadius_lt_one (k n)) η
  have hfn (n : ℕ) (η : Circle) : 0 ≤ f n η := div_nonneg (hn _ (hfdisk n η)) h0.le
  have hfc (n : ℕ) : Continuous (f n) :=
    (radial_continuous (harmonic_continuous hu) (radialRadius_pos (k n))
      (radialRadius_lt_one (k n))).div_const _
  have hr : ∀ᶠ n in atTop, dist (radialRadius (k n)) 1 < ε / 2 :=
    (radialRadius_tendsto.comp hk.tendsto_atTop).eventually (ball_mem_nhds _ (half_pos hε))
  have hbound : ∀ᶠ n in atTop, ∀ᵐ η ∂circleArcMeasure.restrict G, ‖f n η‖ ≤ 1 / u 0 := by
    filter_upwards [hr] with n hnr
    rw [ae_restrict_iff' hG.measurableSet]
    refine Eventually.of_forall fun η hη => ?_
    rw [Real.norm_of_nonneg (hfn n η)]
    apply div_le_div_of_nonneg_right _ h0.le
    have hstep : dist ((radialRadius (k n) : ℂ) * (η : ℂ)) (η : ℂ) =
        dist (radialRadius (k n)) 1 := by
      rw [dist_eq_norm, dist_eq_norm, show (radialRadius (k n) : ℂ) * (η : ℂ) - η =
        ((radialRadius (k n) : ℂ) - 1) * (η : ℂ) by ring,
        norm_mul, Circle.norm_coe, mul_one, ← ofReal_one, ← ofReal_sub, norm_real]
    have hnear : ((radialRadius (k n) : ℂ) * (η : ℂ)) ∈ ball (ξ : ℂ) ε := by
      apply lt_of_le_of_lt (dist_triangle _ (η : ℂ) _)
      rw [hstep]
      have hh : dist (η : ℂ) (ξ : ℂ) < δ := hη
      linarith [min_le_left (ε / 2) (dist ξ 1 / 2)]
    exact (hsub ⟨hnear, hfdisk n η⟩).le
  have hf0 : ∀ᵐ η ∂circleArcMeasure.restrict G, Tendsto (fun n => f n η) atTop (𝓝 0) := by
    rw [ae_restrict_iff' hG.measurableSet]
    refine Eventually.of_forall fun η hη => ?_
    have ht := (hb η (hGc η hη)).comp (tendsto_nhdsWithin_iff.mpr
      ⟨(radial_tendsto η).comp hk.tendsto_atTop, Eventually.of_forall fun n => hfdisk n η⟩)
    simpa only [f, Function.comp_def, zero_div] using ht.div_const (u 0)
  have hint : Tendsto (fun n => ∫ η in G, f n η ∂circleArcMeasure) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / u 0)
      (Eventually.of_forall fun n => (hfc n).aestronglyMeasurable) hbound (integrable_const _) hf0
  have hmeasure (n : ℕ) :
      (radialProbability hu hn h0 (k n) : Measure Circle) G =
      ENNReal.ofReal (∫ η in G, f n η ∂circleArcMeasure) := by
    change (circleArcMeasure.withDensity fun η => ENNReal.ofReal (f n η)) G = _
    rw [withDensity_apply _ hG.measurableSet,
      ofReal_integral_eq_lintegral_ofReal
        (((hfc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn)
        (Eventually.of_forall (hfn n))]
  have hmt : Tendsto (fun n => (radialProbability hu hn h0 (k n) : Measure Circle) G)
      atTop (𝓝 0) := by
    simp_rw [hmeasure]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint
  have hz := weak_limit_open_le_liminf hμ G hG
  change (μ : Measure Circle) G ≤
    atTop.liminf (fun n => (radialProbability hu hn h0 (k n) : Measure Circle) G) at hz
  rw [hmt.liminf_eq] at hz
  exact (not_lt_of_ge hz) ((mem_probability_support μ ξ).mp hξ _ (ball_mem_nhds _ hδ))

private theorem disk_harmonic_zero_except_one {u : ℂ → ℝ} (hu : HarmonicOn unitDisk u)
    (hn : ∀ z ∈ unitDisk, 0 ≤ u z)
    (hb : ∀ ξ : Circle, ξ ≠ 1 → Tendsto u (𝓝[unitDisk] (ξ : ℂ)) (𝓝 0)) :
    ∀ z ∈ unitDisk, u z = u 0 * circlePoissonKernel z 1 := by
  intro z hz
  rcases (hn 0 (mem_ball_self zero_lt_one)).eq_or_lt with h0 | h0
  · have hh := (harnack_disk u 0 1 zero_lt_one hu hn z hz).2
    simpa [← h0] using le_antisymm (by simpa [← h0] using hh) (hn z hz)
  obtain ⟨μ, k, hk, hμ⟩ := weak_subsequence (radialProbability hu hn h0)
  have hs := radial_support_at_one hu hn h0 hb hk hμ
  have ha : ∀ᵐ η ∂(μ : Measure Circle), η = 1 := by
    apply (ae_iff.mpr ?_)
    exact measure_mono_null (compl_subset_compl.mpr hs) Measure.measure_compl_support
  rw [radial_limit_formula hu hn h0 hk hμ hz]
  congr 1
  rw [integral_congr_ae (ha.mono fun η he => congrArg (circlePoissonKernel z) he)]
  simp

theorem vertical_half_plane_harmonic : vertical_half_plane_harmonic_type := by
  intro a σ hsign u
  dsimp only
  intro hu hn hb
  have hσ : σ * σ = 1 := by
    rcases hsign with h | h
    · change σ = -1 at h
      norm_num [h]
    · have h' : σ = 1 := h
      simp [h']
  let U := {z : ℂ | 0 < σ * (z.re - a)}
  let F (z : ℂ) := (a : ℂ) - I * (σ : ℂ) * cayleyInverse z
  have hF_re (z : ℂ) : (F z).re = a + σ * (cayleyInverse z).im := by
    simp [F, sub_re, mul_re, mul_im]
  have hFdist (z : ℂ) : σ * ((F z).re - a) = (cayleyInverse z).im := by
    rw [hF_re, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
  have hmaps : MapsTo F unitDisk U := by
    intro z hz
    change 0 < σ * ((F z).re - a)
    rw [hFdist]
    exact ElementaryMaps.cayleyInverse_mapsTo (mem_unitDisk.mp hz)
  have hFh : HolomorphicOn unitDisk F := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
      (ElementaryMaps.cayley_biholomorphicPair.2.1.2 z (mem_unitDisk.mp hz)))
  let v := u ∘ F
  have hv : HarmonicOn unitDisk v := harmonic_pullback U unitDisk u F hu hFh hmaps
  have hvn : ∀ z ∈ unitDisk, 0 ≤ v z := fun z hz => hn _ (hmaps hz)
  have hvb (ξ : Circle) (hξ : ξ ≠ 1) :
      Tendsto v (𝓝[unitDisk] (ξ : ℂ)) (𝓝 0) := by
    have hne : (1 : ℂ) - ξ ≠ 0 := sub_ne_zero.mpr
      (fun h => hξ (Circle.coe_eq_one.mp h.symm))
    have hc : ContinuousAt F (ξ : ℂ) := by
      unfold F cayleyInverse
      fun_prop (disch := exact hne)
    have hre : (F ξ).re = a := by
      rw [hF_re, ElementaryMaps.cayleyInverse_im, Circle.normSq_coe, sub_self, zero_div,
        mul_zero, add_zero]
    exact (hb _ hre).comp (hc.continuousWithinAt.tendsto_nhdsWithin hmaps)
  have hCayley (z : ℂ) : (cayleyInverse z).im = circlePoissonKernel z 1 := by
    rw [ElementaryMaps.cayleyInverse_im]
    simp [circlePoissonKernel, Specs.YeChenExp.CPoissonMeasure.circlePoissonKernel,
      Complex.normSq_eq_norm_sq]
  refine ⟨v 0, hvn 0 (mem_ball_self zero_lt_one), fun w hw => ?_⟩
  let w' : ℂ := I * (σ : ℂ) * (w - a)
  have hw' : w' ∈ upperHalfPlane := by
    change 0 < w'.im
    simpa [w', mul_im, mul_re, sub_re] using hw
  let z := cayley w'
  have hz : z ∈ unitDisk := mem_unitDisk.mpr (ElementaryMaps.cayley_mapsTo hw')
  have hσC : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ
  have hFw : F z = w := by
    have hgi : cayleyInverse z = w' := ElementaryMaps.cayley_left_inverse hw'
    dsimp only [F]
    rw [hgi]
    dsimp only [w']
    have hm : (I * (σ : ℂ)) * (I * (σ : ℂ)) = -1 := by
      rw [show (I * (σ : ℂ)) * (I * (σ : ℂ)) =
        (I * I) * ((σ : ℂ) * (σ : ℂ)) by ring, I_mul_I, hσC, mul_one]
    rw [← mul_assoc, hm, neg_one_mul, sub_neg_eq_add, add_comm, sub_add_cancel]
  have h := disk_harmonic_zero_except_one hv hvn hvb z hz
  change u (F z) = v 0 * circlePoissonKernel z 1 at h
  rw [← hCayley, ← hFdist, hFw] at h
  exact h

end YeChenExp
