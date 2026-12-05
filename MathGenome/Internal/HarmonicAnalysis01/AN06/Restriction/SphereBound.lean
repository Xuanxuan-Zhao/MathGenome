import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereGeometry
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.CurvedGraphExtension
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereBound
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.CurvedGraphExtension
open MeasureTheory Metric Set
open scoped ENNReal ContDiff FourierTransform InnerProductSpace NNReal

namespace AN06.Restriction.SphereBound

noncomputable section

open AN06.Fourier (Euclidean Schwartz dot integralFourier integralFourier_apply
  schwartzFourier schwartzFourier_apply)
open Specs.AN06.Oscillation
open Specs.AN06.Restriction.GraphDispersion
open Specs.AN06.Restriction.CurvedGraphExtension

open private sphereGraph_coord sphereGraph_measurable isOpen_northCap
  sphereHomeomorph from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereGeometry

variable {d : ℕ}

private abbrev graphBall (d : ℕ) : Set (Euclidean d) := ball 0 1
private abbrev capBall (d : ℕ) : Set (Euclidean d) := ball 0 (1 / 2)

private theorem capBall_subset_graphBall : capBall d ⊆ graphBall d :=
  ball_subset_ball (by norm_num)

private theorem sphereHeight_curved (hd : 0 < d) :
    CurvedPhase (graphBall d) sphereHeight := by
  have ho : IsOpen (graphBall d) := isOpen_ball
  have hs := sphere_height_smooth d
  refine ⟨hd, ho, convex_ball _ _, hs, 1, zero_lt_one, Or.inr ?_⟩
  intro x hx u
  have hs' : ContDiffAt ℝ 2 (sphereHeight (d := d)) x :=
    ((hs.contDiffAt (ho.mem_nhds hx))).of_le (by simp)
  change 1 * ‖u‖ ^ 2 ≤ -bilinearIteratedFDerivWithinTwo ℝ sphereHeight (graphBall d) x u u
  rw [one_mul, bilinearIteratedFDerivWithinTwo_eq_iteratedFDeriv _ ho.uniqueDiffOn hx,
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hs' hx]
  exact sphere_height_curvature (mem_ball_zero_iff.1 hx) u

private def capBump (d : ℕ) : ContDiffBump (0 : Euclidean d) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def capCutoff (d : ℕ) (x : Euclidean d) : ℂ := (capBump d x : ℝ)

private theorem capCutoff_eq_one {x : Euclidean d} (hx : x ∈ capBall d) :
    capCutoff d x = 1 := by
  unfold capCutoff
  rw [(capBump d).one_of_mem_closedBall (ball_subset_closedBall hx), Complex.ofReal_one]

private theorem capCutoff_smooth : SmoothCompactAmplitude (graphBall d) (capCutoff d) := by
  have hs : tsupport (capCutoff d) = tsupport (capBump d : Euclidean d → ℝ) := by
    unfold tsupport
    congr 1
    ext x
    simp [capCutoff, Function.mem_support]
  refine ⟨(Complex.ofRealCLM.contDiff.comp (capBump d).contDiff).contDiffOn, ?_, ?_⟩
  · rw [HasCompactSupport, hs]
    exact (capBump d).hasCompactSupport
  · rw [hs, (capBump d).tsupport_eq]
    exact closedBall_subset_ball (by norm_num [capBump])

private theorem input_le_conjugate {p : ℝ≥0∞} (hd : 0 < d)
    (hp : p ≤ graphInputExponent d) : graphOutputExponent d ≤ ENNReal.conjExponent p := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : (2 * ((d : ℝ) + 2) / ((d : ℝ) + 4)).HolderConjugate
      (2 * ((d : ℝ) + 2) / (d : ℝ)) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨?_, ?_⟩
    · apply (lt_div_iff₀ (by positivity)).2
      linarith
    · field_simp
      ring
  have he : ENNReal.HolderConjugate (graphInputExponent d) (graphOutputExponent d) :=
    hreal.ennrealOfReal
  have hi : 1 ≤ graphInputExponent d :=
    ENNReal.HolderConjugate.one_le _ (graphOutputExponent d)
  have hc := ENNReal.HolderConjugate.conjExponent hi
  rw [ENNReal.HolderConjugate.unique (graphInputExponent d) (graphOutputExponent d)
    (ENNReal.conjExponent (graphInputExponent d))]
  exact add_le_add_right (ENNReal.inv_le_inv.2 (tsub_le_tsub_right hp 1)) 1

private def capCoordinates (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)) :
    Euclidean (d + 1) ≃ₜ Spacetime d :=
  e.symm.toHomeomorph.trans
    ((splitCoordinates d).toHomeomorph.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euclidean d) ℝ).toHomeomorph.trans
        (Homeomorph.prodComm (Euclidean d) ℝ)))

private theorem capCoordinates_apply (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (y : Euclidean (d + 1)) :
    capCoordinates e y = ((splitCoordinates d (e.symm y)).snd,
      (splitCoordinates d (e.symm y)).fst) := rfl

private theorem capCoordinates_measurePreserving
    (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)) :
    MeasurePreserving (capCoordinates e) volume (spacetimeVolume d) := by
  change MeasurePreserving
    (Prod.swap ∘ (fun x => WithLp.ofLp (splitCoordinates d x)) ∘ e.symm)
    volume ((volume : Measure ℝ).prod volume)
  have h := (split_coordinates_measure_preserving d).comp (sphere_isometry_volume e.symm)
  rw [Measure.volume_eq_prod] at h
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (Euclidean d)))
    (ν := (volume : Measure ℝ))).comp h

private def wave (z : Spacetime d) (x : Euclidean d) : ℂ :=
  Complex.exp ((2 * Real.pi * (dot z.2 x + z.1 * sphereHeight x) : ℝ) * Complex.I)

private theorem continuous_wave : Continuous (fun z : Spacetime d × Euclidean d => wave z.1 z.2) := by
  unfold wave
  change Continuous (fun z : (ℝ × Euclidean d) × Euclidean d =>
    Complex.exp ((2 * Real.pi * (inner ℝ z.1.2 z.2 + z.1.1 *
      Real.sqrt (1 - ‖z.2‖ ^ 2)) : ℝ) * Complex.I))
  fun_prop

private theorem norm_wave (z : Spacetime d) (x : Euclidean d) : ‖wave z x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private theorem chart_dot (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (y : Euclidean (d + 1)) {x : Euclidean d} (hx : x ∈ graphBall d) :
    dot y (e (sphereGraph x).val) =
      dot (capCoordinates e y).2 x + (capCoordinates e y).1 * sphereHeight x := by
  rw [capCoordinates_apply]
  change inner ℝ y (e (sphereGraph x).val) = _
  rw [← e.symm.inner_map_map, e.symm_apply_apply, ← (splitCoordinates d).inner_map_map,
    sphereGraph_coord (mem_ball_zero_iff.1 hx), WithLp.prod_inner_apply]
  simp [dot, Specs.AN06.Fourier.dot, RCLike.inner_apply, mul_comm]

private theorem fourier_on_chart (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (F : Schwartz (d + 1)) {x : Euclidean d} (hx : x ∈ graphBall d) :
    integralFourier F (e (sphereGraph x).val) =
      ∫ z, F ((capCoordinates e).symm z) * star (wave z x) ∂spacetimeVolume d := by
  rw [← (capCoordinates_measurePreserving e).integral_comp
    (capCoordinates e).measurableEmbedding, integralFourier_apply]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [(capCoordinates e).symm_apply_apply, chart_dot e y hx]
  congr 1
  rw [wave, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
    Complex.ofReal_ofNat, map_ofNat]
  ring

private theorem norm_integral_pairing_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g : X → ℂ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ‖∫ x, f x * star (g x) ∂μ‖ ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have hg' : MemLp (fun x => star (g x)) q μ := hg.star
  have hstar : eLpNorm (fun x => star (g x)) q μ = eLpNorm g q μ := eLpNorm_star
  have hmul : MemLp (fun x => f x * star (g x)) 1 μ := hf.fun_mul hg'
  have hnorm : eLpNorm (fun x => f x * star (g x)) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    simpa only [one_mul, hstar] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := p) (q := q) (r := 1)
        (fun a b : ℂ => a * b) 1 (fun ha hb => ha.mul hb)
        hf.aestronglyMeasurable hg'.aestronglyMeasurable
        (ae_of_all _ fun x => by simp [enorm_mul]))
  calc
    _ = ‖∫ x, f x * star (g x) ∂μ‖ₑ.toReal := (toReal_enorm (_ : ℂ)).symm
    _ ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal := by
      apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
      exact (enorm_integral_le_lintegral_enorm _).trans
        ((eLpNorm_one_eq_lintegral_enorm hmul.aestronglyMeasurable).symm.trans_le hnorm)
    _ = _ := ENNReal.toReal_mul

private theorem wave_pairing {f : Spacetime d → ℂ} {k : Euclidean d → ℂ}
    (hf : Integrable f (spacetimeVolume d))
    (hk : Integrable k ((volume : Measure (Euclidean d)).restrict (graphBall d))) :
    (∫ z, f z * star (∫ x in graphBall d, wave z x * k x) ∂spacetimeVolume d) =
    ∫ x in graphBall d, (∫ z, f z * star (wave z x) ∂spacetimeVolume d) * star (k x) := by
  let μ := spacetimeVolume d
  let ν := (volume : Measure (Euclidean d)).restrict (graphBall d)
  have : SFinite μ := by unfold μ spacetimeVolume; infer_instance
  have h : Integrable (Function.uncurry fun z x => f z * star (wave z x) * star (k x))
      (μ.prod ν) := by
    apply (hf.mul_prod hk).mono
    · exact (hf.aestronglyMeasurable.comp_fst.mul
        continuous_wave.aestronglyMeasurable.star).mul (hk.aestronglyMeasurable.comp_snd.star)
    · exact ae_of_all _ fun a => by simp [Function.uncurry, norm_wave]
  change (∫ z, f z * star (∫ x, wave z x * k x ∂ν) ∂μ) = _
  calc
    _ = ∫ z, ∫ x, f z * star (wave z x) * star (k x) ∂ν ∂μ := by
      congr with z
      simp only [Complex.star_def, ← integral_conj, map_mul, ← integral_const_mul, mul_assoc]
    _ = ∫ x, ∫ z, f z * star (wave z x) * star (k x) ∂μ ∂ν := integral_integral_swap h
    _ = _ := by
      simp only [integral_mul_const]
      rfl

private theorem norm_sq_eq_integral_mul_star {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : X → ℂ} (hk : MemLp k 2 μ) :
    (‖hk.toLp k‖ ^ 2 : ℝ) = (∫ x, k x * star (k x) ∂μ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change Complex.re _ = Complex.re _
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp] with x hx
  rw [hx]
  rfl

private theorem continuous_fourier (F : Schwartz d) : Continuous (integralFourier F) := by
  convert (schwartzFourier d F).continuous using 1
  exact funext fun x => (schwartzFourier_apply F x).symm

private def chartFourier (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (F : Schwartz (d + 1)) (x : Euclidean d) : ℂ :=
  integralFourier F (e (sphereGraph x).val)

private theorem chartFourier_measurable (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (F : Schwartz (d + 1)) : Measurable (chartFourier e F) :=
  (continuous_fourier F).measurable.comp
    (e.continuous.measurable.comp (measurable_subtype_coe.comp sphereGraph_measurable))

private theorem chartFourier_memLp (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (F : Schwartz (d + 1)) (p : ℝ≥0∞) :
    MemLp (chartFourier e F) p (volume.restrict (graphBall d)) := by
  have : IsFiniteMeasure ((volume : Measure (Euclidean d)).restrict (graphBall d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact MemLp.of_bound (chartFourier_measurable e F).aestronglyMeasurable _
    (ae_of_all _ fun x => Real.norm_fourier_le_integral_norm
      (F : Euclidean (d + 1) → ℂ) (e (sphereGraph x).val))

private theorem capFourier_le {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ h : PatchL2 (graphBall d),
      MemLp (graphExtension (graphBall d) sphereHeight (capCutoff d) h)
          (ENNReal.conjExponent p) (spacetimeVolume d) ∧
      (eLpNorm (graphExtension (graphBall d) sphereHeight (capCutoff d) h)
          (ENNReal.conjExponent p) (spacetimeVolume d)).toReal ≤ C * ‖h‖)
    (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)) (F : Schwartz (d + 1)) :
    (eLpNorm (chartFourier e F) 2 (volume.restrict (capBall d))).toReal ≤
      C * (eLpNorm F p volume).toReal := by
  -- Test the extension with the restriction itself, truncated to the coordinate cap.
  let ν := (volume : Measure (Euclidean d)).restrict (graphBall d)
  have hcap : MeasurableSet (capBall d) := measurableSet_ball
  let k := (capBall d).indicator (chartFourier e F)
  have hk : MemLp k 2 ν := (chartFourier_memLp e F 2).indicator hcap.nullMeasurableSet
  let h := hk.toLp k
  have hk1 : Integrable k ν := memLp_one_iff_integrable.1
    ((chartFourier_memLp e F 1).indicator hcap.nullMeasurableSet)
  let f : Spacetime d → ℂ := F ∘ (capCoordinates e).symm
  have hcoords : MeasurePreserving (capCoordinates e).symm (spacetimeVolume d) volume :=
    (capCoordinates_measurePreserving e).symm (capCoordinates e).toMeasurableEquiv
  have hf : Integrable f (spacetimeVolume d) :=
    (hcoords.integrable_comp_emb (capCoordinates e).symm.measurableEmbedding).2 F.integrable
  have hfp : MemLp f p (spacetimeVolume d) := (F.memLp p volume).comp_measurePreserving hcoords
  have hfn : eLpNorm f p (spacetimeVolume d) = eLpNorm F p volume :=
    eLpNorm_comp_measurePreserving F.continuous.aestronglyMeasurable hcoords
  let E := graphExtension (graphBall d) sphereHeight (capCutoff d) h
  have heq (z : Spacetime d) : E z = ∫ x, wave z x * k x ∂ν := by
    change (∫ x, wave z x * (capCutoff d x * h x) ∂ν) = _
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with x hx
    change h x = k x at hx
    rw [hx]
    by_cases hx' : x ∈ capBall d
    · rw [capCutoff_eq_one hx', one_mul]
    · simp [k, indicator_of_notMem hx']
  have hpair : (∫ z, f z * star (E z) ∂spacetimeVolume d) =
      ∫ x, k x * star (k x) ∂ν := by
    simp only [heq]
    rw [wave_pairing hf hk1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (graphBall d))]
      with x hx
    change (∫ z, F ((capCoordinates e).symm z) * star (wave z x) ∂spacetimeVolume d) *
      star (k x) = k x * star (k x)
    rw [← fourier_on_chart e F hx]
    by_cases hx' : x ∈ capBall d
    · simp [k, hx', chartFourier]
    · simp [k, hx']
  have hpq := ENNReal.HolderConjugate.conjExponent hp
  have hsq : ‖h‖ ^ 2 ≤ (eLpNorm F p volume).toReal * (C * ‖h‖) := calc
    ‖h‖ ^ 2 = (∫ x, k x * star (k x) ∂ν).re := norm_sq_eq_integral_mul_star hk
    _ ≤ ‖∫ z, f z * star (E z) ∂spacetimeVolume d‖ := by
      rw [hpair]
      exact Complex.re_le_norm _
    _ ≤ (eLpNorm F p volume).toReal * (C * ‖h‖) := by
      calc
        _ ≤ (eLpNorm f p (spacetimeVolume d)).toReal *
            (eLpNorm E (ENNReal.conjExponent p) (spacetimeVolume d)).toReal :=
          norm_integral_pairing_le hfp (hbound h).1
        _ ≤ _ := by
          rw [hfn]
          exact mul_le_mul_of_nonneg_left (hbound h).2 ENNReal.toReal_nonneg
  have hn : ‖h‖ = (eLpNorm (chartFourier e F) 2 (volume.restrict (capBall d))).toReal := by
    rw [Lp.norm_toLp k hk, eLpNorm_indicator_eq_eLpNorm_restrict hcap.nullMeasurableSet,
      Measure.restrict_restrict_of_subset capBall_subset_graphBall]
  rw [← hn]
  by_cases hz : ‖h‖ = 0
  · rw [hz]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    convert hsq using 1 <;> ring

private def sphereFourier (F : Schwartz d) (w : UnitSphere d) : ℂ :=
  integralFourier F w.val

private theorem sphereFourier_measurable (F : Schwartz d) : Measurable (sphereFourier F) :=
  (continuous_fourier F).measurable.comp measurable_subtype_coe

private theorem sphereFourier_memLp (F : Schwartz d) :
    MemLp (sphereFourier F) 2 (surfaceMeasure d) := by
  have : IsFiniteMeasure (surfaceMeasure d) := by
    unfold surfaceMeasure Specs.AN06.Restriction.surfaceMeasure
    infer_instance
  exact MemLp.of_bound (sphereFourier_measurable F).aestronglyMeasurable _
    (ae_of_all _ fun w => Real.norm_fourier_le_integral_norm (F : Euclidean d → ℂ) w.val)

private def capDensityBound : ℝ := (Real.sqrt (1 - (1 / 2) ^ 2))⁻¹

private def capDensityFactor : ℝ≥0∞ := ENNReal.ofReal capDensityBound ^ (1 / 2 : ℝ)

private theorem capDensityFactor_ne_top : capDensityFactor ≠ ⊤ :=
  (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne

private theorem rotatedCap_bound (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1))
    (F : Schwartz (d + 1)) :
    (eLpNorm (sphereFourier F) 2
      ((surfaceMeasure (d + 1)).restrict (sphereIsometry e '' northCap (1 / 2)))).toReal ≤
    capDensityFactor.toReal * (eLpNorm (chartFourier e F) 2
      (volume.restrict (capBall d))).toReal := by
  -- Pull the rotated surface measure back to the graph, then dominate its density.
  let ν := (volume : Measure (Euclidean d)).restrict (capBall d)
  let w := fun x : Euclidean d => ENNReal.ofReal (sphereDensity x)
  have hmeasure : ν.withDensity w ≤ ENNReal.ofReal capDensityBound • ν := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (capBall d))] with x hx
    exact ENNReal.ofReal_le_ofReal
      (sphere_density_bounds (by norm_num : (1 / 2 : ℝ) < 1) x (ball_subset_closedBall hx)).2
  have he := (sphere_isometry_surface e).restrict_image_emb
    (sphereHomeomorph e).measurableEmbedding (northCap (1 / 2))
  have hm : Measurable ((sphereFourier F) ∘ sphereIsometry e) :=
    (sphereFourier_measurable F).comp (sphere_isometry_surface e).measurable
  rw [← eLpNorm_comp_measurePreserving (p := 2) (sphereFourier_measurable F).aestronglyMeasurable he,
    sphere_graph_measure (by norm_num : (1 / 2 : ℝ) ≤ 1),
    eLpNorm_map_measure hm.aestronglyMeasurable sphereGraph_measurable.aemeasurable]
  change (eLpNorm (chartFourier e F) 2 (ν.withDensity w)).toReal ≤ _
  rw [← ENNReal.toReal_mul]
  have hh := (chartFourier_memLp e F 2).mono_measure (Measure.restrict_mono_set _ capBall_subset_graphBall)
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top capDensityFactor_ne_top hh.eLpNorm_ne_top)
  refine (eLpNorm_mono_measure _ hmeasure).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
  norm_num [capDensityFactor, smul_eq_mul, ν]

private theorem eLpNorm_finite_cover_le {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (s : Finset I) (A : I → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hcover : (⋃ i ∈ s, A i) = univ) :
    eLpNorm f 2 μ ≤ ∑ i ∈ s, eLpNorm f 2 (μ.restrict (A i)) := by
  let g (i : I) := (A i).indicator fun x => ‖f x‖
  have hnonneg (i : I) (x : X) : 0 ≤ g i x :=
    indicator_nonneg (fun x _ => norm_nonneg (f x)) x
  have hpoint (x : X) : ‖f x‖ ≤ (∑ i ∈ s, g i) x := by
    have hx : x ∈ ⋃ i ∈ s, A i := by rw [hcover]; trivial
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    rw [Finset.sum_apply]
    calc
      ‖f x‖ = g i x := (indicator_of_mem hxi (fun x => ‖f x‖)).symm
      _ ≤ _ := Finset.single_le_sum (fun j _ => hnonneg j x) hi
  calc
    _ ≤ eLpNorm (∑ i ∈ s, g i) 2 μ := eLpNorm_mono_ae_real hf (ae_of_all _ hpoint)
    _ ≤ ∑ i ∈ s, eLpNorm (g i) 2 μ := eLpNorm_sum_le one_le_two
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (hA i hi).nullMeasurableSet,
        eLpNorm_norm _ (hf.mono_measure Measure.restrict_le_self)]

/-- The spherical restriction estimate follows from the curved graph extension bound. -/
theorem restriction_bound_conditional (extensionBound : extensionBoundType) :
    Specs.AN06.Restriction.SphereBound.restrictionBoundType := by
  intro n hn p hp hp'
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 0 < d := by omega
  have hpin : p ≤ graphInputExponent d := by
    convert hp' using 1
    unfold graphInputExponent
    push_cast
    ring_nf
  have hq := input_le_conjugate hd hpin
  obtain ⟨C, hC, hext⟩ := extensionBound (sphereHeight_curved hd) (capCutoff_smooth (d := d))
  obtain ⟨s, hs⟩ := finite_cap_cover (d := d) (by norm_num : 0 < (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let A (e : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)) :=
    sphereIsometry e '' northCap (1 / 2)
  let B := capDensityFactor.toReal * C
  have hB : 0 ≤ B := mul_nonneg ENNReal.toReal_nonneg hC.le
  refine ⟨((s.card : ℝ) + 1) * (B + 1), by positivity, fun F => ⟨sphereFourier_memLp F, ?_⟩⟩
  let g := sphereFourier F
  let μ := surfaceMeasure (d + 1)
  change (eLpNorm g 2 μ).toReal ≤ _
  have hA (e) (_ : e ∈ s) : MeasurableSet (A e) := by
    apply (sphereHomeomorph e).measurableEmbedding.measurableSet_image.mpr
    exact (isOpen_northCap (1 / 2)).measurableSet
  have hnorm (e) : (eLpNorm g 2 (μ.restrict (A e))).toReal ≤ B * (eLpNorm F p volume).toReal :=
    calc
      _ ≤ capDensityFactor.toReal * (eLpNorm (chartFourier e F) 2
          (volume.restrict (capBall d))).toReal := rotatedCap_bound e F
      _ ≤ capDensityFactor.toReal * (C * (eLpNorm F p volume).toReal) :=
        mul_le_mul_of_nonneg_left (capFourier_le hp hC.le (hext _ hq) e F) ENNReal.toReal_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  have hfin (e) : eLpNorm g 2 (μ.restrict (A e)) ≠ ⊤ :=
    ((sphereFourier_memLp F).mono_measure Measure.restrict_le_self).eLpNorm_ne_top
  have hsum := eLpNorm_finite_cover_le (μ := μ)
    (sphereFourier_measurable F).aestronglyMeasurable s A hA hs
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun e _ => hfin e)) hsum
  rw [ENNReal.toReal_sum (fun e _ => hfin e)] at hreal
  calc
    _ ≤ ∑ e ∈ s, (eLpNorm g 2 (μ.restrict (A e))).toReal := hreal
    _ ≤ ∑ _e ∈ s, B * (eLpNorm F p volume).toReal := Finset.sum_le_sum fun e _ => hnorm e
    _ = ((s.card : ℝ) * B) * (eLpNorm F p volume).toReal := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
    _ ≤ _ := by
      gcongr <;> linarith

end
end AN06.Restriction.SphereBound

theorem _root_.«AN06».«Restriction».«SphereBound».«restriction_bound» : _root_.«Specs».«AN06».«Restriction».«SphereBound».«restrictionBoundType» :=
  @_root_.«AN06».«Restriction».«SphereBound».«restriction_bound_conditional» (@_root_.«AN06».«Restriction».«CurvedGraphExtension».«extension_bound»)
