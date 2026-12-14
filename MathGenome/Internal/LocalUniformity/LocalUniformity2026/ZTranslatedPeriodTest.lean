import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZTranslatedPeriodTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Weak
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

namespace LocalUniformity.Eisenstein.ZTranslatedPeriodTest

open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec ZHeightTestSpec
open ZTranslatedPeriodTestSpec
open KubSpec (Group level)
open WeakSpec (HasResidue IsLocalContinuation)
open CuspSpec (coordinatesAt elementNorm)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel

open private affinePlane affinePlane_continuous map_affinePlane_volume from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
open private productCoordinates productCoordinates_preserving productCoordinates_height
  productCoordinates_horizontal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
open private projection_measurable integralAction_measurable projection_on_upper integralAction_upper
  pullback_measure_le lp_pullback horizontal_continuous integralAction_det from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
open private frame_quotient_volume meromorphic_map residue_map
  height_kernel_differentiable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open private critical_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Weak

private theorem level_embedding : embedding level = 9 := by
  rw [show level = (9 : Integer) by decide, map_ofNat]

private theorem area_eq :
    translatedPeriodCell.area = normSquared (embedding level) * (Real.sqrt 3 / 2) := by
  simp only [translatedPeriodCell, PeriodCell.area,
    level_embedding, Complex.mul_re, Complex.mul_im, omega_coordinates.2,
    normSquared]
  norm_num
  rw [abs_of_nonneg (by positivity)]
  ring

private theorem area_pos : 0 < translatedPeriodCell.area := by
  rw [area_eq, level_embedding]
  have hn : (9 : ℂ) ≠ 0 := by norm_num
  exact mul_pos (pow_pos (norm_pos_iff.mpr hn) 2) (by positivity)

private def horizontalMap := affinePlane (embedding level) 0

private theorem horizontalMap_injective : Function.Injective horizontalMap := by
  intro t u h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [horizontalMap, affinePlane, level_embedding, Complex.mul_im, Complex.mul_re,
    omega_coordinates.2] at hi hr
  rw [hi] at hr
  exact Prod.ext (by linarith) hi

private theorem horizontalMap_image :
    horizontalMap '' (Icc 0 1 ×ˢ Icc 0 1) = translatedPeriodCell.region := by
  congr 1
  funext t
  simp [horizontalMap, affinePlane, translatedPeriodCell, mul_add]
  ring

private instance squareMeasure_finite : IsFiniteMeasure squareMeasure :=
  ⟨by
    rw [squareMeasure, Measure.restrict_apply_univ]
    exact ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := volume)).trans_le'
      (measure_mono (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))⟩

private theorem map_square :
    Measure.map horizontalMap squareMeasure =
      (ENNReal.ofReal translatedPeriodCell.area)⁻¹ • volume.restrict translatedPeriodCell.region := by
  let V : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have he : horizontalMap '' V = translatedPeriodCell.region := horizontalMap_image
  have hc : Continuous horizontalMap := affinePlane_continuous (embedding level) 0
  have hm : MeasurableSet translatedPeriodCell.region := by
    rw [← he]
    exact ((isCompact_Icc.prod isCompact_Icc).image hc).isClosed.measurableSet
  have hinv : horizontalMap ⁻¹' translatedPeriodCell.region = V := by
    rw [← he, preimage_image_eq _ horizontalMap_injective]
  have hsq : squareMeasure = volume.restrict V := by
    apply Measure.restrict_congr_set
    exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  rw [hsq, ← hinv, ← Measure.restrict_map hc.measurable hm]
  unfold horizontalMap
  rw [map_affinePlane_volume _ _ (by rw [level_embedding]; norm_num), ← area_eq,
    Measure.restrict_smul, ENNReal.ofReal_inv_of_pos area_pos]

private theorem prism_coordinates_eq :
    prismCoordinates = productCoordinates ∘ Prod.map id horizontalMap := by
  funext t
  change coordinatesAt (embedding level * ((t.2.1 : ℂ) + (t.2.2 : ℂ) * omega)) t.1 =
    productCoordinates (t.1, horizontalMap t.2)
  unfold horizontalMap affinePlane
  rw [add_zero]
  ext i
  fin_cases i <;> rfl

private theorem prism_coordinates_measurable : Measurable prismCoordinates := by
  rw [prism_coordinates_eq]
  exact productCoordinates.measurable.comp
    (measurable_id.prodMap (affinePlane_continuous _ _).measurable)

theorem prism_coordinates_measure : prismCoordinatesMeasureStatement := by
  intro a b
  have he : productCoordinates ⁻¹' prism translatedPeriodCell a b =
      Icc a b ×ˢ translatedPeriodCell.region := by
    ext p
    simp [prism, productCoordinates_horizontal, productCoordinates_height, and_comm]
  have hregion : MeasurableSet translatedPeriodCell.region := by
    rw [← horizontalMap_image]
    exact ((isCompact_Icc.prod isCompact_Icc).image (affinePlane_continuous _ _)).isClosed.measurableSet
  have hm : MeasurableSet (prism translatedPeriodCell a b) := by
    change MeasurableSet (horizontal ⁻¹' translatedPeriodCell.region ∩
      (fun p : Coordinates => p 2) ⁻¹' Icc a b)
    exact (horizontal_continuous.measurable hregion).inter ((measurable_pi_apply 2) measurableSet_Icc)
  have hmap : Measurable horizontalMap := (affinePlane_continuous _ _).measurable
  rw [prism_coordinates_eq, ← Measure.map_map productCoordinates.measurable
    (measurable_id.prodMap hmap)]
  unfold prismMeasure
  rw [← Measure.map_prod_map _ _ measurable_id hmap,
    Measure.map_id, map_square, Measure.prod_smul_right, Measure.map_smul,
    Measure.prod_restrict, ← Measure.volume_eq_prod, ← he,
    ← Measure.restrict_map productCoordinates.measurable hm, productCoordinates_preserving.map_eq] <;>
    first | rfl | exact productCoordinates.measurable.aemeasurable

theorem prism_fubini : prismFubiniStatement := by
  intro a b f hf
  have hi : Integrable f (Measure.map prismCoordinates (prismMeasure a b)) := by
    rw [prism_coordinates_measure]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr area_pos).ne')
  have hf' := hi.comp_aemeasurable prism_coordinates_measurable.aemeasurable
  change (∫ y in Icc a b, ∫ t, (f ∘ prismCoordinates) (y, t) ∂squareMeasure) = _
  rw [← integral_prod _ hf']
  change (∫ p, f (prismCoordinates p) ∂prismMeasure a b) = _
  rw [← integral_map prism_coordinates_measurable.aemeasurable
    hi.aestronglyMeasurable, prism_coordinates_measure, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal area_pos.le, Complex.real_smul,
    Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem cartesian_pullback_bound {H : Subgroup Group} {m : Integer}
    (hgeo : Geometry H m) (d : VolumeFrame H) (g : Group) {a b : ℝ} (ha : 0 < a)
    {W : Set (OrbitSpace H)} (hW : IsOpen W)
    (hsub : translatedProjection H g '' prism translatedPeriodCell a b ⊆ W) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      (prismMeasure a b).map (translatedProjection H g ∘ prismCoordinates) ≤
        c • d.measure.restrict W := by
  let j := translatedProjection H g
  have hj : Measurable j := (projection_measurable H).comp (integralAction_measurable g)
  obtain ⟨c, hc, hle⟩ := pullback_measure_le hgeo.2.2.1
    (frame_quotient_volume hgeo.2.2.1 d) g translatedPeriodCell ha hW hsub
  let k := (ENNReal.ofReal translatedPeriodCell.area)⁻¹
  have hk : k ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr area_pos).ne'
  refine ⟨k * c, ENNReal.mul_ne_top hk hc, ?_⟩
  change Measure.map (j ∘ prismCoordinates) _ ≤ _
  rw [← Measure.map_map hj prism_coordinates_measurable, prism_coordinates_measure,
    Measure.map_smul _ hj.aemeasurable, ← smul_smul]
  exact Measure.le_iff.mpr (fun S hS => by
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact hle S)

theorem translated_prism_pullback : translatedPrismPullbackStatement := by
  intro H m hgeo d g a b ha hab W hW hsub p
  have hp : Measurable p := ((projection_measurable H).comp (integralAction_measurable g)).comp
    prism_coordinates_measurable
  obtain ⟨c, hc, hle⟩ := cartesian_pullback_bound hgeo d g ha hW hsub
  exact ⟨⟨hp, Measure.absolutelyContinuous_of_le_smul hle⟩, lp_pullback hp hc hle⟩

private theorem convergence_open : IsOpen convergenceDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem three_mem_convergence : (3 : ℂ) ∈ convergenceDomain := by
  change (2 : ℝ) < (3 : ℂ).re
  norm_num

private theorem matching_germs {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F G : ℂ → V} (hF : MeromorphicOn F continuationDomain)
    (hG : MeromorphicOn G continuationDomain) (he : F =ᶠ[𝓝[≠] (3 : ℂ)] G) :
    F =ᶠ[𝓝[≠] criticalParameter] G := by
  have hconv : Convex ℝ continuationDomain := convex_halfSpace_re_gt _
  have h₃ : (3 : ℂ) ∈ continuationDomain := by
    change (7 / 6 : ℝ) < (3 : ℂ).re
    norm_num
  have hz : (fun z => F z - G z) =ᶠ[𝓝[≠] (3 : ℂ)] 0 := he.mono fun z hz => sub_eq_zero.mpr hz
  have hc := (hF.sub hG).meromorphicOrderAt_eq_top_of_isPreconnected
    hconv.isPreconnected h₃ critical_mem (meromorphicOrderAt_eq_top_iff.mpr hz)
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hc] with z hz
  exact sub_eq_zero.mp hz

private theorem local_germ_eq {H : Subgroup Group} {d : VolumeFrame H}
    {ν : Character} {π : PrimaryPrime} {χ : OrbitSpace H → ℂ} {F G : ℂ → EnergySpace d}
    (hinj : Function.Injective (scalarMap d))
    (hF : IsLocalContinuation ν π ![1, 0, 0] χ F)
    (hG : IsLocalContinuation ν π ![1, 0, 0] χ G) :
    F =ᶠ[𝓝[≠] criticalParameter] G := by
  apply matching_germs hF.1 hG.1
  filter_upwards [hF.2 _ three_mem_convergence, hG.2 _ three_mem_convergence] with z hz hw
  obtain ⟨f, hf, hfr⟩ := hz
  obtain ⟨g, hg, hgr⟩ := hw
  have he : f = g := by
    funext x
    obtain ⟨p, rfl⟩ := Quot.mk_surjective x
    exact (hf p).trans (hg p).symm
  apply hinj
  exact Lp.ext (hfr.trans (he ▸ hgr.symm))

theorem raw_residue : rawResidueStatement := by
  intro ν π H hgeo hinv d
  obtain ⟨e⟩ := ZEnergy.ends H _ hgeo 2 le_rfl
  obtain ⟨V, _, S, U, hc, _, _, hU, hUord, hlocal⟩ :=
    Weak.pole_order ν π ![1, 0, 0] H hgeo hinv 2 le_rfl d e
  obtain ⟨rU, hrU⟩ := Weak.exists_residue_of_order (hU _ critical_mem)
    (hUord 1 (Weak.cutoff_has_at_most_simple_pole le_rfl hc))
  obtain ⟨W, _, _, hW, _, _⟩ := Weak.cutoff_residue_profile le_rfl hc
  refine ⟨fun x => scalarMap d rU.val x + W x, ?_⟩
  intro χ hχ
  obtain ⟨F, hF, hrep, _, hbound⟩ := hlocal χ hχ
  obtain ⟨rF, hrF⟩ := Weak.exists_residue_of_order (hF.1 _ critical_mem) hbound
  refine ⟨⟨F, hF⟩, fun G hG => ⟨rF, ?_, ?_⟩⟩
  · have he := local_germ_eq (ZEnergy.weak_gradient H _ hgeo d).1 hF hG
    exact hrF.congr' (he.mono fun z hz => congrArg ((z - criticalParameter) • ·) hz)
  · exact Weak.localized_residue_representation hrU hrF hW (hrep _ critical_mem)

private def testPhase (h : Integer) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  phase (frequency h * horizontal (prismCoordinates p))

private theorem phase_continuous : Continuous phase := by
  unfold phase trace additivePhase
  fun_prop

private theorem testPhase_continuous (h : Integer) : Continuous (testPhase h) := by
  have hpr : Continuous prismCoordinates := by
    unfold prismCoordinates squareCoordinates coordinatesAt
    fun_prop
  exact phase_continuous.comp (continuous_const.mul (horizontal_continuous.comp hpr))

private def pairOnPrism (a b : ℝ) (h : Integer) (φ : ℝ → ℂ)
    (f : ℝ × (ℝ × ℝ) → ℂ) : ℂ :=
  ∫ y in Icc a b, (∫ t, f (y, t) * star (testPhase h (y, t)) ∂squareMeasure) * φ y

private theorem pairOnPrism_congr {a b : ℝ} {h : Integer} {φ : ℝ → ℂ}
    {f q : ℝ × (ℝ × ℝ) → ℂ} (he : f =ᵐ[prismMeasure a b] q) :
    pairOnPrism a b h φ f = pairOnPrism a b h φ q := by
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod he] with y hy
  congr 1
  exact integral_congr_ae (hy.mono fun t ht => congrArg (fun w => w * star (testPhase h (y, t))) ht)

open private norm_phase phase_integral from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem prism_functional {a b : ℝ} (h : Integer) {φ : ℝ → ℂ}
    (hφ : Continuous φ) :
    ∃ L : L2 (prismMeasure a b) →L[ℂ] ℂ, ∀ r,
      L r = pairOnPrism a b h φ r := by
  let μ := prismMeasure a b
  let w (p : ℝ × (ℝ × ℝ)) := testPhase h p * star (φ p.1)
  have hw : Continuous w := (testPhase_continuous h).mul (continuous_star.comp (hφ.comp continuous_fst))
  let : IsFiniteMeasure μ := by unfold μ prismMeasure; infer_instance
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  have hm : MemLp w 2 μ := MemLp.of_bound hw.aestronglyMeasurable C (by
    have hae : ∀ᵐ p ∂μ, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with p hp
    simpa [w, testPhase, norm_mul, norm_phase] using hC p.1 hp)
  let L := innerSL ℂ (hm.toLp w)
  refine ⟨L, fun r => ?_⟩
  rw [show L r = _ from innerSL_apply_apply _ _ _, L2.inner_def]
  let F (p : ℝ × (ℝ × ℝ)) := r p * star (testPhase h p) * φ p.1
  have he : (fun p => inner (𝕜 := ℂ) (hm.toLp w p) (r p)) =ᵐ[μ] F := by
    filter_upwards [hm.coeFn_toLp] with p hp
    rw [RCLike.inner_apply, hp]
    simp [w, F, mul_comm, mul_left_comm]
  rw [integral_congr_ae he]
  change (∫ p, F p ∂(volume.restrict (Icc a b)).prod squareMeasure) = _
  rw [integral_prod _ ((L2.integrable_inner (hm.toLp w) r).congr he)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (∫ t, (r (y, t) * star (testPhase h (y, t))) * φ y ∂squareMeasure) = _
    rw [integral_mul_const]

private theorem prism_point_mem {a b : ℝ} {p : ℝ × (ℝ × ℝ)}
    (hy : p.1 ∈ Icc a b) (ht : p.2 ∈ Ico 0 1 ×ˢ Ico 0 1) :
    prismCoordinates p ∈ prism translatedPeriodCell a b := by
  rw [prism_coordinates_eq]
  refine ⟨?_, by simpa [Function.comp_def, productCoordinates_height] using hy⟩
  rw [Function.comp_apply, productCoordinates_horizontal]
  refine ⟨p.2, (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self) ht, ?_⟩
  simp [horizontalMap, affinePlane, translatedPeriodCell,
    mul_add]
  ring

private theorem ae_prism_point {a b : ℝ} :
    ∀ᵐ p ∂prismMeasure a b, prismCoordinates p ∈ prism translatedPeriodCell a b := by
  have hy : ∀ᵐ p ∂prismMeasure a b, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have ht : ∀ᵐ p ∂prismMeasure a b, p.2 ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico))
  filter_upwards [hy, ht] with p hp hq
  exact prism_point_mem hp hq

private theorem combination_base (ν : Character) (π : PrimaryPrime) (p : Coordinates) (s : ℂ) :
    combination ν π ![1, 0, 0] p s = E ν p s := by
  simp [ZContinuationInitialEnergySpec.combination, Matrix.cons_val_zero]

private theorem tested_family {ν : Character} {π : PrimaryPrime} {H : Subgroup Group}
    (hgeo : Geometry H (level * π.val)) (d : VolumeFrame H)
    {r₀ : OrbitSpace H → ℂ} (hr₀ : RawResidue d ν π r₀)
    (g : Group) {a b : ℝ} (ha : 0 < a) {χ : OrbitSpace H → ℂ} (hχ : SmoothTest χ)
    (hχone : EqOn χ (fun _ => 1) (translatedProjection H g '' prism translatedPeriodCell a b))
    (h : Integer) {φ : ℝ → ℂ} (hφ : HeightTest a b φ) :
    ∃ M, ExtendsTest ν g h a b φ M ∧ HasResidue M (heightPairing a b φ
      (squareCoefficient h (r₀ ∘ translatedProjection H g))) := by
  obtain ⟨⟨F, hF⟩, hr⟩ := hr₀ χ hχ
  obtain ⟨r, hres, hre⟩ := hr F hF
  let j := translatedProjection H g ∘ prismCoordinates
  have hj : Measurable j := ((projection_measurable H).comp (integralAction_measurable g)).comp
    prism_coordinates_measurable
  obtain ⟨c, hc, hle⟩ := cartesian_pullback_bound hgeo d g ha isOpen_univ
    (subset_univ (translatedProjection H g '' prism translatedPeriodCell a b))
  rw [Measure.restrict_univ] at hle
  have hp : QuasiMeasurePreserving j (prismMeasure a b) d.measure :=
    ⟨hj, Measure.absolutelyContinuous_of_le_smul hle⟩
  obtain ⟨P, hP'⟩ := lp_pullback hj hc hle
  obtain ⟨L, hL⟩ := prism_functional (a := a) (b := b) h hφ.1.continuous
  let A := P.comp (scalarMap d)
  let J := L.comp A
  have hJ : MeromorphicOn (J ∘ F) continuationDomain := meromorphic_map J hF.1
  have hresJ := residue_map J hres
  have hJval : J r = heightPairing a b φ
      (squareCoefficient h (r₀ ∘ translatedProjection H g)) := by
    change L (A r) = _
    rw [hL]
    change pairOnPrism a b h φ (A r) =
      pairOnPrism a b h φ (r₀ ∘ translatedProjection H g ∘ prismCoordinates)
    apply pairOnPrism_congr
    refine (hP' _).trans ?_
    filter_upwards [hp.ae_eq_comp hre, ae_prism_point (a := a) (b := b)] with t ht htmem
    refine ht.trans ?_
    change χ (translatedProjection H g (prismCoordinates t)) *
      r₀ (translatedProjection H g (prismCoordinates t)) = _
    rw [hχone (mem_image_of_mem _ htmem), one_mul]
    rfl
  have hstart : ∀ s ∈ convergenceDomain, J ∘ F =ᶠ[𝓝[≠] s] initialTest ν g h a b φ := by
    intro s hs
    filter_upwards [hF.2 s hs] with z hz
    obtain ⟨f, hf, hfre⟩ := hz
    change L (A (F z)) = _
    rw [hL]
    change pairOnPrism a b h φ (A (F z)) =
      pairOnPrism a b h φ (fun t => E ν (integralAction g (prismCoordinates t)) z)
    apply pairOnPrism_congr
    refine (hP' _).trans ?_
    filter_upwards [hp.ae_eq_comp hfre, ae_prism_point (a := a) (b := b)] with t ht htmem
    have hu : prismCoordinates t ∈ upper := ha.trans_le htmem.2.1
    exact ht.trans (by
      change χ (translatedProjection H g (prismCoordinates t)) *
        f (translatedProjection H g (prismCoordinates t)) = _
      rw [hχone (mem_image_of_mem _ htmem), one_mul]
      unfold translatedProjection
      rw [projection_on_upper _ _ (integralAction_upper g hu), hf, combination_base])
  exact ⟨J ∘ F, ⟨hJ, hstart⟩, hJval ▸ hresJ⟩

theorem tested_translated_residue : testedTranslatedResidueStatement := by
  intro ν π H hgeo d r₀ hr₀ g a b ha hab χ hχ hχone h φ hφ M hM
  obtain ⟨F, hF, hr⟩ := tested_family hgeo d hr₀ g ha hχ hχone h hφ
  have he := matching_germs hF.1 hM.1
    ((hF.2 _ three_mem_convergence).trans (hM.2 _ three_mem_convergence).symm)
  exact hr.congr' (he.mono fun z hz => congrArg ((z - criticalParameter) • ·) hz)


private theorem continuation_open : IsOpen continuationDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem critical_ne_on_convergence {s : ℂ} (hs : s ∈ convergenceDomain) :
    s ≠ criticalParameter := by
  rintro rfl
  norm_num [ZContinuationInitialEnergySpec.convergenceDomain, ZZetaSpec.halfPlane, criticalParameter] at hs

private theorem convergence_eventually {s : ℂ} (hs : s ∈ convergenceDomain) :
    ∀ᶠ z in 𝓝[≠] s, z ∈ convergenceDomain :=
  nhdsWithin_le_nhds (convergence_open.mem_nhds hs)

private theorem analytic_residue_div {N : ℂ → ℂ}
    (hN : AnalyticAt ℂ N criticalParameter) :
    HasResidue (fun s => N s / (s - criticalParameter)) (N criticalParameter) := by
  refine (hN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := {criticalParameter}ᶜ)] with z hz
  rw [smul_eq_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

private theorem height_power_entire {a b : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Differentiable ℂ (fun s : ℂ => heightPairing a b φ (fun y => (y : ℂ) ^ s)) := by
  intro s
  let F (v : ℂ) (y : ℝ) := Complex.exp (Complex.log (y : ℂ) * v) * φ y
  let F' (v : ℂ) (y : ℝ) := Complex.exp (Complex.log (y : ℂ) * v) * Complex.log (y : ℂ) * φ y
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have he (v : ℂ) : heightPairing a b φ (fun y => (y : ℂ) ^ v) = ∫ y, F v y ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ha.trans_le hy.1).ne')]
  simp_rw [he]
  have hlog : ContinuousOn (fun y : ℝ => Complex.log (y : ℂ)) (Icc a b) :=
    have hc : ContinuousOn (fun y : ℝ => (Real.log y : ℂ)) (Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun _ hy => (ha.trans_le hy.1).ne'))
    hc.congr fun _ hy => (Complex.ofReal_log (ha.trans_le hy.1).le).symm
  have hF (v : ℂ) : ContinuousOn (F v) (Icc a b) :=
    (Complex.continuous_exp.comp_continuousOn (hlog.mul continuousOn_const)).mul hφ.continuousOn
  have hF' (v : ℂ) : ContinuousOn (F' v) (Icc a b) :=
    ((Complex.continuous_exp.comp_continuousOn (hlog.mul continuousOn_const)).mul hlog).mul hφ.continuousOn
  let K := Metric.closedBall s 1 ×ˢ Icc a b
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) K := by
    have hl := hlog.comp continuous_snd.continuousOn (fun (p : ℂ × ℝ) (hp : p ∈ K) => hp.2)
    exact ((Complex.continuous_exp.comp_continuousOn
      (hl.mul continuous_fst.continuousOn)).mul hl).mul (hφ.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hK'
  apply HasDerivAt.differentiableAt
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun v => ((hF v).integrableOn_compact isCompact_Icc).aestronglyMeasurable)
    ((hF s).integrableOn_compact isCompact_Icc)
    ((hF' s).integrableOn_compact isCompact_Icc).aestronglyMeasurable
    ?_ (integrable_const C) ?_).2
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy v hv
    exact hC (v, y) ⟨Metric.ball_subset_closedBall hv, hy⟩
  · exact Eventually.of_forall fun y v _ => by
      have hd := (((hasDerivAt_id v).const_mul (Complex.log (y : ℂ))).cexp).mul_const (φ y)
      simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using hd

private theorem square_zero (ν : Character) (g : Group) (s : ℂ)
    (hs : s ∈ convergenceDomain) (y : ℝ) (hy : 0 < y) :
    squareCoefficient 0 (fun p => E ν (integralAction g p) s) y =
      CuspSpec.average ν .base g y s := by
  have hp0 : phase 0 = 1 := by simpa only [map_zero] using phase_integral (0 : Integer)
  simp only [squareCoefficient, frequency,
    map_zero, zero_div, zero_mul, hp0, star_one, mul_one]
  let f (t : ℝ × ℝ) := E ν (integralAction g (squareCoordinates y t)) s
  have hsq : Continuous (squareCoordinates y) := by
    unfold squareCoordinates coordinatesAt
    fun_prop
  have hmaps : MapsTo (squareCoordinates y) univ upper := fun _ _ => hy
  have hg : ContinuousOn (integralAction g) upper := fun p hp =>
    ((Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det g) hp).1.continuousAt).continuousWithinAt
  have hE : ContinuousOn (fun p => E ν p s) upper :=
    ((ZSeries.normal_convergence.1 ν s hs).1.2.2.1).continuousOn
  have hfc : Continuous f := continuousOn_univ.mp
    ((hE.comp hg (integralAction_upper g)).comp hsq.continuousOn hmaps)
  have hf : Integrable f squareMeasure :=
    (hfc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have he : squareMeasure = (volume.restrict (Ico (0 : ℝ) 1)).prod
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    rw [squareMeasure, Measure.prod_restrict,
      Measure.volume_eq_prod]
  change (∫ t, f t ∂squareMeasure) = _
  rw [he, integral_prod _ (he ▸ hf)]
  rfl

private theorem zero_mean_formula (ν : Character) (g : Group) {N : ℂ → ℂ}
    (hN : CuspSpec.IsMeanNumerator (CuspSpec.average ν .base g 1) N)
    {s : ℂ} (hs : s ∈ convergenceDomain) {y : ℝ} (hy : 0 < y) :
    let C := CuspSpec.constantCoefficient ν .base g
    CuspSpec.average ν .base g y s =
      C * (y : ℂ) ^ s + (N s / (s - criticalParameter) - C) * (y : ℂ) ^ (2 - s) := by
  dsimp only
  have h1 := Cusp.factorization ν .base g 1 s zero_lt_one hs
  have h2 := Cusp.factorization ν .base g y s hy hs
  rw [show CuspSpec.planeFactor y s = CuspSpec.planeFactor 1 s * (y : ℂ) ^ (2 - s) by
    unfold CuspSpec.planeFactor
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
    ring] at h2
  rw [hN.2 s hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (critical_ne_on_convergence hs)),
    h1, h2]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  ring

private theorem height_power_integrable {a b : ℝ} (ha : 0 < a) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (s : ℂ) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ s * φ y) (Icc a b) := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  exact (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
    (fun _ hy => Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hy.1))).mul hφ.continuousOn

theorem zero_comparison : zeroComparisonStatement := by
  intro ν g a b ha hab φ hφ N hN
  let J (s : ℂ) := heightPairing a b φ (fun y => (y : ℂ) ^ s)
  let C := CuspSpec.constantCoefficient ν .base g
  let Q (s : ℂ) := (s - criticalParameter) * C * J s +
    (N s - (s - criticalParameter) * C) * J (2 - s)
  have hJ : ∀ s, AnalyticAt ℂ J s :=
    (height_power_entire ha hφ.1.continuous).analyticAt
  have hQ : AnalyticOnNhd ℂ Q continuationDomain := by
    intro s hs
    have hlin : AnalyticAt ℂ (fun z => (z - criticalParameter) * C) s :=
      (analyticAt_id.sub analyticAt_const).mul analyticAt_const
    exact (hlin.mul (hJ s)).add (((hN.1 s hs).sub hlin).mul
      ((hJ (2 - s)).comp (analyticAt_const.sub analyticAt_id)))
  refine ⟨fun s => Q s / (s - criticalParameter), ⟨?_, ?_⟩, ?_⟩
  · exact hQ.meromorphicOn.div (fun s _ => (analyticAt_id.sub analyticAt_const).meromorphicAt)
  · intro s hs
    filter_upwards [convergence_eventually hs] with z hz
    have hzc := sub_ne_zero.mpr (critical_ne_on_convergence hz)
    change Q z / (z - criticalParameter) = initialTest ν g 0 a b φ z
    have he : initialTest ν g 0 a b φ z =
        C * J z + (N z / (z - criticalParameter) - C) * J (2 - z) := by
      unfold initialTest J heightPairing
      rw [← integral_const_mul, ← integral_const_mul]
      rw [← integral_add ((height_power_integrable ha hφ.1.continuous z).const_mul C)
        ((height_power_integrable ha hφ.1.continuous (2 - z)).const_mul _)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
      rw [square_zero ν g z hz y (ha.trans_le hy.1), zero_mean_formula ν g hN hz (ha.trans_le hy.1)]
      ring
    rw [he]
    dsimp [Q]
    field_simp
  · have hr := analytic_residue_div (hQ _ critical_mem)
    convert hr using 1
    simp only [Q, sub_self, zero_mul, zero_add, sub_zero]
    unfold J heightPairing
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

open private argumentScale_pos
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier

private theorem embedding_nonzero {h : Integer} (hh : h ≠ 0) : embedding h ≠ 0 :=
  fun he => hh (embedding_injective (he.trans (map_zero _).symm))

private theorem frequency_norm_pos {h : Integer} (hh : h ≠ 0) :
    0 < normSquared (frequency h) := by
  change 0 < ‖embedding h / embedding level‖ ^ 2
  exact pow_pos (norm_pos_iff.mpr (div_ne_zero (embedding_nonzero hh)
    (by rw [level_embedding]; norm_num))) _

private theorem bessel_scale_pos {h : Integer} (hh : h ≠ 0) :
    0 < 4 * Real.pi * ‖frequency h / lambda‖ := by
  have he : frequency h / lambda = (embedding h / lambda) / embedding level := by
    unfold frequency
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he, norm_div, ← mul_div_assoc]
  exact div_pos (argumentScale_pos hh) (by rw [level_embedding]; norm_num)

private theorem tested_planar_analytic {h : Integer} (hh : h ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    AnalyticOnNhd ℂ (fun s => heightPairing a b φ (fun y => planarFactor h y s))
      continuationDomain := by
  let k := 4 * Real.pi * ‖frequency h / lambda‖
  let q := normSquared (frequency h)
  have hq : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (frequency_norm_pos hh).ne'
  have hB : ∀ s ∈ continuationDomain, DifferentiableAt ℂ BesselSpec.B s := by
    intro s hs
    have hs' : 0 < s.re := (by norm_num : (0 : ℝ) < 7 / 6).trans hs
    have hpol (n : ℕ) : s ≠ -↑n := by
      intro he
      rw [he, Complex.neg_re, Complex.natCast_re] at hs'
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hs'
    have hsq := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hb := Complex.ofReal_ne_zero.mpr (show 0 < 2 * Real.pi / Real.sqrt 3 by positivity).ne'
    unfold BesselSpec.B
    exact ((differentiableAt_const _).div
      ((differentiableAt_const _).mul (Complex.differentiableAt_Gamma s hpol))
      (mul_ne_zero hsq (Complex.Gamma_ne_zero hpol))).mul
      ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hb))
  have he (s : ℂ) : heightPairing a b φ (fun y => planarFactor h y s) =
      (BesselSpec.B s * (q : ℂ) ^ ((s - 1) / 2)) *
        ∫ y in Icc a b, BesselSpec.K (s - 1) (k * y) * ((y : ℂ) * φ y) := by
    unfold heightPairing
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      unfold planarFactor q k
      ring)
  simp_rw [he]
  apply DifferentiableOn.analyticOnNhd _ continuation_open
  intro s hs
  exact (((hB s hs).mul
    (((differentiableAt_id.sub_const 1).div_const 2).const_cpow (Or.inl hq))).mul
      (height_kernel_differentiable ha (bessel_scale_pos hh) hφ s)).differentiableWithinAt

private theorem initial_test_product {ν : Character} {g : Group} {h : Integer}
    {a b : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} {D₀ : ℂ → ℂ}
    (hfourier : ∀ s ∈ convergenceDomain, ∀ y > (0 : ℝ),
      squareCoefficient h (fun p => E ν (integralAction g p) s) y = planarFactor h y s * D₀ s)
    {s : ℂ} (hs : s ∈ convergenceDomain) :
    initialTest ν g h a b φ s = heightPairing a b φ (fun y => planarFactor h y s) * D₀ s := by
  unfold initialTest heightPairing
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
  rw [hfourier s hs y (ha.trans_le hy.1)]
  ring

theorem nonzero_comparison : nonzeroComparisonStatement := by
  intro ν g h hh a b ha hab φ hφ D₀ D A hD hfourier
  let q := (elementNorm h : ℂ) ^ (1 / 6 : ℂ)
  have hq : q ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    exact Or.inl (Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr (embedding_nonzero hh)) 2).ne')
  let J (s : ℂ) := heightPairing a b φ (fun y => planarFactor h y s) / q
  have hJ : AnalyticOnNhd ℂ J continuationDomain :=
    fun s hs => (tested_planar_analytic hh ha hφ.1.continuous s hs).div_const (c := q)
  refine ⟨fun s => J s * D s, ⟨hJ.meromorphicOn.mul hD.1, ?_⟩, ?_⟩
  · intro s hs
    filter_upwards [convergence_eventually hs] with z hz
    rw [hD.2.1 hz]
    change (heightPairing a b φ (fun y => planarFactor h y z) / q) * (q * D₀ z) = _
    rw [show (heightPairing a b φ (fun y => planarFactor h y z) / q) * (q * D₀ z) =
        D₀ z * heightPairing a b φ (fun y => planarFactor h y z) by
      rw [← mul_assoc, div_mul_cancel₀ _ hq, mul_comm]]
    rw [initial_test_product ha hfourier hz, mul_comm]
  · have hj := (hJ _ critical_mem).continuousAt.tendsto.mono_left
      (show 𝓝[≠] criticalParameter ≤ 𝓝 criticalParameter from nhdsWithin_le_nhds)
    have hr : HasResidue (fun s => J s * D s) (J criticalParameter * A) := by
      refine (hj.mul hD.2.2.2).congr' (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul]
      ring
    convert hr using 1
    have hpow : (criticalParameter - 1) / 2 = (1 / 6 : ℂ) := by norm_num [criticalParameter]
    have horder : criticalParameter - 1 = (1 / 3 : ℂ) := by norm_num [criticalParameter]
    have hnorm : normSquared (frequency h) = elementNorm h / elementNorm level := by
      simp [frequency, elementNorm, normSquared, div_pow]
    have hratio : (normSquared (frequency h) : ℂ) ^ (1 / 6 : ℂ) =
        q * (elementNorm level : ℂ) ^ (-(1 / 6 : ℂ)) := by
      rw [hnorm, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by unfold elementNorm normSquared; positivity)
        (by unfold elementNorm normSquared; positivity), Complex.cpow_neg]
      rfl
    unfold J heightPairing
    simp only [div_eq_mul_inv, mul_assoc]
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only [planarFactor, criticalProfile]
      rw [hpow, horder, hratio]
      field_simp


open private prism_compact from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
open private normalized_cutoff_cover quotientBump quotientBump_apply lift_quotientBump_smooth
  liftReal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore

private theorem translated_prism_cutoff {H : Subgroup Group} {m : Integer}
    (hgeo : Geometry H m) (g : Group) {a b : ℝ} (ha : 0 < a) :
    ∃ χ : OrbitSpace H → ℂ, SmoothTest χ ∧
      EqOn χ (fun _ => 1) (translatedProjection H g '' prism translatedPeriodCell a b) := by
  let : T2Space (OrbitSpace H) := hgeo.2.2.1.1
  have hK : IsCompact (translatedProjection H g '' prism translatedPeriodCell a b) := by
    have hu : prism translatedPeriodCell a b ⊆ upper := fun _ hp => ha.trans_le hp.2.1
    have hact : ContinuousOn (integralAction g) upper := fun p hp =>
      ((Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det g) hp).1.continuousAt).continuousWithinAt
    have hproj : ContinuousOn (projection H) upper := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact isQuotientMap_quot_mk.continuous.congr
        (fun p => (projection_on_upper H p.val p.property).symm)
    exact (prism_compact _ _ _).image_of_continuousOn
      ((hproj.comp hact (integralAction_upper g)).mono hu)
  obtain ⟨n, c, ψ, hb, N, _, hKN, hN⟩ := normalized_cutoff_cover hgeo hK
  let bump (i : Fin n) (x : OrbitSpace H) : ℂ := quotientBump (c i) (ψ i) x
  have hs (i : Fin n) : ContDiffOn ℝ ∞ (liftScalar (bump i)) upper :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (lift_quotientBump_smooth hgeo.2.2.1 (c i) (hb i).1 (hb i).2.1 (hb i).2.2)).congr
        (fun x hx => by simp [liftScalar, liftReal, hx, bump])
  have hc (i : Fin n) : HasCompactSupport (bump i) := by
    let K := (Subtype.val : (c i).domain → Coordinates) ⁻¹' tsupport (ψ i)
    have hsub : IsCompact K := (Topology.IsEmbedding.subtypeVal.isCompact_iff).2 (by
      unfold K
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr (hb i).2.2]
      exact (hb i).2.1)
    apply (hsub.image (c i).open_embedding.continuous).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hsub.image (c i).open_embedding.continuous).isClosed
    intro x hx
    by_cases hr : x ∈ range (c i).chartMap
    · obtain ⟨p, rfl⟩ := hr
      exact ⟨p, subset_tsupport (ψ i) (by
        simpa [bump, quotientBump_apply, Function.mem_support] using hx), rfl⟩
    · simp [bump, quotientBump, Function.extend_apply' _ _ _ hr] at hx
  refine ⟨fun x => ∑ i, bump i x, ⟨?_, ?_⟩, ?_⟩
  · have hsum (s : Finset (Fin n)) : HasCompactSupport (fun x => ∑ i ∈ s, bump i x) := by
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact HasCompactSupport.zero (α := OrbitSpace H) (β := ℂ)
      | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (hc i).add ih
    exact hsum Finset.univ
  · apply (ContDiffOn.sum (s := Finset.univ) fun i _ => hs i).congr
    intro p hp
    simp [liftScalar, hp]
  · intro x hx
    change (∑ i, (quotientBump (c i) (ψ i) x : ℂ)) = 1
    rw [← Complex.ofReal_sum, hN x (hKN hx), Complex.ofReal_one]

open private coefficient_equal_of_tests simple_pole_of_residue from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier

private theorem nonzero_planar_test {h : Integer} (hh : h ≠ 0) :
    ∃ φ : ℝ → ℂ, HeightTest 1 2 φ ∧
      heightPairing 1 2 φ (fun y => planarFactor h y criticalParameter) ≠ 0 := by
  let f y := planarFactor h y criticalParameter
  have hk := bessel_scale_pos hh
  have hcont : ContinuousOn f (Icc 1 2) := by
    unfold f planarFactor
    apply (continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
    exact ((Bessel.regularity.2.1 (criticalParameter - 1)).continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn
      (fun y (hy : y ∈ Icc (1 : ℝ) 2) => mul_pos hk (zero_lt_one.trans_le hy.1)))
  have hcrit : criticalParameter - 1 = ((1 / 3 : ℝ) : ℂ) := by norm_num [criticalParameter]
  have hB : BesselSpec.B criticalParameter ≠ 0 := by
    have hp : 0 < criticalParameter.re := by norm_num [criticalParameter]
    have hd : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hb : ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast (show (4 * Real.pi : ℝ) ≠ 0 from
      mul_ne_zero (by norm_num) Real.pi_ne_zero)) (mul_ne_zero hd (Complex.Gamma_ne_zero_of_re_pos hp)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hb))
  have hne (y : ℝ) (hy : y ∈ Icc (1 : ℝ) 2) : f y ≠ 0 := by
    have hy' := zero_lt_one.trans_le hy.1
    have hK : BesselSpec.K (criticalParameter - 1) (4 * Real.pi * ‖frequency h / lambda‖ * y) ≠ 0 := by
      rw [hcrit]
      exact fun he => (Bessel.positivity (1 / 3) _ (mul_pos hk hy')).1.ne' (by rw [he, Complex.zero_re])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (frequency_norm_pos hh).ne'))))
      (Complex.ofReal_ne_zero.mpr hy'.ne')) hK
  by_contra! hn
  have hz := coefficient_equal_of_tests (hcont.integrableOn_compact isCompact_Icc)
    (integrable_zero _ _ _) (fun φ hφ => by
      simpa only [Pi.zero_apply, zero_mul, integral_zero, heightPairing, f] using hn φ hφ)
  have hf : ∀ᵐ y ∂(volume.restrict (Icc (1 : ℝ) 2)), False := by
    filter_upwards [hz, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y he hy
    exact hne y hy he
  have hnz : volume (Icc (1 : ℝ) 2) ≠ 0 := by norm_num [Real.volume_Icc]
  have hnull := ae_iff.mp hf
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hnull
  exact hnz hnull

/-- The order bound for any continuation of the normalized scalar factor follows
from the weak continuation, using one test with nonzero planar transform. -/
theorem normalized_dirichlet_residue (ν : Character) (π : PrimaryPrime) (g : Group)
    (h : Integer) (hh : h ≠ 0) (D₀ D : ℂ → ℂ)
    (hD : MeromorphicOn D continuationDomain)
    (hD₀ : EqOn D (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * D₀ s) convergenceDomain)
    (hfourier : ∀ s ∈ convergenceDomain, ∀ y > (0 : ℝ),
      squareCoefficient h (fun p => E ν (integralAction g p) s) y = planarFactor h y s * D₀ s) :
    ∃ A, ZFourierSpec.ContinuesDirichlet (fun s => (elementNorm h : ℂ) ^ (1 / 6 : ℂ) * D₀ s) D A := by
  obtain ⟨ρ, H, _, _, _, _, _, _, hinv, hgeo⟩ := ZQuotient.common_quotient ν π
  obtain ⟨d⟩ := ZEnergy.volume_frame H _ hgeo
  obtain ⟨r₀, hr₀⟩ := raw_residue ν π H hgeo hinv d
  obtain ⟨χ, hχ, hχone⟩ := translated_prism_cutoff hgeo g (a := 1) (b := 2) zero_lt_one
  obtain ⟨φ, hφ, hφne⟩ := nonzero_planar_test hh
  obtain ⟨M, hM, hMr⟩ := tested_family hgeo d hr₀ g zero_lt_one hχ hχone h hφ
  let q := (elementNorm h : ℂ) ^ (1 / 6 : ℂ)
  have hq : q ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl
    (Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr (embedding_nonzero hh)) 2).ne'))
  let J (s : ℂ) := heightPairing 1 2 φ (fun y => planarFactor h y s) / q
  have hJ : AnalyticOnNhd ℂ J continuationDomain :=
    fun s hs => (tested_planar_analytic hh zero_lt_one hφ.1.continuous s hs).div_const (c := q)
  have hJne : J criticalParameter ≠ 0 := div_ne_zero hφne hq
  have hgerm : (fun s => J s * D s) =ᶠ[𝓝[≠] (3 : ℂ)] M := by
    filter_upwards [convergence_eventually three_mem_convergence, hM.2 _ three_mem_convergence]
      with s hs hm
    rw [hm, initial_test_product zero_lt_one hfourier hs, hD₀ hs]
    change _ / q * (q * D₀ s) = _
    rw [← mul_assoc, div_mul_cancel₀ _ hq]
  have he := matching_germs (hJ.meromorphicOn.mul hD) hM.1 hgerm
  have hLimit : Tendsto J (𝓝[≠] criticalParameter) (𝓝 (J criticalParameter)) :=
    (hJ _ critical_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hJnz : ∀ᶠ s in 𝓝[≠] criticalParameter, J s ≠ 0 :=
    hLimit.eventually (isOpen_ne.mem_nhds hJne)
  let A := heightPairing 1 2 φ (squareCoefficient h (r₀ ∘ translatedProjection H g))
  have hr : HasResidue D (A / J criticalParameter) := by
    refine (hMr.div hLimit hJne).congr' ?_
    filter_upwards [he, hJnz] with s hs hsn
    change (s - criticalParameter) * M s / J s = (s - criticalParameter) * D s
    rw [← hs]
    change (s - criticalParameter) * (J s * D s) / J s = _
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hsn]
  exact ⟨_, hD, hD₀, simple_pole_of_residue (hD _ critical_mem) hr, hr⟩

theorem nonzero_meromorphic_comparison : nonzeroMeromorphicComparisonStatement := by
  intro ν π g h hh D₀ D hD hD₀ hfourier
  obtain ⟨A, hA⟩ := normalized_dirichlet_residue ν π g h hh D₀ D hD hD₀ hfourier
  refine ⟨A, hA.2.2.2, ?_⟩
  intro a b ha hab φ hφ
  exact nonzero_comparison ν g h hh a b ha hab φ hφ D₀ D A hA hfourier

abbrev squareCoordinates := ZTranslatedPeriodTestSpec.squareCoordinates
abbrev squareMeasure := ZTranslatedPeriodTestSpec.squareMeasure
abbrev translatedPeriodCell := ZTranslatedPeriodTestSpec.translatedPeriodCell
abbrev frequency := ZTranslatedPeriodTestSpec.frequency
abbrev squareCoefficient := ZTranslatedPeriodTestSpec.squareCoefficient
abbrev prismMeasure := ZTranslatedPeriodTestSpec.prismMeasure
abbrev prismCoordinates := ZTranslatedPeriodTestSpec.prismCoordinates
abbrev RawResidue := @ZTranslatedPeriodTestSpec.RawResidue
abbrev heightPairing := ZTranslatedPeriodTestSpec.heightPairing
abbrev initialTest := ZTranslatedPeriodTestSpec.initialTest
abbrev ExtendsTest := ZTranslatedPeriodTestSpec.ExtendsTest
abbrev planarFactor := ZTranslatedPeriodTestSpec.planarFactor
abbrev criticalProfile := ZTranslatedPeriodTestSpec.criticalProfile


end

end LocalUniformity.Eisenstein.ZTranslatedPeriodTest
