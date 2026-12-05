import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.CurvedRestriction
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.GraphExtension
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HausdorffGraphArea
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.EuclideanHausdorffNormalization
import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff NNReal InnerProductSpace ComplexInnerProductSpace Topology

namespace FourierAN06.Oscillatory

open Specs.FourierAN06.Oscillatory
open Specs.AN06.Oscillation Specs.AN06.Restriction.GraphDispersion
open AN06.Fourier (Euclidean Schwartz integralFourier integralFourier_apply
  schwartzFourier schwartzFourier_apply dot)
open AN06.Restriction (splitCoordinates split_coordinates_apply split_coordinates_measure_preserving)
open ExpandedFA.HausdorffGraphArea (graphMap graphJacobian graphProjection graphProjection_graphMap)

noncomputable section

variable {d : ℕ} {S : Set (Euclidean (d + 1))}

private local instance : SFinite (spacetimeVolume d) := by
  change SFinite (Measure.prod volume volume)
  infer_instance

private def chartIsometry (G : HypersurfaceChart d S) :
    Euclidean (d + 1) ≃ᵢ Euclidean (d + 1) :=
  G.frame.toIsometryEquiv.trans (IsometryEquiv.addRight G.origin)

private theorem chart_point_eq (G : HypersurfaceChart d S) :
    G.point = chartIsometry G ∘ graphMap G.height := rfl

private def chartProjection (G : HypersurfaceChart d S) (y : Euclidean (d + 1)) : Euclidean d :=
  graphProjection d ((chartIsometry G).symm y)

private theorem chartProjection_continuous (G : HypersurfaceChart d S) :
    Continuous (chartProjection G) :=
  (graphProjection d).continuous.comp (chartIsometry G).symm.continuous

private theorem chartProjection_point (G : HypersurfaceChart d S) (u : Euclidean d) :
    chartProjection G (G.point u) = u := by
  rw [chartProjection, chart_point_eq, Function.comp_apply, IsometryEquiv.symm_apply_apply,
    graphProjection_graphMap]

private theorem chart_image_subset (G : HypersurfaceChart d S) {A : Set (Euclidean d)}
    (hAU : A ⊆ G.domain) : G.point '' A ⊆ S := by
  have heq : G.point '' G.domain = S ∩ G.neighborhood := G.graph_eq
  exact (image_mono hAU).trans (heq ▸ inter_subset_left)

private theorem chart_image_eq_inter (G : HypersurfaceChart d S) {A : Set (Euclidean d)}
    (hAU : A ⊆ G.domain) :
    G.point '' A = S ∩ (G.neighborhood ∩ chartProjection G ⁻¹' A) := by
  have heq : G.point '' G.domain = S ∩ G.neighborhood := G.graph_eq
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hb := heq ▸ (mem_image_of_mem G.point (hAU hu))
    exact ⟨hb.1, hb.2, by simpa only [mem_preimage, chartProjection_point] using hu⟩
  · rintro ⟨hy, hV, hP⟩
    obtain ⟨u, hu, rfl⟩ := heq ▸ (show y ∈ S ∩ G.neighborhood from ⟨hy, hV⟩)
    exact ⟨u, by simpa only [mem_preimage, chartProjection_point] using hP, rfl⟩

private theorem lintegral_chart_image (G : HypersurfaceChart d S) {A : Set (Euclidean d)}
    (hA : MeasurableSet A) (hAU : A ⊆ G.domain)
    {h : Euclidean (d + 1) → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ y in G.point '' A, h y ∂hypersurfaceArea S) =
      ∫⁻ u in A, ENNReal.ofReal (graphJacobian G.height u) * h (G.point u) := by
  let e := chartIsometry G
  let H : Measure (Euclidean (d + 1)) := Measure.hausdorffMeasure (d : ℝ)
  let k : ℝ≥0∞ := volume (ball (0 : Euclidean d) (1 / 2 : ℝ))
  have he : MeasurePreserving e H H := e.measurePreserving_hausdorffMeasure _
  have hmap := he.restrict_image_emb e.toHomeomorph.measurableEmbedding (graphMap G.height '' A)
  have hcomp : Measurable (h ∘ e) := hh.comp he.measurable
  change (∫⁻ y, h y ∂((k • H).restrict S).restrict (G.point '' A)) = _
  rw [Measure.restrict_restrict_of_subset (chart_image_subset G hAU), Measure.restrict_smul,
    lintegral_smul_measure, chart_point_eq, image_comp]
  change k * (∫⁻ y in e '' (graphMap G.height '' A), h y ∂H) = _
  rw [← hmap.lintegral_comp_emb e.toHomeomorph.measurableEmbedding h]
  change k * (∫⁻ y in graphMap G.height '' A, (h ∘ e) y ∂Measure.hausdorffMeasure (d : ℝ)) = _
  rw [ExpandedFA.HausdorffGraphArea.weighted_graph_area d G.domain G.height
    G.isOpen_domain (G.smooth_height.of_le (by simp)) A hA hAU (h ∘ e) hcomp]
  change k • (∫⁻ x in A, ENNReal.ofReal (graphJacobian G.height x) * h (G.point x)
      ∂Measure.hausdorffMeasure (d : ℝ)) = _
  rw [← lintegral_smul_measure, ← Measure.restrict_smul]
  have hk := ExpandedFA.EuclideanHausdorff.normalization d
  change k • (Measure.hausdorffMeasure (d : ℝ) : Measure (Euclidean d)) = volume at hk
  rw [hk, chart_point_eq]

private theorem chartJacobian_continuousOn (G : HypersurfaceChart d S) :
    ContinuousOn (graphJacobian G.height) G.domain := by
  have hD : ContinuousOn (fderiv ℝ G.height) G.domain :=
    G.smooth_height.continuousOn_fderiv_of_isOpen G.isOpen_domain (by simp)
  apply Real.continuous_sqrt.comp_continuousOn
  apply continuousOn_const.add
  apply continuousOn_finsetSum _ (fun i _ => ?_)
  have he := (ContinuousLinearMap.apply ℝ ℝ (ExpandedFA.HausdorffGraphArea.coordinateVector i)).continuous
  exact (he.comp_continuousOn hD).pow 2

private theorem continuous_fourier (F : Schwartz d) : Continuous (integralFourier F) := by
  rw [show integralFourier F = schwartzFourier d F from
    funext fun y => (schwartzFourier_apply F y).symm]
  exact (schwartzFourier d F).continuous

private theorem eLpNorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf

/-- The inverse of the graph metric in horizontal coordinates. -/
private theorem graphMetric_comp_inverse (v : Euclidean d) :
    let R := InnerProductSpace.rankOne ℝ v v
    (ContinuousLinearMap.id ℝ (Euclidean d) + R).comp
        (ContinuousLinearMap.id ℝ (Euclidean d) - (1 + ‖v‖ ^ 2)⁻¹ • R) =
      ContinuousLinearMap.id ℝ (Euclidean d) := by
  let R := InnerProductSpace.rankOne ℝ v v
  let t : ℝ := (1 + ‖v‖ ^ 2)⁻¹
  have hR : R * R = ‖v‖ ^ 2 • R := by
    change R.comp R = _
    rw [show R.comp R = inner ℝ v v • R from InnerProductSpace.rankOne_comp_rankOne v v v v,
      real_inner_self_eq_norm_sq]
  have ht : t + t * ‖v‖ ^ 2 = 1 := by
    have hden : (1 : ℝ) + ‖v‖ ^ 2 ≠ 0 := by positivity
    dsimp [t]
    field_simp
  change (1 + R) * (1 - t • R) = 1
  calc
    _ = 1 + R - (t • R + (t * ‖v‖ ^ 2) • R) := by
      rw [mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, hR, smul_add, smul_smul]
    _ = 1 := by rw [← add_smul, ht, one_smul, add_sub_cancel_right]

/-- The shape operator is nonsingular exactly when the Hessian is nonsingular. -/
private theorem shapeOperator_det_ne_zero_iff (G : HypersurfaceChart d S) (u : Euclidean d) :
    (G.shapeOperator u).toLinearMap.det ≠ 0 ↔
      Function.Bijective (fderivWithin ℝ (gradientWithin G.height G.domain) G.domain u) := by
  let v := gradientWithin G.height G.domain u
  let R := InnerProductSpace.rankOne ℝ v v
  let A := ContinuousLinearMap.id ℝ (Euclidean d) + R
  let B := ContinuousLinearMap.id ℝ (Euclidean d) - (1 + ‖v‖ ^ 2)⁻¹ • R
  let H := fderivWithin ℝ (gradientWithin G.height G.domain) G.domain u
  let k := (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hi : A.comp B = ContinuousLinearMap.id ℝ (Euclidean d) :=
    graphMetric_comp_inverse v
  have hB : Function.Injective B :=
    (show Function.LeftInverse A B from fun w =>
      DFunLike.congr_fun hi w).injective
  have hkb : Function.Injective (fun z : Euclidean d => k • B z) :=
    (smul_right_injective (Euclidean d) hk).comp hB
  have hshape : Function.Injective (G.shapeOperator u) ↔ Function.Injective H := by
    change Function.Injective (fun z => k • B (H z)) ↔ Function.Injective H
    refine ⟨fun hh => ?_, fun hh => hkb.comp hh⟩
    intro x y he
    exact hh (congrArg (fun z => k • B z) he)
  have hdet : (G.shapeOperator u).toLinearMap.det = 0 ↔
      LinearMap.ker (G.shapeOperator u).toLinearMap ≠ ⊥ :=
    LinearMap.det_eq_zero_iff_ker_ne_bot
  change ¬ ((G.shapeOperator u).toLinearMap.det = 0) ↔ Function.Bijective H
  rw [hdet, not_not]
  rw [LinearMap.ker_eq_bot]
  change Function.Injective (G.shapeOperator u) ↔ Function.Bijective H
  rw [hshape]
  exact ⟨fun h => ⟨h, (LinearMap.injective_iff_surjective (f := H.toLinearMap)).mp h⟩,
    Function.Bijective.injective⟩

open private graphExponents_conjugate
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.CurvedGraphExtension

private theorem conjugateExponent_ge {p : ℝ≥0∞} (hd : 0 < d) (hp : p ≤ graphInputExponent d) :
    graphOutputExponent d ≤ ENNReal.conjExponent p := by
  let := graphExponents_conjugate hd
  let := ENNReal.HolderConjugate.conjExponent
    (ENNReal.HolderConjugate.one_le (graphInputExponent d) (graphOutputExponent d))
  rw [ENNReal.HolderConjugate.unique (graphInputExponent d) (graphOutputExponent d)
    (ENNReal.conjExponent (graphInputExponent d))]
  exact add_le_add_right (ENNReal.inv_le_inv.2 (tsub_le_tsub_right hp 1)) 1

private def chartCoordinates (G : HypersurfaceChart d S) :
    Euclidean (d + 1) ≃ₜ Spacetime d :=
  G.frame.symm.toHomeomorph.trans
    ((splitCoordinates d).toHomeomorph.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euclidean d) ℝ).toHomeomorph.trans
        (Homeomorph.prodComm (Euclidean d) ℝ)))

private theorem chartCoordinates_preserving (G : HypersurfaceChart d S) :
    MeasurePreserving (chartCoordinates G) volume (spacetimeVolume d) := by
  change MeasurePreserving
    (Prod.swap ∘ (fun x => WithLp.ofLp (splitCoordinates d x)) ∘ G.frame.symm)
    volume ((volume : Measure ℝ).prod volume)
  have h := (split_coordinates_measure_preserving d).comp G.frame.symm.measurePreserving
  rw [Measure.volume_eq_prod] at h
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (Euclidean d)))
    (ν := (volume : Measure ℝ))).comp h

private theorem splitCoordinates_graphMap (φ : Euclidean d → ℝ) (x : Euclidean d) :
    splitCoordinates d (graphMap φ x) = WithLp.toLp 2 (x, φ x) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · ext i
    exact ((split_coordinates_apply (graphMap φ x)).1 i).trans
      (ExpandedFA.HausdorffGraphArea.graphMap_castSucc φ x i)
  · exact ((split_coordinates_apply (graphMap φ x)).2).trans
      (ExpandedFA.HausdorffGraphArea.graphMap_last φ x)

/-- The graph shape operator pairs in the induced metric as the second
fundamental form for the upward unit normal. -/
private theorem shapeOperator_fundamentalForm (G : HypersurfaceChart d S)
    {x : Euclidean d} (hx : x ∈ G.domain) (w z : Euclidean d) :
    let v := gradientWithin G.height G.domain x
    let T := ExpandedFA.HausdorffGraphArea.graphTangent (fderivWithin ℝ G.height G.domain x)
    ⟪T (G.shapeOperator x w), T z⟫_ℝ =
      (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ * hessian G.domain G.height x w z := by
  let v := gradientWithin G.height G.domain x
  let a := fderivWithin ℝ G.height G.domain x
  let T := ExpandedFA.HausdorffGraphArea.graphTangent a
  let R := InnerProductSpace.rankOne ℝ v v
  let A := ContinuousLinearMap.id ℝ (Euclidean d) + R
  let B := ContinuousLinearMap.id ℝ (Euclidean d) - (1 + ‖v‖ ^ 2)⁻¹ • R
  let H := fderivWithin ℝ (gradientWithin G.height G.domain) G.domain x
  let k := (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹
  have hmetric (u : Euclidean d) : ⟪T u, T z⟫_ℝ = ⟪A u, z⟫_ℝ := by
    change ⟪graphMap a u, graphMap a z⟫_ℝ = ⟪A u, z⟫_ℝ
    rw [← (splitCoordinates d).inner_map_map, splitCoordinates_graphMap,
      splitCoordinates_graphMap, WithLp.prod_inner_apply]
    have ha (y : Euclidean d) : a y = ⟪v, y⟫_ℝ := inner_gradientWithin_left.symm
    change ⟪u, z⟫_ℝ + ⟪a u, a z⟫_ℝ = ⟪A u, z⟫_ℝ
    simp [A, R, inner_add_left, real_inner_smul_left, RCLike.inner_apply, ha, mul_comm]
  have hi : A.comp B = ContinuousLinearMap.id ℝ (Euclidean d) :=
    graphMetric_comp_inverse v
  have hAB : A (B (H w)) = H w := DFunLike.congr_fun hi (H w)
  change ⟪T (k • B (H w)), T z⟫_ℝ = k * hessian G.domain G.height x w z
  rw [hmetric, map_smul, hAB, real_inner_smul_left,
    hessian_eq_inner_fderivWithin_gradient G.isOpen_domain G.smooth_height hx]

private theorem chart_dot (G : HypersurfaceChart d S) (y : Euclidean (d + 1)) (x : Euclidean d) :
    dot y (G.point x) =
      dot (chartCoordinates G y).2 x + (chartCoordinates G y).1 * G.height x + dot y G.origin := by
  change inner ℝ y (G.frame (graphMap G.height x) + G.origin) = _
  rw [inner_add_right]
  congr 1
  rw [← G.frame.symm.inner_map_map, G.frame.symm_apply_apply, ← (splitCoordinates d).inner_map_map,
    splitCoordinates_graphMap, WithLp.prod_inner_apply]
  change (inner ℝ (splitCoordinates d (G.frame.symm y)).fst x +
    inner ℝ (splitCoordinates d (G.frame.symm y)).snd (G.height x)) = _
  simp [chartCoordinates, dot, Specs.AN06.Fourier.dot, RCLike.inner_apply, mul_comm]

open private phase wave continuous_phase norm_phase star_phase phase_add
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.GraphAdjoint

private def chartTest (G : HypersurfaceChart d S) (F : Schwartz (d + 1)) (z : Spacetime d) : ℂ :=
  let y := (chartCoordinates G).symm z
  F y * star (phase (dot y G.origin))

private theorem chartTest_continuous (G : HypersurfaceChart d S) (F : Schwartz (d + 1)) :
    Continuous (chartTest G F) := by
  have hc := (chartCoordinates G).symm.continuous
  have hphase : Continuous (fun y => star (phase (dot y G.origin))) :=
    Complex.continuous_conj.comp (continuous_phase.comp (continuous_id.inner continuous_const))
  exact (F.continuous.comp hc).mul (hphase.comp hc)

private theorem chartTest_norm (G : HypersurfaceChart d S) (F : Schwartz (d + 1))
    (z : Spacetime d) : ‖chartTest G F z‖ = ‖F ((chartCoordinates G).symm z)‖ := by
  simp only [chartTest, norm_mul, norm_star, norm_phase, mul_one]

private theorem fourier_on_chart (G : HypersurfaceChart d S) (F : Schwartz (d + 1)) (x : Euclidean d) :
    integralFourier F (G.point x) =
      ∫ z, chartTest G F z * star (wave G.height z x) ∂spacetimeVolume d := by
  rw [← (chartCoordinates_preserving G).integral_comp
    (chartCoordinates G).measurableEmbedding, integralFourier_apply]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [chartTest, (chartCoordinates G).symm_apply_apply]
  rw [chart_dot G y x, wave]
  let a := dot (chartCoordinates G y).2 x + (chartCoordinates G y).1 * G.height x
  let b := dot y G.origin
  calc
    _ = F y * star (phase (a + b)) := by
      rw [star_phase]
      congr 1
      unfold phase
      congr 1
      dsimp only [a, b]
      push_cast
      ring
    _ = _ := by rw [phase_add, star_mul, ← mul_assoc]

private theorem norm_integral_pairing_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {f g : X → ℂ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ‖∫ x, f x * star (g x) ∂μ‖ ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have hg' : MemLp (fun x => star (g x)) q μ := hg.star
  have hmul : MemLp (fun x => f x * star (g x)) 1 μ := hf.fun_mul hg'
  have hstar : eLpNorm (fun x => star (g x)) q μ = eLpNorm g q μ := eLpNorm_star
  have hnorm : eLpNorm (fun x => f x * star (g x)) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    simpa only [one_mul, hstar] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := p) (q := q) (r := 1)
        (fun a b : ℂ => a * b) 1 (fun ha hb => ha.mul hb)
        hf.aestronglyMeasurable hg'.aestronglyMeasurable
        (ae_of_all _ fun x => by simp [enorm_mul]))
  rw [← ENNReal.toReal_mul, ← toReal_enorm]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
  exact (enorm_integral_le_lintegral_enorm _).trans
    ((eLpNorm_one_eq_lintegral_enorm hmul.aestronglyMeasurable).symm.trans_le hnorm)

private theorem wave_pairing {B : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    (hB : IsOpen B) (hφ : ContinuousOn φ B)
    {f : Spacetime d → ℂ} {k : Euclidean d → ℂ}
    (hf : Integrable f (spacetimeVolume d)) (hk : Integrable k (volume.restrict B)) :
    (∫ z, f z * star (∫ x in B, wave φ z x * k x) ∂spacetimeVolume d) =
    ∫ x in B, (∫ z, f z * star (wave φ z x) ∂spacetimeVolume d) * star (k x) := by
  classical
  let μ := spacetimeVolume d
  let ν := (volume : Measure (Euclidean d)).restrict B
  let ψ := B.indicator φ
  have hψ : Measurable ψ := hφ.measurable_piecewise continuousOn_const hB.measurableSet
  have hw : Measurable (fun z : Spacetime d × Euclidean d => wave ψ z.1 z.2) := by
    unfold wave
    exact continuous_phase.measurable.comp
      ((continuous_inner.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
        ((measurable_fst.comp measurable_fst).mul (hψ.comp measurable_snd)))
  have h : Integrable (Function.uncurry fun z x => f z * star (wave ψ z x) * star (k x))
      (μ.prod ν) := by
    apply (hf.mul_prod hk).mono
    · exact (hf.aestronglyMeasurable.comp_fst.mul
        hw.aestronglyMeasurable.star).mul (hk.aestronglyMeasurable.comp_snd.star)
    · exact ae_of_all _ fun a => by simp [Function.uncurry, wave, norm_phase]
  change (∫ z, f z * star (∫ x, wave φ z x * k x ∂ν) ∂μ) = _
  have hphase (z : Spacetime d) :
      (∫ x, wave φ z x * k x ∂ν) = ∫ x, wave ψ z x * k x ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    simp only [wave, ψ, indicator_of_mem hx]
  simp only [hphase]
  calc
    _ = ∫ z, ∫ x, f z * star (wave ψ z x) * star (k x) ∂ν ∂μ := by
      congr with z
      simp only [Complex.star_def, ← integral_conj, map_mul, ← integral_const_mul, mul_assoc]
    _ = ∫ x, ∫ z, f z * star (wave ψ z x) * star (k x) ∂μ ∂ν := integral_integral_swap h
    _ = _ := by
      simp only [integral_mul_const]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
      simp only [wave, ψ, μ, indicator_of_mem hx]

private def chartBump (x : Euclidean d) (r : ℝ) (hr : 0 < r) : ContDiffBump x where
  rIn := r / 2
  rOut := 3 * r / 4
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private theorem chartCutoff_smooth (x : Euclidean d) (r : ℝ) (hr : 0 < r) :
    SmoothCompactAmplitude (ball x r) (fun u => (chartBump x r hr u : ℂ)) := by
  let b := chartBump x r hr
  have hs : tsupport (fun u => (b u : ℂ)) = tsupport (b : Euclidean d → ℝ) := by
    unfold tsupport
    congr 1
    ext u
    simp [Function.mem_support]
  refine ⟨(Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffOn, ?_, ?_⟩
  · rw [HasCompactSupport, hs]
    exact b.hasCompactSupport
  · rw [hs, b.tsupport_eq]
    apply closedBall_subset_ball
    change 3 * r / 4 < r
    linarith

private theorem chartFourier_continuousOn (G : HypersurfaceChart d S) (F : Schwartz (d + 1)) :
    ContinuousOn (integralFourier F ∘ G.point) G.domain := by
  rw [chart_point_eq]
  exact ((continuous_fourier F).comp (chartIsometry G).continuous).comp_continuousOn
    (ExpandedFA.HausdorffGraphArea.continuousOn_graphMap G.smooth_height.continuousOn)

private theorem chartRestriction (G : HypersurfaceChart d S) (hd : 0 < d)
    (x : Euclidean d) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hB : ball x r ⊆ G.domain)
    (hsep : ∀ u ∈ ball x r, ∀ v ∈ ball x r,
      c * ‖u - v‖ ≤ ‖gradientWithin G.height (ball x r) u -
        gradientWithin G.height (ball x r) v‖)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≤ graphInputExponent d) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Schwartz (d + 1),
      let g := integralFourier F ∘ G.point
      MemLp g 2 (volume.restrict (ball x (r / 2))) ∧
      (eLpNorm g 2 (volume.restrict (ball x (r / 2)))).toReal ≤
        C * (eLpNorm F p volume).toReal := by
  classical
  let B := ball x r
  let A := ball x (r / 2)
  let ν : Measure (Euclidean d) := volume.restrict B
  let μ := spacetimeVolume d
  let χ : Euclidean d → ℂ := fun u => (chartBump x r hr u : ℂ)
  have hA : MeasurableSet A := measurableSet_ball
  have hAB : A ⊆ B := ball_subset_ball (by linarith)
  have hχ (u : Euclidean d) (hu : u ∈ A) : χ u = 1 := by
    change ((chartBump x r hr u : ℝ) : ℂ) = 1
    rw [(chartBump x r hr).one_of_mem_closedBall (ball_subset_closedBall hu), Complex.ofReal_one]
  obtain ⟨C, hC, hext⟩ := separatedGraphExtension hd isOpen_ball (convex_ball _ _)
    (G.smooth_height.mono hB) hc hsep (chartCutoff_smooth x r hr)
  refine ⟨C, hC, fun F => ?_⟩
  let g := integralFourier F ∘ G.point
  let k := A.indicator g
  have hg : AEStronglyMeasurable g ν :=
    ((chartFourier_continuousOn G F).mono hB).aestronglyMeasurable measurableSet_ball
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hgLp (s : ℝ≥0∞) : MemLp g s ν :=
    MemLp.of_bound hg (∫ y, ‖F y‖) (ae_of_all _ fun u =>
      Real.norm_fourier_le_integral_norm (F : Euclidean (d + 1) → ℂ) (G.point u))
  have hk : MemLp k 2 ν := (hgLp 2).indicator hA.nullMeasurableSet
  have hk1 : Integrable k ν := memLp_one_iff_integrable.1
    ((hgLp 1).indicator hA.nullMeasurableSet)
  let h : PatchL2 B := hk.toLp k
  let f := chartTest G F
  have hfmeas : AEStronglyMeasurable f μ := (chartTest_continuous G F).aestronglyMeasurable
  have hcoords : MeasurePreserving (chartCoordinates G).symm μ volume :=
    (chartCoordinates_preserving G).symm (chartCoordinates G).toMeasurableEquiv
  have hfLp (s : ℝ≥0∞) : MemLp f s μ :=
    ((F.memLp s volume).comp_measurePreserving hcoords).congr_norm hfmeas
      (ae_of_all _ fun z => (chartTest_norm G F z).symm)
  have hf1 : Integrable f μ := memLp_one_iff_integrable.1 (hfLp 1)
  have hfn : eLpNorm f p μ = eLpNorm F p volume :=
    (eLpNorm_congr_norm_ae hfmeas (F.continuous.comp (chartCoordinates G).symm.continuous).aestronglyMeasurable (ae_of_all _ (chartTest_norm G F))).trans
      (eLpNorm_comp_measurePreserving F.continuous.aestronglyMeasurable hcoords)
  let E := graphExtension B G.height χ h
  have heq (z : Spacetime d) : E z = ∫ u, wave G.height z u * k u ∂ν := by
    change (∫ u, wave G.height z u * (χ u * h u) ∂ν) = _
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with u hu
    change h u = k u at hu
    rw [hu]
    by_cases huA : u ∈ A
    · rw [hχ u huA, one_mul]
    · simp [k, indicator_of_notMem huA]
  have hpair : (∫ z, f z * star (E z) ∂μ) = ∫ u, k u * star (k u) ∂ν := by
    simp only [heq]
    rw [wave_pairing isOpen_ball (G.smooth_height.continuousOn.mono hB) hf1 hk1]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    change (∫ z, chartTest G F z * star (wave G.height z u) ∂spacetimeVolume d) *
      star (k u) = k u * star (k u)
    rw [← fourier_on_chart]
    by_cases hu : u ∈ A <;> simp [k, g, hu]
  have hsq : ‖h‖ ^ 2 = (∫ u, k u * star (k u) ∂ν).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with u hu
    change h u = k u at hu
    rw [hu]
    rfl
  have hbound := hext _ (conjugateExponent_ge hd hp') h
  let := ENNReal.HolderConjugate.conjExponent hp
  have hle : ‖h‖ ^ 2 ≤ (eLpNorm F p volume).toReal * (C * ‖h‖) := calc
    _ = (∫ u, k u * star (k u) ∂ν).re := hsq
    _ ≤ ‖∫ z, f z * star (E z) ∂μ‖ := by
      rw [hpair]
      exact Complex.re_le_norm _
    _ ≤ (eLpNorm f p μ).toReal * (eLpNorm E (ENNReal.conjExponent p) μ).toReal :=
      norm_integral_pairing_le (hfLp p) hbound.1
    _ ≤ _ := by
      rw [hfn]
      exact mul_le_mul_of_nonneg_left hbound.2 ENNReal.toReal_nonneg
  have hn : ‖h‖ = (eLpNorm g 2 (volume.restrict A)).toReal := by
    rw [Lp.norm_toLp k hk, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hAB]
  refine ⟨(hgLp 2).mono_measure (Measure.restrict_mono_set _ hAB), ?_⟩
  change (eLpNorm g 2 (volume.restrict A)).toReal ≤ _
  rw [← hn]
  by_cases hz : ‖h‖ = 0
  · rw [hz]
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    convert hle using 1 <;> ring

private theorem localSurfaceRestriction (hd : 0 < d) {y : Euclidean (d + 1)}
    (hy : HasNonzeroGaussianCurvature S y) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≤ graphInputExponent d) :
    ∃ (V : Set (Euclidean (d + 1))) (C : ℝ≥0∞), IsOpen V ∧ y ∈ V ∧ C ≠ ⊤ ∧
      ∀ F : Schwartz (d + 1),
        (∫⁻ z in S ∩ V, ‖integralFourier F z‖ₑ ^ (2 : ℕ) ∂hypersurfaceArea S) ≤
          C * eLpNorm F p volume ^ (2 : ℕ) := by
  obtain ⟨G, x, hx, rfl, hK⟩ := hy
  obtain ⟨r, c, hr, hc, hB, hsep⟩ := localGradientSeparation G.isOpen_domain
    G.smooth_height hx ((shapeOperator_det_ne_zero_iff G x).mp hK)
  obtain ⟨D, hD, hbound⟩ := chartRestriction G hd x r c hr hc hB hsep hp hp'
  let A := ball x (r / 2)
  have hA : MeasurableSet A := measurableSet_ball
  have hAU : closedBall x (r / 2) ⊆ G.domain :=
    (closedBall_subset_ball (by linarith)).trans hB
  have hA' : A ⊆ G.domain := ball_subset_closedBall.trans hAU
  let V := G.neighborhood ∩ chartProjection G ⁻¹' A
  have hV : IsOpen V := G.isOpen_neighborhood.inter
    (isOpen_ball.preimage (chartProjection_continuous G))
  have hxA : x ∈ A := mem_ball_self (by positivity)
  have hyV : G.point x ∈ V := by
    have h : G.point x ∈ S ∩ V := (chart_image_eq_inter G hA') ▸ mem_image_of_mem G.point hxA
    exact h.2
  obtain ⟨J, hJ⟩ := (isCompact_closedBall x (r / 2)).bddAbove_image
    ((chartJacobian_continuousOn G).mono hAU)
  refine ⟨V, ENNReal.ofReal J * ENNReal.ofReal D ^ (2 : ℕ), hV, hyV, by finiteness, fun F => ?_⟩
  let g := integralFourier F ∘ G.point
  have hg : MemLp g 2 (volume.restrict A) := (hbound F).1
  have hnorm : eLpNorm g 2 (volume.restrict A) ≤ ENNReal.ofReal D * eLpNorm F p volume := by
    rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal (F.memLp p volume).eLpNorm_ne_top, ← ENNReal.ofReal_mul hD.le]
    exact ENNReal.ofReal_le_ofReal (hbound F).2
  have hmeas : Measurable (fun z => ‖integralFourier F z‖ₑ ^ (2 : ℕ)) :=
    (continuous_fourier F).measurable.enorm.pow_const _
  rw [← chart_image_eq_inter G hA', lintegral_chart_image G hA hA' hmeas]
  calc
    _ ≤ ∫⁻ u in A, ENNReal.ofReal J * ‖g u‖ₑ ^ (2 : ℕ) := by
      apply setLIntegral_mono' hA
      intro u hu
      change ENNReal.ofReal (graphJacobian G.height u) * ‖g u‖ₑ ^ (2 : ℕ) ≤ _
      gcongr
      exact hJ (mem_image_of_mem _ (ball_subset_closedBall hu))
    _ = ENNReal.ofReal J * eLpNorm g 2 (volume.restrict A) ^ (2 : ℕ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_sq hg.aestronglyMeasurable]
    _ ≤ _ := by
      rw [mul_assoc, ← mul_pow]
      gcongr

private theorem compactSupportRestriction (hd : 0 < d) {K : Set (Euclidean (d + 1))}
    (hK : IsCompact K) (hKS : K ⊆ S) (hcurv : ∀ y ∈ K, HasNonzeroGaussianCurvature S y) :
    HasTomasSteinBound ((hypersurfaceArea S).restrict K) := by
  classical
  intro p hp hp'
  choose V A hVo hVmem hAtop hbound using
    fun y : K => localSurfaceRestriction hd (hcurv y y.property) hp hp'
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, hVmem ⟨y, hy⟩⟩
  let B := ∑ i ∈ s, A i
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.2 (fun i _ => hAtop i)
  refine ⟨Real.sqrt (B.toReal + 1), Real.sqrt_pos.2 (by positivity), fun F => ?_⟩
  let f := integralFourier F
  let g := fun y => ‖f y‖ₑ ^ (2 : ℕ)
  let μ := hypersurfaceArea S
  let N := eLpNorm F p volume
  have hcover : K ⊆ ⋃ i : {i // i ∈ s}, S ∩ V i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hs hy)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hKS hy, hyi⟩
  have hint : (∫⁻ y in K, g y ∂μ) ≤ B * N ^ (2 : ℕ) := calc
    _ ≤ ∫⁻ y in ⋃ i : {i // i ∈ s}, S ∩ V i, g y ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' i : {i // i ∈ s}, ∫⁻ y in S ∩ V i, g y ∂μ := lintegral_iUnion_le _ _
    _ = ∑ i ∈ s, ∫⁻ y in S ∩ V i, g y ∂μ :=
      Finset.tsum_subtype' s (fun i => ∫⁻ y in S ∩ V i, g y ∂μ)
    _ ≤ ∑ i ∈ s, A i * N ^ (2 : ℕ) := Finset.sum_le_sum fun i _ => hbound i F
    _ = _ := (Finset.sum_mul ..).symm
  rw [← eLpNorm_sq (continuous_fourier F).aestronglyMeasurable] at hint
  change eLpNorm f 2 (μ.restrict K) ^ (2 : ℕ) ≤ B * N ^ (2 : ℕ) at hint
  have hN : N ≠ ⊤ := (F.memLp p volume).eLpNorm_ne_top
  have htop : B * N ^ (2 : ℕ) ≠ ⊤ := by finiteness
  have hfin : MemLp f 2 (μ.restrict K) := by
    apply lt_top_iff_ne_top.2
    intro h
    apply htop (top_le_iff.mp ?_)
    simpa [h] using hint
  refine ⟨hfin, ?_⟩
  have hreal := ENNReal.toReal_mono htop hint
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow] at hreal
  change (eLpNorm f 2 (μ.restrict K)).toReal ≤ Real.sqrt (B.toReal + 1) * N.toReal
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ B.toReal + 1)]
  exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

private theorem continuous_hypersurfaceWeight (hS : IsSmoothHypersurface S)
    {b : S → ℝ} (hb : SmoothHypersurfaceWeight b) : Continuous b := by
  classical
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨G, u, hu, hpoint⟩ := hS y y.property
  have heq : G.point '' G.domain = S ∩ G.neighborhood := G.graph_eq
  have hmaps : MapsTo (chartProjection G) (S ∩ G.neighborhood) G.domain := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := heq ▸ hz
    simpa only [chartProjection_point] using hv
  have hcont := (hb G).continuousOn.comp (chartProjection_continuous G).continuousOn hmaps
  let W : Set S := Subtype.val ⁻¹' G.neighborhood
  have hW : IsOpen W := G.isOpen_neighborhood.preimage continuous_subtype_val
  have hy : y ∈ W := by
    have hym : y.val ∈ S ∩ G.neighborhood := heq ▸ ⟨u, hu, hpoint⟩
    exact hym.2
  have hcont' : ContinuousOn b W := by
    apply (hcont.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property, hz⟩)).congr
    intro z hz
    obtain ⟨v, hv, hvz⟩ := heq ▸ (show z.val ∈ S ∩ G.neighborhood from ⟨z.property, hz⟩)
    change b z = extendWeight b (G.point (chartProjection G z.val))
    rw [← hvz, chartProjection_point, hvz]
    simp [extendWeight, z.property]
  exact hcont'.continuousAt (hW.mem_nhds hy)

private theorem weight_measure_le (hS : IsSmoothHypersurface S)
    {b : S → ℝ} (hb : SmoothHypersurfaceWeight b) (hbc : HasCompactSupport b) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ weightedHypersurfaceArea b ≤
      M • (hypersurfaceArea S).restrict (Subtype.val '' tsupport b) := by
  classical
  let K : Set (Euclidean (d + 1)) := Subtype.val '' tsupport b
  have hK : IsCompact K := hbc.image continuous_subtype_val
  obtain ⟨M, hM⟩ := hbc.bddAbove_image (continuous_hypersurfaceWeight hS hb).continuousOn
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, ?_⟩
  rw [← withDensity_const, ← withDensity_indicator hK.isClosed.measurableSet]
  apply withDensity_mono
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ S
  · by_cases hys : (⟨y, hy⟩ : S) ∈ tsupport b
    · have hyK : y ∈ K := ⟨⟨y, hy⟩, hys, rfl⟩
      rw [indicator_of_mem hyK]
      simp only [extendWeight, dite_eq_left hy]
      exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem b hys))
    · simp [extendWeight, hy, image_eq_zero_of_notMem_tsupport hys]
  · simp [extendWeight, hy]

/-- Tomas–Stein restriction with an intrinsic nonnegative smooth compactly supported weight. -/
theorem weightedCurvedRestriction : Specs.FourierAN06.Oscillatory.weightedCurvedRestrictionType := by
  intro d S hd hS b _ hb hbc hcurv
  let K : Set (Euclidean (d + 1)) := Subtype.val '' tsupport b
  have hK : IsCompact K := hbc.image continuous_subtype_val
  have hKS : K ⊆ S := by rintro y ⟨x, _, rfl⟩; exact x.property
  have hcurvK : ∀ y ∈ K, HasNonzeroGaussianCurvature S y := by
    rintro y ⟨x, hx, rfl⟩
    exact hcurv x hx
  obtain ⟨M, hM, hweight⟩ := weight_measure_le hS hb hbc
  change weightedHypersurfaceArea b ≤ M • (hypersurfaceArea S).restrict K at hweight
  intro p hp hp'
  obtain ⟨C, hC, hbound⟩ := compactSupportRestriction hd hK hKS hcurvK p hp hp'
  let B := M ^ (1 / 2 : ℝ)
  have hB : B ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM).ne
  refine ⟨(B.toReal + 1) * C, by positivity, fun F => ?_⟩
  obtain ⟨hF, hbF⟩ := hbound F
  have hn : eLpNorm (integralFourier F) 2 (weightedHypersurfaceArea b) ≤
      B * eLpNorm (integralFourier F) 2 ((hypersurfaceArea S).restrict K) := by
    refine (eLpNorm_mono_measure _ hweight).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top]
    norm_num [B, smul_eq_mul]
  have htop := ENNReal.mul_ne_top hB hF.eLpNorm_ne_top
  refine ⟨hn.trans_lt htop.lt_top, ?_⟩
  have hn' := ENNReal.toReal_mono htop hn
  rw [ENNReal.toReal_mul] at hn'
  exact hn'.trans <| (mul_le_mul_of_nonneg_left hbF ENNReal.toReal_nonneg).trans <| by
    rw [← mul_assoc]
    gcongr
    linarith

/-- Tomas–Stein restriction for area on a compact hypersurface. -/
theorem compactCurvedRestriction : Specs.FourierAN06.Oscillatory.compactCurvedRestrictionType := by
  intro d S hd _ hS hcurv
  have h := compactSupportRestriction hd hS (subset_refl S) hcurv
  unfold hypersurfaceArea at h
  rw [Measure.restrict_restrict_of_subset (subset_refl S)] at h
  exact h

end
end FourierAN06.Oscillatory
