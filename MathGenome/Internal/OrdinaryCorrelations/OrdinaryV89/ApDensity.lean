import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSubstitution
import Mathlib.Algebra.Order.Star.Real

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OrdinaryV89

open Specs.OrdinaryV89

private theorem eqOn_of_densityMeasure_eq {d : ℕ} {U : Set (Coordinates d)}
    {f g : Coordinates d → ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hf0 : ∀ x ∈ U, 0 ≤ f x) (hg0 : ∀ x ∈ U, 0 ≤ g x)
    (hEq : ∀ E : Set (Coordinates d), MeasurableSet E → E ⊆ U →
      densityMeasure f E = densityMeasure g E) : EqOn f g U := by
  have le_of_eq (a b : Coordinates d → ℝ) (ha : ContinuousOn a U)
      (hb : ContinuousOn b U) (hb0 : ∀ x ∈ U, 0 ≤ b x)
      (hab : ∀ E : Set (Coordinates d), MeasurableSet E → E ⊆ U →
        densityMeasure a E = densityMeasure b E) :
      ∀ x ∈ U, a x ≤ b x := by
    intro x hx
    by_contra! hlt
    obtain ⟨c, hbc, hca⟩ := exists_between hlt
    obtain ⟨e, hce, hea⟩ := exists_between hca
    have hn : U ∈ 𝓝 x := hU.mem_nhds hx
    have hnb : ∀ᶠ y in 𝓝 x, b y < c := by
      exact ((hb x hx).continuousAt hn).eventually_lt continuousAt_const hbc
    have hna : ∀ᶠ y in 𝓝 x, e < a y := by
      exact continuousAt_const.eventually_lt ((ha x hx).continuousAt hn) hea
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (show {y | y ∈ U ∧ b y < c ∧ e < a y} ∈ 𝓝 x from
      Filter.Eventually.and hn (hnb.and hna))
    let B := Metric.ball x r
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hBU : B ⊆ U := fun _ hy => (hball hy).1
    have hvol0 : 0 < volume B :=
      Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩
    have hvolfin : volume B ≠ ∞ := measure_ball_ne_top
    have hlow : ENNReal.ofReal e * volume B ≤ densityMeasure a B := by
      rw [densityMeasure, withDensity_apply _ hB, ← setLIntegral_const B]
      exact setLIntegral_mono' hB fun y hy => ENNReal.ofReal_le_ofReal (hball hy).2.2.le
    have hhigh : densityMeasure b B ≤ ENNReal.ofReal c * volume B := by
      rw [densityMeasure, withDensity_apply _ hB, ← setLIntegral_const B]
      exact setLIntegral_mono' hB fun y hy => ENNReal.ofReal_le_ofReal (hball hy).2.1.le
    have hce' : ENNReal.ofReal c < ENNReal.ofReal e :=
      ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hb0 x hx) (hbc.trans hce)) |>.2 hce
    have hstrict : ENNReal.ofReal c * volume B < ENNReal.ofReal e * volume B :=
      ENNReal.mul_lt_mul_left hvol0.ne' hvolfin hce'
    exact hstrict.not_ge (hlow.trans ((hab B hB hBU).le.trans hhigh))
  intro x hx
  exact le_antisymm (le_of_eq f g hf hg hg0 hEq x hx)
    (le_of_eq g f hg hf hf0 (fun E hE hEU => (hEq E hE hEU).symm) x hx)

theorem chartDensity : chartDensityStatement := by
  intro d U V F ρ σ hU _hV hF hInj hMaps hρ hσ hρpos hσpos
  let p : Coordinates d → ℝ := fun x => σ (F x) * |(fderiv ℝ F x).det|
  have hp : ContinuousOn p U :=
    (hσ.comp hF.continuousOn hMaps).mul
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hF.continuousOn_fderiv_of_isOpen hU (by simp))).abs
  have hp0 : ∀ x ∈ U, 0 ≤ p x := fun x hx =>
    mul_nonneg (hσpos (F x) (hMaps hx)).le (abs_nonneg _)
  have hsub (E : Set (Coordinates d)) (hE : MeasurableSet E) (hEU : E ⊆ U) :
      densityMeasure σ (F '' E) = densityMeasure p E := by
    obtain ⟨hImage, hChange, _⟩ := openSubstitution volume hU hF hInj hE hEU
    rw [densityMeasure, withDensity_apply _ hImage, hChange,
      densityMeasure, withDensity_apply _ hE]
    apply setLIntegral_congr_fun hE
    intro x hx
    change _ = ENNReal.ofReal (p x)
    rw [show p x = |(fderiv ℝ F x).det| * σ (F x) by exact mul_comm _ _,
      ENNReal.ofReal_mul (abs_nonneg _)]
  constructor
  · intro h
    exact eqOn_of_densityMeasure_eq hU hρ hp (fun x hx => (hρpos x hx).le) hp0
      (fun E hE hEU => (h E hE hEU).trans (hsub E hE hEU))
  · intro h E hE hEU
    rw [hsub E hE hEU, densityMeasure, withDensity_apply _ hE,
      densityMeasure, withDensity_apply _ hE]
    exact setLIntegral_congr_fun hE fun x hx => congrArg ENNReal.ofReal (h x (hEU hx))

private theorem det_coordinateDerivative {d : ℕ} (F : Coordinates d → Coordinates d)
    (x : Coordinates d) : (coordinateDerivative F x).det = (fderiv ℝ F x).det :=
  LinearMap.det_toMatrix _ _

theorem metricDensity : metricDensityStatement := by
  intro d F x G H _hG hH h
  have hdet : G.det = ((fderiv ℝ F x).det)^2 * H.det := by
    rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_coordinateDerivative]
    ring
  rw [hdet, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq_eq_abs, mul_comm]

theorem halfSpaceDensityFromMetric : halfSpaceDensityStatement := by
  intro x hx
  change 0 < height x at hx
  have hdet : (halfSpaceMetric x).det = (halfSpaceDensity x)^2 := by
    simp only [halfSpaceMetric, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      halfSpaceDensity, inv_pow, ← pow_mul]
  rw [hdet]
  exact Real.sqrt_sq (show 0 ≤ halfSpaceDensity x from inv_nonneg.mpr (pow_nonneg hx.le _))

private theorem halfSpaceMetric_posDef {x : Coordinates 3} (hx : x ∈ upperHalfSpace) :
    (halfSpaceMetric x).PosDef := by
  change 0 < height x at hx
  exact Matrix.PosDef.one.smul (inv_pos.mpr (pow_pos hx _))

theorem halfSpaceJacobian : halfSpaceJacobianStatement := by
  intro F x hx hy h
  have hd := metricDensity (halfSpaceMetric_posDef hx) (halfSpaceMetric_posDef hy) h
  rw [halfSpaceDensityFromMetric x hx, halfSpaceDensityFromMetric (F x) hy] at hd
  change 0 < height x at hx
  change 0 < height (F x) at hy
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ hx.ne')).2
  unfold halfSpaceDensity at hd
  field_simp [hx.ne', hy.ne'] at hd
  nlinarith only [hd]

private theorem continuousOn_halfSpaceDensity : ContinuousOn halfSpaceDensity upperHalfSpace := by
  exact ((continuous_apply (2 : Fin 3)).pow 3).continuousOn.inv₀
    (fun x hx => pow_ne_zero _ (show 0 < height x from hx).ne')

theorem halfSpaceOverlap : halfSpaceOverlapStatement := by
  intro U F hU hUH hMap hF hInj hIso
  have hopen : IsOpen upperHalfSpace := isOpen_lt continuous_const (continuous_apply _)
  have hpos (x : Coordinates 3) (hx : x ∈ upperHalfSpace) : 0 < halfSpaceDensity x :=
    inv_pos.mpr (pow_pos (show 0 < height x from hx) _)
  apply (chartDensity hU hopen hF hInj hMap (continuousOn_halfSpaceDensity.mono hUH)
    continuousOn_halfSpaceDensity (fun x hx => hpos x (hUH hx)) hpos).2
  intro x hx
  have h := metricDensity (halfSpaceMetric_posDef (hUH hx)) (halfSpaceMetric_posDef (hMap hx))
    (hIso x hx)
  simpa only [halfSpaceDensityFromMetric x (hUH hx),
    halfSpaceDensityFromMetric (F x) (hMap hx)] using h

private noncomputable def liftedVolume {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (e : OpenPartialHomeomorph M (Coordinates 3)) : Measure M :=
  ((densityMeasure halfSpaceDensity).restrict e.target).map e.symm

private theorem liftedVolume_apply {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] (e : OpenPartialHomeomorph M (Coordinates 3))
    {E : Set M} (hE : MeasurableSet E) (hEs : E ⊆ e.source) :
    liftedVolume e E = densityMeasure halfSpaceDensity (e '' E) := by
  rw [liftedVolume, Measure.map_apply_of_aemeasurable
    (e.continuousOn_symm.aemeasurable e.open_target.measurableSet) hE,
    Measure.restrict_apply' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage hEs, inter_comm]

private theorem liftedVolume_eq_on_overlap {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] {e e' : OpenPartialHomeomorph M (Coordinates 3)}
    (he : e.target ⊆ upperHalfSpace) (he' : e'.target ⊆ upperHalfSpace)
    (hlocal : ∀ x ∈ e '' (e.source ∩ e'.source),
      ∃ (W : Set (Coordinates 3)) (F : Coordinates 3 → Coordinates 3),
        IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ 1 F W ∧ EqOn F (e' ∘ e.symm) W ∧
        halfSpaceMetric x = (coordinateDerivative F x).transpose *
          halfSpaceMetric (F x) * coordinateDerivative F x) :
    (liftedVolume e).restrict (e.source ∩ e'.source) =
      (liftedVolume e').restrict (e.source ∩ e'.source) := by
  let U := e '' (e.source ∩ e'.source)
  let T : Coordinates 3 → Coordinates 3 := e' ∘ e.symm
  have hU : IsOpen U := e.isOpen_image_source_inter e'.open_source
  have hUn (x : Coordinates 3) (hx : x ∈ U) : x ∈ e.target ∧ e.symm x ∈ e'.source := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨e.mapsTo hy.1, by simpa only [e.left_inv hy.1] using hy.2⟩
  have hDiff : ContDiffOn ℝ 1 T U := by
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨W, F, hW, hxW, hF, hEq, _⟩ := hlocal x hx
    exact ⟨W, hW, hxW, hF.congr_mono (fun y hy => (hEq hy.2).symm) inter_subset_right⟩
  have hInj : InjOn T U := fun x hx y hy hxy =>
    e.symm.injOn (hUn x hx).1 (hUn y hy).1 (e'.injOn (hUn x hx).2 (hUn y hy).2 hxy)
  have hMetric (x : Coordinates 3) (hx : x ∈ U) :
      halfSpaceMetric x = (coordinateDerivative T x).transpose *
        halfSpaceMetric (T x) * coordinateDerivative T x := by
    obtain ⟨W, F, hW, hxW, _, hEq, hG⟩ := hlocal x hx
    have hEv : F =ᶠ[𝓝 x] T := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      exact hEq hy
    have hDT : coordinateDerivative F x = coordinateDerivative T x := by
      unfold coordinateDerivative
      rw [hEv.fderiv_eq]
    rw [← hDT, ← (show F x = T x from hEq hxW)]
    exact hG
  apply (Measure.restrict_congr_meas (e.open_source.inter e'.open_source).measurableSet).2
  intro E hEsub hE
  have hEs := hEsub.trans inter_subset_left
  have hEs' := hEsub.trans inter_subset_right
  have hImage : MeasurableSet (e '' E) := by
    rw [e.image_eq_target_inter_inv_preimage hEs]
    have hMeas : Measurable (fun z : e.target => e.symm (z : Coordinates 3)) :=
      (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).measurable
    have hLift := (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.2
      (hMeas hE)
    change MeasurableSet (Subtype.val '' ((Subtype.val : e.target → Coordinates 3) ⁻¹'
      ((e.symm : Coordinates 3 → M) ⁻¹' E))) at hLift
    simpa only [Subtype.image_preimage_coe, inter_comm] using hLift
  have hTimage : T '' (e '' E) = e' '' E := by
    rw [Set.image_image]
    exact Set.image_congr fun y hy => congrArg e' (e.left_inv (hEs hy))
  rw [liftedVolume_apply e hE hEs, liftedVolume_apply e' hE hEs', ← hTimage]
  exact halfSpaceOverlap hU (fun x hx => he (hUn x hx).1)
    (fun x hx => he' (e'.mapsTo (hUn x hx).2)) hDiff hInj hMetric
    (e '' E) hImage (Set.image_mono hEsub)

theorem quotientVolume : quotientVolumeStatement := by
  intro M _ _ _ ι e cover hCover hTarget hLocal
  let S : ι → Set M := fun i => (e i).source
  let P : ℕ → Set M := disjointed (S ∘ cover)
  let m : ι → Measure M := fun i => liftedVolume (e i)
  let μ := Measure.sum fun n => (m (cover n)).restrict (P n)
  have hS (i : ι) : MeasurableSet (S i) := (e i).open_source.measurableSet
  have hP (n : ℕ) : MeasurableSet (P n) := MeasurableSet.disjointed (fun k => hS (cover k)) n
  have hPS (n : ℕ) : P n ⊆ S (cover n) := disjointed_subset (S ∘ cover) n
  have hUnion : ⋃ n, P n = univ := iUnion_disjointed.trans hCover
  have hFormula (E : Set M) (hE : MeasurableSet E) :
      μ E = ∑' n, densityMeasure halfSpaceDensity (e (cover n) '' (E ∩ P n)) := by
    rw [show μ = Measure.sum _ from rfl, Measure.sum_apply _ hE]
    congr with n
    rw [Measure.restrict_apply hE]
    exact liftedVolume_apply _ (hE.inter (hP n)) (inter_subset_right.trans (hPS n))
  refine ⟨μ, ⟨?_, hFormula⟩, ?_⟩
  · intro i E hE hEs
    have hPiece (n : ℕ) : m (cover n) (E ∩ P n) = m i (E ∩ P n) := by
      apply (Measure.restrict_congr_meas ((hS (cover n)).inter (hS i))).1
        (liftedVolume_eq_on_overlap (hTarget (cover n)) (hTarget i) (hLocal (cover n) i))
      · exact subset_inter (inter_subset_right.trans (hPS n)) (inter_subset_left.trans hEs)
      · exact hE.inter (hP n)
    have hDisj : Pairwise (Function.onFun Disjoint (fun n => E ∩ P n)) :=
      fun a b hab => (disjoint_disjointed (S ∘ cover) hab).mono inter_subset_right inter_subset_right
    have hEunion : ⋃ n, E ∩ P n = E := by rw [← inter_iUnion, hUnion, inter_univ]
    calc
      μ E = ∑' n, m (cover n) (E ∩ P n) := by
        rw [show μ = Measure.sum _ from rfl, Measure.sum_apply _ hE]
        simp only [Measure.restrict_apply hE]
      _ = ∑' n, m i (E ∩ P n) := tsum_congr hPiece
      _ = m i E := by rw [← measure_iUnion hDisj (fun n => hE.inter (hP n)), hEunion]
      _ = densityMeasure halfSpaceDensity (e i '' E) := liftedVolume_apply _ hE hEs
  · intro ν hν
    exact Measure.ext fun E hE => (hν.2 E hE).trans (hFormula E hE).symm

end OrdinaryV89
