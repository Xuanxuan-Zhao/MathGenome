import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZTranslatedFourierRecovery
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositiveApproximation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZTranslatedPeriodTest
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace LocalUniformity.Eisenstein.ZTranslatedFourierRecovery

open ZTranslatedFourierRecoverySpec ZTranslatedPeriodTestSpec
open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec ZHeightTestSpec
open KubSpec (level Group upperShear)
open AN06.Fourier.TorusSpec
open Classical

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

open private phaseArgument from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions
open private norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private coefficient_equal_of_tests from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open private isOpen_upper integralAction_det integralAction_upper integralAction_measurable integralAction_volume
  integralAction_mul integralAction_one integralAction_inv projection_on_upper projection_invariant
  prism_compact from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
open private action_continuousOn from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
open private action_of_shear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
open private translated_prism_cutoff ae_prism_point from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZTranslatedPeriodTest

attribute [local instance] ZEnergySpec.orbitBorel
local instance (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

noncomputable def modelSeries : modelSeriesType :=
  ZTranslatedFourierRecoverySpec.modelSeries

/-- Trace-dual frequencies in the period basis (R, Rω). -/
def torusFrequency : Integer ≃ (Fin 2 → ℤ) where
  toFun h := ![h.im, h.re - h.im]
  invFun k := ⟨k 1 + k 0, k 0⟩
  left_inv h := by apply QuadraticAlgebra.ext <;> simp
  right_inv k := by
    funext i
    fin_cases i <;> simp

local instance : Countable Integer := Countable.of_equiv _ torusFrequency.symm

private abbrev Circle := AddCircle (1 : ℝ)

private def toTorus (t : ℝ × ℝ) : Torus 1 2 :=
  ![(t.1 : Circle), (t.2 : Circle)]

private def fromTorus (x : Torus 1 2) : ℝ × ℝ :=
  ((AddCircle.equivIoc 1 0 (x 0)).val, (AddCircle.equivIoc 1 0 (x 1)).val)

private theorem squareMeasure_prod : squareMeasure =
    (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)) := by
  rw [squareMeasure, Measure.volume_eq_prod, Measure.prod_restrict]

private theorem squareMeasure_univ : squareMeasure univ = 1 := by
  rw [squareMeasure_prod, ← univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Ico]

private instance : IsFiniteMeasure squareMeasure :=
  ⟨by simp [squareMeasure_univ]⟩

private instance (a b : ℝ) : IsFiniteMeasure (prismMeasure a b) := by
  unfold prismMeasure
  infer_instance

private theorem toTorus_preserving : MeasurePreserving toTorus squareMeasure (AN06.Fourier.TorusSpec.haar 1 2) := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume))] at h
  rw [squareMeasure_prod]
  have hv : (volume : Measure Circle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  rw [hv] at h
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Circle)
  have he : MeasurePreserving e (AN06.Fourier.TorusSpec.haar 1 2)
      ((AddCircle.haarAddCircle (T := 1)).prod AddCircle.haarAddCircle) :=
    measurePreserving_piFinTwo _
  convert he.symm.comp (h.prod h) using 1
  funext t i
  fin_cases i <;> rfl

private theorem fromTorus_left_inverse :
    (fromTorus ∘ toTorus) =ᵐ[squareMeasure] id := by
  rw [squareMeasure, Measure.restrict_congr_set (show
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1 ×ˢ Ioc 0 1 from by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)),
      Measure.quasiMeasurePreserving_snd.ae (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))] with t ht₁ ht₂
    exact propext (and_congr (iff_of_eq ht₁) (iff_of_eq ht₂)))]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ)))
    (measurableSet_Ioc.prod measurableSet_Ioc)] with t ht
  have h₁ : t.1 ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using ht.1
  have h₂ : t.2 ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using ht.2
  simp [fromTorus, toTorus, AddCircle.equivIoc_coe_eq h₁, AddCircle.equivIoc_coe_eq h₂]

private theorem fromTorus_preserving : MeasurePreserving fromTorus (AN06.Fourier.TorusSpec.haar 1 2) squareMeasure := by
  have hₘ (i : Fin 2) : Measurable (fun x : Torus 1 2 => (AddCircle.equivIoc 1 0 (x i)).val) :=
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc 1 0).measurable.comp
      (measurable_pi_apply i))
  have hm : Measurable fromTorus := (hₘ 0).prodMk (hₘ 1)
  refine ⟨hm, ?_⟩
  rw [← toTorus_preserving.map_eq, Measure.map_map hm
    toTorus_preserving.measurable, Measure.map_congr fromTorus_left_inverse, Measure.map_id]

private theorem square_phase (h : Integer) (y : ℝ) (t : ℝ × ℝ) :
    phase (frequency h * horizontal (squareCoordinates y t)) = mode 1 2 (torusFrequency h) (toTorus t) := by
  change phase (frequency h * (embedding level * ((t.1 : ℂ) + (t.2 : ℂ) * omega))) = _
  have hR : embedding level ≠ 0 := by
    rw [show level = (9 : Integer) by decide, map_ofNat]
    norm_num
  have hm : frequency h * embedding level = embedding h := div_mul_cancel₀ _ hR
  have hp : phase (frequency h * (embedding level * ((t.1 : ℂ) + (t.2 : ℂ) * omega))) =
      additivePhase ((torusFrequency h 0 : ℝ) * t.1 + (torusFrequency h 1 : ℝ) * t.2) := by
    rw [← mul_assoc, hm, phase, phaseArgument, embedding_apply]
    obtain ⟨ho₁, ho₂⟩ := omega_coordinates
    congr 1
    simp only [torusFrequency, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, ho₁, ho₂, Int.cast_sub]
    have hS : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    ring
  rw [hp]
  change _ = ∏ j : Fin 2, _root_.fourier (torusFrequency h j) (toTorus t j)
  rw [Fin.prod_univ_two]
  simp only [toTorus, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add]
  unfold additivePhase
  congr 1
  push_cast
  ring

private theorem mode_star (k : Fin 2 → ℤ) (x : Torus 1 2) :
    star (mode 1 2 k x) = mode 1 2 (-k) x := by
  change star (∏ j : Fin 2, _root_.fourier (k j) (x j)) =
    ∏ j : Fin 2, _root_.fourier (-k j) (x j)
  rw [star_prod]
  exact Finset.prod_congr rfl fun j _ => fourier_neg.symm

private theorem coefficient_on_square (h : Integer) (y : ℝ) {f : Torus 1 2 → ℂ}
    (hf : AEStronglyMeasurable f (AN06.Fourier.TorusSpec.haar 1 2)) :
    (∫ t, f (toTorus t) * star (phase (frequency h * horizontal (squareCoordinates y t))) ∂squareMeasure) =
      coefficient 1 2 f (torusFrequency h) := by
  simp_rw [square_phase, mode_star]
  unfold coefficient
  rw [← toTorus_preserving.map_eq, integral_map toTorus_preserving.measurable.aemeasurable]
  rw [toTorus_preserving.map_eq]
  exact hf.mul (mode 1 2 _).continuous.aestronglyMeasurable


private theorem mode_coefficient (k l : Fin 2 → ℤ) :
    coefficient 1 2 (mode 1 2 k) l = if l = k then 1 else 0 := by
  obtain ⟨b, hb, hrepr⟩ := LocalUniformity.PositiveApproximation.hilbert 2
  have he : (b k : Torus 1 2 → ℂ) =ᵐ[AN06.Fourier.TorusSpec.haar 1 2] mode 1 2 k := by
    rw [hb k]
    exact (mode 1 2 k).coeFn_toLp (p := 2) (𝕜 := ℂ) (AN06.Fourier.TorusSpec.haar 1 2)
  have hcoef : coefficient 1 2 (b k) l = coefficient 1 2 (mode 1 2 k) l :=
    integral_congr_ae (he.mono fun x hx => by dsimp only; rw [hx])
  rw [← hcoef, ← (hrepr (b k)).1 l, HilbertBasis.repr_self]
  simp [lp.single_apply, Pi.single_apply]

private theorem phaseContinuous : Continuous phase := by
  unfold phase additivePhase trace
  fun_prop

theorem model_coefficient : modelCoefficientStatement := by
  intro A y _ hA h
  let χ (n : Integer) (t : ℝ × ℝ) :=
    phase (frequency n * horizontal (squareCoordinates y t))
  have hc (n : Integer) : Continuous (χ n) := by
    rw [show χ n = fun t => mode 1 2 (torusFrequency n) (toTorus t) from
      funext (square_phase n y)]
    exact (mode 1 2 _).continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (AddCircle.continuous_mk' 1).comp continuous_fst
      · exact (AddCircle.continuous_mk' 1).comp continuous_snd)
  have hn (n : Integer) (t : ℝ × ℝ) : ‖χ n t‖ = 1 := norm_phase _
  let G (n : Integer) (t : ℝ × ℝ) := A n y * χ n t * star (χ h t)
  have hnG (n : Integer) (t : ℝ × ℝ) : ‖G n t‖ = ‖A n y‖ := by
    simp [G, hn]
  have hG (n : Integer) : Integrable (G n) squareMeasure := by
    refine (integrable_const ‖A n y‖).mono' ?_ (ae_of_all _ fun t => (hnG n t).le)
    exact ((continuous_const.mul (hc n)).mul (hc h).star).aestronglyMeasurable
  have hGn (n : Integer) : (∫ t, ‖G n t‖ ∂squareMeasure) = ‖A n y‖ := by
    simp only [hnG, integral_const]
    simp [Measure.real, squareMeasure_univ]
  have hsum : Summable (fun n => ∫ t, ‖G n t‖ ∂squareMeasure) := by simpa only [hGn] using hA
  have hterm (n : Integer) :
      (∫ t, G n t ∂squareMeasure) = if n = h then A h y else 0 := by
    dsimp [G]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change A n y * (∫ t, χ n t * star (χ h t) ∂squareMeasure) = _
    have ht : (∫ t, χ n t * star (χ h t) ∂squareMeasure) =
      coefficient 1 2 (mode 1 2 (torusFrequency n)) (torusFrequency h) := by
        exact (integral_congr_ae (ae_of_all _ fun t => by simp only [χ, square_phase n y])).trans
          (coefficient_on_square h y (mode 1 2 (torusFrequency n)).continuous.aestronglyMeasurable)
    exact (congrArg (A n y * ·) ht).trans (by
      rw [mode_coefficient]
      by_cases he : n = h
      · simp [he]
      · simp [he, Ne.symm he, torusFrequency.injective.eq_iff])
  change (∫ t, modelSeries A (squareCoordinates y t) * star (χ h t) ∂squareMeasure) = _
  have hfun (t : ℝ × ℝ) :
      modelSeries A (squareCoordinates y t) * star (χ h t) = ∑' n, G n t := by
    change (∑' n, A n y * χ n t) * star (χ h t) = _
    rw [tsum_mul_right]
  simp_rw [hfun, ← integral_tsum_of_summable_integral_norm hG hsum, hterm]
  simp

private theorem square_uniqueness (y : ℝ) {f g : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 squareMeasure) (hg : MemLp g 2 squareMeasure)
    (he : ∀ h : Integer,
      (∫ t, f t * star (phase (frequency h * horizontal (squareCoordinates y t))) ∂squareMeasure) =
      (∫ t, g t * star (phase (frequency h * horizontal (squareCoordinates y t))) ∂squareMeasure)) :
    f =ᵐ[squareMeasure] g := by
  let F := f ∘ fromTorus
  let G := g ∘ fromTorus
  have hF : MemLp F 2 (AN06.Fourier.TorusSpec.haar 1 2) := hf.comp_measurePreserving fromTorus_preserving
  have hG : MemLp G 2 (AN06.Fourier.TorusSpec.haar 1 2) := hg.comp_measurePreserving fromTorus_preserving
  have hfid : F ∘ toTorus =ᵐ[squareMeasure] f :=
    fromTorus_left_inverse.mono fun t ht => congrArg f ht
  have hgid : G ∘ toTorus =ᵐ[squareMeasure] g :=
    fromTorus_left_inverse.mono fun t ht => congrArg g ht
  obtain ⟨b, _, hrepr⟩ := LocalUniformity.PositiveApproximation.hilbert 2
  have hLp : hF.toLp F = hG.toLp G := by
    apply b.repr.injective
    ext k
    rw [(hrepr _).1 k, (hrepr _).1 k]
    obtain ⟨h, rfl⟩ := torusFrequency.surjective k
    calc
      _ = coefficient 1 2 F (torusFrequency h) :=
        integral_congr_ae (hF.coeFn_toLp.mono fun t ht => by rw [ht])
      _ = _ := (coefficient_on_square h y hF.aestronglyMeasurable).symm
      _ = _ := integral_congr_ae (hfid.mono fun t ht => by dsimp only [Function.comp_apply] at ht ⊢; rw [ht])
      _ = _ := he h
      _ = _ := integral_congr_ae (hgid.symm.mono fun t ht => by dsimp only [Function.comp_apply] at ht ⊢; rw [ht])
      _ = _ := coefficient_on_square h y hG.aestronglyMeasurable
      _ = _ := integral_congr_ae (hG.coeFn_toLp.symm.mono fun t ht => by dsimp only; rw [ht])
  have hfg : F =ᵐ[AN06.Fourier.TorusSpec.haar 1 2] G :=
    hF.coeFn_toLp.symm.trans (hLp ▸ hG.coeFn_toLp)
  exact hfid.symm.trans ((toTorus_preserving.quasiMeasurePreserving.ae_eq_comp hfg).trans hgid)

private theorem memLp_sections {a b : ℝ} {f : ℝ × (ℝ × ℝ) → ℂ}
    (hf : MemLp f 2 (prismMeasure a b)) :
    ∀ᵐ y ∂volume.restrict (Icc a b), MemLp (fun t => f (y,t)) 2 squareMeasure := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hI.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with y hy hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hy

private theorem integrable_squareCoefficient {a b : ℝ} {f : Coordinates → ℂ}
    (hf : MemLp (f ∘ prismCoordinates) 2 (prismMeasure a b)) (h : Integer) :
    IntegrableOn (squareCoefficient h f) (Icc a b) := by
  let P (p : ℝ × (ℝ × ℝ)) := star (phase (frequency h * horizontal (prismCoordinates p)))
  have hP : Continuous P := by
    change Continuous (fun p : ℝ × (ℝ × ℝ) => star (phase (frequency h * (embedding level *
      ((p.2.1 : ℂ) + (p.2.2 : ℂ) * omega)))))
    exact (phaseContinuous.comp (by fun_prop)).star
  have hI : Integrable (fun p => (f ∘ prismCoordinates) p * P p) (prismMeasure a b) := by
    refine (hf.integrable (by norm_num)).norm.mono' (hf.aestronglyMeasurable.mul hP.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun p => by simp [P, norm_phase])
  exact hI.integral_prod_left

private theorem prismCoordinates_continuous : Continuous prismCoordinates := by
  unfold prismCoordinates squareCoordinates CuspSpec.coordinatesAt
  fun_prop

private theorem area_pos : 0 < translatedPeriodCell.area :=
  abs_pos.mpr translatedPeriodCell.independent

theorem prism_uniqueness : prismUniquenessStatement := by
  have hmap := ZTranslatedPeriodTest.prism_coordinates_measure
  intro a b _ _ f g hf hg he
  let c := (ENNReal.ofReal translatedPeriodCell.area)⁻¹
  have hc₀ : c ≠ 0 := by simp [c]
  have hc₁ : c ≠ (∞ : ℝ≥0∞) := by simp [c, ENNReal.ofReal_ne_zero_iff.mpr area_pos]
  have pull (q : Coordinates → ℂ) (hq : MemLp q 2 (prismVolume translatedPeriodCell a b)) :
      MemLp (q ∘ prismCoordinates) 2 (prismMeasure a b) := by
    apply MemLp.comp_measurePreserving (ν := c • prismVolume translatedPeriodCell a b)
      (hq.smul_measure hc₁)
    exact ⟨prismCoordinates_continuous.measurable, hmap a b⟩
  have hF := pull f hf
  have hG := pull g hg
  have hcoeff (h : Integer) : squareCoefficient h f =ᵐ[volume.restrict (Icc a b)] squareCoefficient h g :=
    coefficient_equal_of_tests (integrable_squareCoefficient hF h) (integrable_squareCoefficient hG h) (he h)
  have hsections : ∀ᵐ y ∂volume.restrict (Icc a b),
      (fun t => f (squareCoordinates y t)) =ᵐ[squareMeasure] fun t => g (squareCoordinates y t) := by
    filter_upwards [memLp_sections hF, memLp_sections hG, ae_all_iff.mpr hcoeff] with y hyf hyg hye
    exact square_uniqueness y hyf hyg hye
  let fm := hf.aestronglyMeasurable.mk f
  let gm := hg.aestronglyMeasurable.mk g
  have hfm : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hp : QuasiMeasurePreserving prismCoordinates (prismMeasure a b)
      (prismVolume translatedPeriodCell a b) :=
    ⟨prismCoordinates_continuous.measurable, by rw [hmap a b]; exact Measure.smul_absolutelyContinuous⟩
  have hmf := hp.ae_eq_comp hf.aestronglyMeasurable.ae_eq_mk
  have hmg := hp.ae_eq_comp hg.aestronglyMeasurable.ae_eq_mk
  have hme : fm ∘ prismCoordinates =ᵐ[prismMeasure a b] gm ∘ prismCoordinates := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hfm.comp prismCoordinates_continuous.measurable) (hgm.comp prismCoordinates_continuous.measurable))).2
    filter_upwards [hsections, Measure.ae_ae_eq_curry_of_prod hmf, Measure.ae_ae_eq_curry_of_prod hmg] with y hy hyf hyg
    exact hyf.symm.trans (hy.trans hyg)
  have hme' := (ae_map_iff prismCoordinates_continuous.measurable.aemeasurable
    (measurableSet_eq_fun hfm hgm)).2 hme
  rw [hmap a b, Measure.ae_ennreal_smul_measure_iff hc₀] at hme'
  have hme'' : fm =ᵐ[prismVolume translatedPeriodCell a b] gm := hme'
  exact hf.aestronglyMeasurable.ae_eq_mk.trans (hme''.trans hg.aestronglyMeasurable.ae_eq_mk.symm)


private theorem level_embedding_ne_zero : embedding level ≠ 0 := by
  rw [show level = (9 : Integer) by decide, map_ofNat]
  norm_num

private theorem omega_im_ne_zero : omega.im ≠ 0 := by
  rw [omega_coordinates.2]
  positivity

private theorem prismCoordinates_embedding : MeasurableEmbedding prismCoordinates := by
  apply prismCoordinates_continuous.measurableEmbedding
  intro p q hpq
  have hh := congrArg horizontal hpq
  change embedding level * ((p.2.1 : ℂ) + (p.2.2 : ℂ) * omega) =
    embedding level * ((q.2.1 : ℂ) + (q.2.2 : ℂ) * omega) at hh
  have he := mul_left_cancel₀ level_embedding_ne_zero hh
  have hi := congrArg Complex.im he
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add] at hi
  have ht₂ := mul_right_cancel₀ omega_im_ne_zero hi
  have hv := congrArg Complex.re he
  simp only [ht₂, Complex.add_re, Complex.ofReal_re, add_left_inj] at hv
  exact Prod.ext (congrArg (fun x : Coordinates => x 2) hpq) (Prod.ext hv ht₂)

private theorem prism_subset_upper {a b : ℝ} (ha : 0 < a) :
    prism translatedPeriodCell a b ⊆ upper :=
  fun _ hp => ha.trans_le hp.2.1

private theorem prism_cover (p : Coordinates) (hp : p ∈ upper) :
    ∃ (t : Integer) (n : ℕ) (q : Coordinates),
      q ∈ prism translatedPeriodCell (1 / (n + 2 : ℝ)) (n + 2 : ℝ) ∧
        p = integralAction (upperShear (level * t)) q := by
  let z := horizontal p / embedding level
  let v := z.im / omega.im
  let u := z.re - v * omega.re
  have hz : (u : ℂ) + (v : ℂ) * omega = z := by
    apply Complex.ext
    · simp [u, Complex.mul_re]
    · simp [v, Complex.mul_im, div_mul_cancel₀ _ omega_im_ne_zero]
  let t : Integer := ⟨⌊u⌋, ⌊v⌋⟩
  let a := u - (⌊u⌋ : ℝ)
  let b := v - (⌊v⌋ : ℝ)
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le u), (Int.fract_lt_one u).le⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le v), (Int.fract_lt_one v).le⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (p 2) ((p 2)⁻¹))
  have hn₁ : p 2 ≤ (n + 2 : ℝ) := by linarith [le_max_left (p 2) ((p 2)⁻¹)]
  have hn₂ : (1 / (n + 2 : ℝ)) ≤ p 2 := by
    have hym : (p 2)⁻¹ ≤ (n + 2 : ℝ) := by linarith [le_max_right (p 2) ((p 2)⁻¹)]
    have hpos : 0 < p 2 := hp
    simpa using (inv_le_inv₀ (by positivity : 0 < (n + 2 : ℝ)) (inv_pos.mpr hpos)).2 hym
  let q := squareCoordinates (p 2) (a,b)
  refine ⟨t,n,q, ⟨?_, ⟨hn₂,hn₁⟩⟩, ?_⟩
  · refine ⟨(a,b), ⟨ha,hb⟩, ?_⟩
    change 0 + (a : ℂ) * embedding level + (b : ℂ) * (embedding level * omega) =
      embedding level * ((a : ℂ) + (b : ℂ) * omega)
    ring
  · have hq : q ∈ upper := hp
    rw [action_of_shear _ hq]
    have hhorizontal : horizontal q + embedding (level * t) = horizontal p := by
      change embedding level * ((a : ℂ) + (b : ℂ) * omega) + embedding (level * t) = horizontal p
      rw [map_mul, ← mul_add]
      have he : ((a : ℂ) + (b : ℂ) * omega) + embedding t = (u : ℂ) + (v : ℂ) * omega := by
        rw [embedding_apply]
        dsimp [a,b,t]
        simp only [Int.fract]
        push_cast
        ring
      rw [he, hz, mul_div_cancel₀ _ level_embedding_ne_zero]
    funext i
    fin_cases i
    · simpa [translate, horizontal, Complex.add_re] using (congrArg Complex.re hhorizontal).symm
    · simpa [translate, horizontal, Complex.add_im] using (congrArg Complex.im hhorizontal).symm
    · rfl

private theorem continuousOn_integralAction (g : Group) :
    ContinuousOn (integralAction g) upper :=
  action_continuousOn _ (integralAction_det g)

private def upperAction (g : Group) : Coordinates → Coordinates :=
  upper.piecewise (integralAction g) id

private theorem upperAction_on (g : Group) {p : Coordinates} (hp : p ∈ upper) :
    upperAction g p = integralAction g p := piecewise_eq_of_mem _ _ _ hp

private theorem upperAction_embedding (g : Group) : MeasurableEmbedding (upperAction g) := by
  have hm (k : Group) : Measurable (upperAction k) :=
    (integralAction_measurable k).piecewise isOpen_upper.measurableSet measurable_id
  have h (k : Group) : Function.LeftInverse (upperAction k⁻¹) (upperAction k) := by
    intro p
    by_cases hp : p ∈ upper
    · rw [upperAction_on _ hp, upperAction_on _ (integralAction_upper k hp), integralAction_inv _ hp]
    · simp [upperAction, hp]
  let e : Coordinates ≃ᵐ Coordinates :=
    ⟨⟨upperAction g, upperAction g⁻¹, h g, by intro p; simpa only [inv_inv] using h g⁻¹ p⟩, hm g, hm g⁻¹⟩
  exact e.measurableEmbedding

private theorem hyperbolicVolume_ac : hyperbolicVolume ≪ volume.restrict upper :=
  withDensity_absolutelyContinuous _ _

private theorem upperVolume_ac : volume.restrict upper ≪ hyperbolicVolume := by
  intro s hs
  have h : ∀ᵐ p ∂hyperbolicVolume, p ∉ s := by simpa [ae_iff] using hs
  rw [hyperbolicVolume, ae_withDensity_iff (by fun_prop)] at h
  have hh : ∀ᵐ p ∂(volume : Measure Coordinates).restrict upper, p ∉ s := by
    filter_upwards [h, ae_restrict_mem isOpen_upper.measurableSet] with p h₁ h₂
    exact h₁ (ENNReal.ofReal_ne_zero_iff.mpr (by change 0 < 1 / p 2 ^ 3; exact one_div_pos.mpr (pow_pos h₂ _)))
  simpa [ae_iff] using hh

/-- Extend the action by the identity away from upper half-space to apply the
measure-transport lemmas on the ambient coordinate space. -/
private theorem upperAction_preserving (g : Group) :
    MeasurePreserving (upperAction g) hyperbolicVolume hyperbolicVolume := by
  refine ⟨(upperAction_embedding g).measurable, ?_⟩
  rw [Measure.map_congr (hyperbolicVolume_ac.ae_le
    ((ae_restrict_mem (μ := (volume : Measure Coordinates)) isOpen_upper.measurableSet).mono
      fun _ hp => upperAction_on g hp)), integralAction_volume]

private theorem raw_memLp_on_prism
    {ν : Character} {π : PrimaryPrime} {H : Subgroup Group} (hg : Geometry H (level * π.val))
    (d : VolumeFrame H) {r₀ : OrbitSpace H → ℂ} (hr : RawResidue d ν π r₀)
    (g : Group) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    MemLp (r₀ ∘ translatedProjection H g) 2 (prismVolume translatedPeriodCell a b) := by
  have hmap := ZTranslatedPeriodTest.prism_coordinates_measure
  let j := translatedProjection H g
  obtain ⟨χ, hχ, hχK⟩ := translated_prism_cutoff hg g (b := b) ha
  obtain ⟨F, hF⟩ := (hr χ hχ).1
  obtain ⟨R, _, hR⟩ := (hr χ hχ).2 F hF
  obtain ⟨hQMP, P, hP⟩ := ZTranslatedPeriodTest.translated_prism_pullback
    H _ hg d g a b ha hab univ isOpen_univ (subset_univ _)
  let v : L2 (d.measure.restrict univ) := (Lp.memLp (scalarMap d R)).restrict univ |>.toLp _
  have hv : (v : OrbitSpace H → ℂ) =ᵐ[d.measure.restrict univ] χ * r₀ :=
    (MemLp.coeFn_toLp _).trans (ae_restrict_of_ae hR)
  have hV : MemLp ((r₀ ∘ j) ∘ prismCoordinates) 2 (prismMeasure a b) := by
    refine (memLp_congr_ae ((hP v).trans ?_)).mp (Lp.memLp (P v))
    filter_upwards [hQMP.ae_eq_comp hv, ae_prism_point (a := a) (b := b)] with x hx hq
    have hχ₁ := hχK (mem_image_of_mem j hq)
    change χ (j (prismCoordinates x)) = 1 at hχ₁
    simpa [j, Function.comp_def, Pi.mul_apply, hχ₁] using hx
  have hscaled := (prismCoordinates_embedding.memLp_map_measure_iff).2 hV
  rw [hmap a b] at hscaled
  have h := hscaled.smul_measure (c := ENNReal.ofReal translatedPeriodCell.area) ENNReal.ofReal_ne_top
  simpa [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr area_pos)
    ENNReal.ofReal_ne_top] using h

private theorem hyperbolic_restrict_ac {Q : Set Coordinates} (hQ : MeasurableSet Q) :
    hyperbolicVolume.restrict Q ≪ (volume : Measure Coordinates).restrict Q := by
  rw [hyperbolicVolume, restrict_withDensity hQ]
  exact (withDensity_absolutelyContinuous _ _).trans
    ((Measure.restrict_mono Subset.rfl Measure.restrict_le_self).absolutelyContinuous)

private theorem model_eq_raw
    {ν : Character} {π : PrimaryPrime} {H : Subgroup Group} (hg : Geometry H (level * π.val))
    (d : VolumeFrame H) {r₀ : OrbitSpace H → ℂ} (hr : RawResidue d ν π r₀)
    (g : Group) (f : Coordinates → ℂ) (hf : ContinuousOn f upper)
    (hper : ∀ (t : Integer) (p : Coordinates), p ∈ upper → f (translate (level * t) p) = f p)
    (htest : ∀ (t : Integer) (a b : ℝ), 0 < a → a < b →
      ∀ (h : Integer) (φ : ℝ → ℂ), HeightTest a b φ →
        heightPairing a b φ (squareCoefficient h (r₀ ∘ translatedProjection H (g * upperShear (level * t)))) =
        heightPairing a b φ (squareCoefficient h f)) :
    (r₀ ∘ translatedProjection H g) =ᵐ[hyperbolicVolume] f := by
  let Q (n : ℕ) := prism translatedPeriodCell (1 / (n + 2 : ℝ)) (n + 2 : ℝ)
  let B (i : Integer × ℕ) := upperAction (upperShear (level * i.1)) '' Q i.2
  have hcov : upper ⊆ ⋃ i, B i := by
    intro p hp
    obtain ⟨t,n,q,hq,rfl⟩ := prism_cover p hp
    apply mem_iUnion.mpr
    exact ⟨(t,n), q, hq, upperAction_on _ (prism_subset_upper (by positivity) hq)⟩
  have hres : hyperbolicVolume.restrict upper = hyperbolicVolume := by
    rw [hyperbolicVolume, restrict_withDensity isOpen_upper.measurableSet,
      Measure.restrict_restrict isOpen_upper.measurableSet, inter_self]
  rw [← hres]
  apply ae_restrict_of_ae_restrict_of_subset hcov
  apply (ae_restrict_iUnion_iff B _).2
  rintro ⟨t,n⟩
  let a : ℝ := 1 / (n + 2 : ℝ)
  let b : ℝ := n + 2
  let k := upperShear (level * t)
  have ha : 0 < a := by positivity
  have hb : a < b := by
    have : (2 : ℝ) ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (div_lt_iff₀ (by positivity : 0 < b)).2 (by nlinarith)
  have hQc : IsCompact (Q n) := prism_compact _ _ _
  have hQu := prism_subset_upper (b := b) ha
  have hcf := hf.mono hQu
  have hLf : MemLp f 2 (prismVolume translatedPeriodCell a b) := by
    obtain ⟨C,hC⟩ := hQc.exists_bound_of_continuousOn hcf
    let : IsFiniteMeasure ((volume : Measure Coordinates).restrict (prism translatedPeriodCell a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hQc.measure_lt_top⟩
    exact (memLp_top_of_bound (hcf.aestronglyMeasurable hQc.measurableSet) C
      (ae_restrict_of_forall_mem hQc.measurableSet hC)).mono_exponent (by simp)
  have he := prism_uniqueness a b ha hb _ f
    (raw_memLp_on_prism hg d hr (g * k) ha hb) hLf (htest t a b ha hb)
  have hpres := (upperAction_preserving k).restrict_image_emb (upperAction_embedding k) (Q n)
  change _ =ᵐ[hyperbolicVolume.restrict (upperAction k '' Q n)] _
  rw [← hpres.map_eq]
  apply (upperAction_embedding k).ae_map_iff.2
  filter_upwards [(hyperbolic_restrict_ac hQc.measurableSet).ae_le he,
    ae_restrict_mem (μ := hyperbolicVolume) hQc.measurableSet] with p hp hpm
  have hu := hQu hpm
  change r₀ (translatedProjection H g (upperAction k p)) = f (upperAction k p)
  rw [upperAction_on _ hu, action_of_shear _ hu, hper t p hu, ← action_of_shear _ hu]
  change r₀ (projection H (integralAction g (integralAction k p))) = f p
  rw [← integralAction_mul _ _ hu]
  exact hp

private theorem quotient_eq_of_lifts {H : Subgroup Group} (hg : QuotientCharts H)
    (d : VolumeFrame H) {F G : OrbitSpace H → ℂ}
    (h : F ∘ projection H =ᵐ[hyperbolicVolume] G ∘ projection H) :
    F =ᵐ[d.measure] G := by
  let := hg.2.1
  let := hg.1
  choose c hc using fun x => ZEnergy.chart_cover hg x
  let U (x : OrbitSpace H) := range (c x).chartMap
  have ho (x) : IsOpen (U x) := (c x).open_embedding.isOpen_range
  have hcov : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hc x⟩
  let : Nonempty (OrbitSpace H) := ⟨projection H (fun _ => 1)⟩
  obtain ⟨idx, hidx⟩ := isLindelof_univ.indexed_countable_subcover U ho hcov
  have he (x : OrbitSpace H) : F =ᵐ[d.measure.restrict (U x)] G := by
    let C := c x
    change F =ᵐ[d.measure.restrict (range C.chartMap)] G
    rw [← d.local_volume C]
    apply C.open_embedding.measurableEmbedding.ae_map_iff.2
    have hs := MeasurableEmbedding.subtype_coe C.open_domain.measurableSet
    -- Pull back to the subtype using the restriction of the ambient a.e. equality.
    exact (hs.ae_map_iff.1 (by
      rw [map_comap_subtype_coe C.open_domain.measurableSet]
      exact ae_restrict_of_ae h)).mono (fun p hp => by
        simpa only [Function.comp_apply, projection_on_upper H p.val (C.upper_domain p.property)]
          using hp)
  rw [← Measure.restrict_univ (μ := d.measure)]
  exact ae_restrict_of_ae_restrict_of_subset hidx
    ((ae_restrict_iUnion_iff (U ∘ idx) _).2 fun n => he (idx n))

theorem glue_models : glueModelsStatement := by
  intro ν π H hg d r₀ hr model hs hper ht
  have ha (g : Group) := model_eq_raw hg d hr g (model g)
    (hs g).continuousOn (hper g) (ht g)
  have he : r₀ ∘ projection H =ᵐ[hyperbolicVolume] model 1 := by
    filter_upwards [ha 1, hyperbolicVolume_ac.ae_le (ae_restrict_mem isOpen_upper.measurableSet)]
      with p hp hu
    simpa [translatedProjection, integralAction_one hu] using hp
  have hcompare (g : Group) :
      model 1 ∘ integralAction g =ᵐ[hyperbolicVolume] model g := by
    filter_upwards [(upperAction_preserving g).quasiMeasurePreserving.ae_eq_comp he, ha g,
      hyperbolicVolume_ac.ae_le (ae_restrict_mem isOpen_upper.measurableSet)] with p h₁ h₂ hp
    dsimp only [Function.comp_apply, translatedProjection] at h₁ h₂ ⊢
    rw [upperAction_on _ hp] at h₁
    exact h₁.symm.trans h₂
  have htranslate (g : Group) : EqOn (model 1 ∘ integralAction g) (model g) upper :=
    Measure.eqOn_open_of_ae_eq (upperVolume_ac.ae_le (hcompare g)) isOpen_upper
      ((hs 1).continuousOn.comp (continuousOn_integralAction g) (integralAction_upper g))
      (hs g).continuousOn
  have hinv (γ : Group) (hγ : γ ∈ H) : EqOn (model 1 ∘ integralAction γ) (model 1) upper := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure Coordinates)) _ isOpen_upper
      ((hs 1).continuousOn.comp (continuousOn_integralAction γ) (integralAction_upper γ))
      (hs 1).continuousOn
    apply upperVolume_ac.ae_le
    filter_upwards [(upperAction_preserving γ).quasiMeasurePreserving.ae_eq_comp he, he,
      hyperbolicVolume_ac.ae_le (ae_restrict_mem isOpen_upper.measurableSet)] with p h₁ h₂ hp
    have h₃ := projection_invariant (⟨γ,hγ⟩ : H) hp
    dsimp only [Function.comp_apply] at h₁ h₂ ⊢
    rw [upperAction_on _ hp, h₃] at h₁
    exact h₁.symm.trans h₂
  let r : OrbitSpace H → ℂ := Quot.lift (fun p : Upper => model 1 p.val) (by
    rintro p q ⟨γ,hγ,hq⟩
    rw [← hq]
    exact (hinv γ hγ p.property).symm)
  have hre : r ∘ projection H =ᵐ[hyperbolicVolume] r₀ ∘ projection H := by
    filter_upwards [he, hyperbolicVolume_ac.ae_le (ae_restrict_mem isOpen_upper.measurableSet)]
      with p hp hu
    simpa [projection_on_upper H p hu, r] using hp.symm
  have hrq := quotient_eq_of_lifts hg.2.2.1 d hre
  refine ⟨fun γ hγ p hp => hinv γ hγ hp, fun g p hp => htranslate g hp, r, hrq, fun _ => rfl, ?_⟩
  intro χ hχ
  refine ⟨(hr χ hχ).1, fun F hF => ?_⟩
  obtain ⟨R, hR, hrep⟩ := (hr χ hχ).2 F hF
  exact ⟨R, hR, hrep.trans (hrq.symm.mono fun x hx => by simp only [Pi.mul_apply, hx])⟩

end
end LocalUniformity.Eisenstein.ZTranslatedFourierRecovery
