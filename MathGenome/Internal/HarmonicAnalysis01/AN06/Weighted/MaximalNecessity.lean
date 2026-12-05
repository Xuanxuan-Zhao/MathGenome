import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Weighted

open AN06.Geometry

variable {d : ℕ} {p : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Weighted weak type for the uncentered cube maximal operator. -/
def WeakCubeMaximalBound (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
    MemLp f (ENNReal.ofReal p) (weightMeasure w) →
    weightedWeakLpNorm p w (cubeMaximal f) ≤ C * weightedLpNorm p w f

/-- Weighted strong type for the uncentered cube maximal operator. -/
def StrongCubeMaximalBound (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
    MemLp f (ENNReal.ofReal p) (weightMeasure w) →
    weightedLpNorm p w (cubeMaximal f) ≤ C * weightedLpNorm p w f

private theorem rpow_one_div_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (a ^ (1 / p)) ^ p = a := by
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem StrongCubeMaximalBound.weak (hp : 1 ≤ p) (h : StrongCubeMaximalBound p w) :
    WeakCubeMaximalBound p w := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun f hf => ?_⟩
  apply le_trans _ (hbound f hf)
  unfold weightedWeakLpNorm weightedLpNorm
  refine iSup_le fun t => iSup_le fun _ => ?_
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, rpow_one_div_rpow _ hp0]
  grw [show weightMeasure w {x | ENNReal.ofReal t < ‖cubeMaximal f x‖ₑ} ≤
      weightMeasure w {x | ENNReal.ofReal t ≤ ‖cubeMaximal f x‖ₑ} from
    measure_mono fun x hx => show ENNReal.ofReal t ≤ ‖cubeMaximal f x‖ₑ from le_of_lt hx]
  simpa only [ENNReal.toReal_ofReal hp0.le] using
    mul_meas_ge_le_pow_eLpNorm' (f := cubeMaximal f) (weightMeasure w)
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal t)

private theorem cubeVolume_ne_zero (Q : Cube d) : volume (cubeSet Q) ≠ 0 := by
  rw [volume_cubeSet]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.2.property).ne'

private theorem cubeVolume_ne_top (Q : Cube d) : volume (cubeSet Q) ≠ ⊤ :=
  (isCompact_cubeSet Q).measure_lt_top.ne

private theorem weightMeasure_cube_lt_top (hw : IsWeight w) (Q : Cube d) :
    weightMeasure w (cubeSet Q) < ⊤ := by
  rw [weightMeasure_apply]
  exact (lintegral_ofReal_le_lintegral_enorm w).trans_lt
    (hw.2.1.integrableOn_isCompact (isCompact_cubeSet Q)).2

private theorem avg_le_maximal (f : EuclideanSpace ℝ (Fin d) → ℂ) (Q : Cube d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cubeSet Q) :
    absAverage f Q ≤ cubeMaximal f x :=
  (le_iSup (fun _ : x ∈ cubeSet Q => absAverage f Q) hx).trans
    (le_iSup (fun R : Cube d => ⨆ (_ : x ∈ cubeSet R), absAverage f R) Q)

private theorem cube_average_test (hp : 0 < p) {C : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w))
    (hbound : weightedWeakLpNorm p w (cubeMaximal f) ≤ C * weightedLpNorm p w f)
    (Q : Cube d) (havg : absAverage f Q ≠ ⊤) :
    weightMeasure w (cubeSet Q) * absAverage f Q ^ p ≤
      (2 * C) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w := by
  by_cases hzero : absAverage f Q = 0
  · simp [hzero, ENNReal.zero_rpow_of_pos hp]
  let t := (absAverage f Q).toReal / 2
  have havg_pos : 0 < (absAverage f Q).toReal := ENNReal.toReal_pos hzero havg
  have ht : 0 < t := half_pos havg_pos
  have ht_lt : ENNReal.ofReal t < absAverage f Q := by
    calc
      ENNReal.ofReal t < ENNReal.ofReal (absAverage f Q).toReal :=
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le |>.2 (half_lt_self havg_pos)
      _ = absAverage f Q := ENNReal.ofReal_toReal havg
  have htwo : 2 * ENNReal.ofReal t = absAverage f Q := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      show (2 : ℝ) * t = (absAverage f Q).toReal by dsimp [t]; ring,
      ENNReal.ofReal_toReal havg]
  let S := {x | ENNReal.ofReal t < ‖cubeMaximal f x‖ₑ}
  have hsub : cubeSet Q ⊆ S := fun x hx => by
    simpa only [S, mem_ofPred_eq, enorm_eq_self] using ht_lt.trans_le (avg_le_maximal f Q hx)
  have hlevel :
      ENNReal.ofReal t * weightMeasure w (cubeSet Q) ^ (1 / p) ≤
        C * weightedLpNorm p w f := calc
    _ ≤ ENNReal.ofReal t * weightMeasure w S ^ (1 / p) :=
      by gcongr
    _ ≤ weightedWeakLpNorm p w (cubeMaximal f) := by
      unfold weightedWeakLpNorm
      exact (le_iSup (fun _ : 0 < t => ENNReal.ofReal t * weightMeasure w S ^ (1 / p)) ht).trans
        (le_iSup (fun r : ℝ => ⨆ (_ : 0 < r), ENNReal.ofReal r *
          weightMeasure w {x | ENNReal.ofReal r < ‖cubeMaximal f x‖ₑ} ^ (1 / p)) t)
    _ ≤ _ := hbound
  have hscaled : 2 * (ENNReal.ofReal t * weightMeasure w (cubeSet Q) ^ (1 / p)) ≤
      2 * (C * weightedLpNorm p w f) := by gcongr
  rw [← mul_assoc, htwo, ← mul_assoc] at hscaled
  have hpowered := ENNReal.rpow_le_rpow hscaled hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, rpow_one_div_rpow _ hp,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le] at hpowered
  unfold weightedLpNorm at hpowered
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, rpow_one_div_rpow _ hp,
    mul_comm (absAverage f Q ^ p)] at hpowered
  exact hpowered

private theorem weak_test_indicator (hw : IsWeight w) {C : ℝ≥0∞}
    (hbound : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      MemLp f (ENNReal.ofReal 1) (weightMeasure w) →
      weightedWeakLpNorm 1 w (cubeMaximal f) ≤ C * weightedLpNorm 1 w f)
    (Q : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (hEQ : E ⊆ cubeSet Q) :
    weightAverage w Q * volume E ≤ 2 * C * weightMeasure w E := by
  let f := E.indicator (fun _ => (1 : ℂ))
  have hf : MemLp f (ENNReal.ofReal 1) (weightMeasure w) :=
    memLp_indicator_const _ hE.nullMeasurableSet _
      (Or.inr ((measure_mono hEQ).trans_lt (weightMeasure_cube_lt_top hw Q)).ne)
  have hnorm : (fun x => ‖f x‖ₑ) = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ E <;> simp [f, hx]
  have havg : absAverage f Q = volume E / volume (cubeSet Q) := by
    unfold absAverage
    rw [hnorm, lintegral_indicator_fun_one hE, Measure.restrict_apply hE, inter_eq_left.mpr hEQ]
  have havg_fin : absAverage f Q ≠ ⊤ := by
    rw [havg]
    exact (ENNReal.div_lt_top ((measure_mono hEQ).trans_lt
      (lt_top_iff_ne_top.mpr (cubeVolume_ne_top Q))).ne (cubeVolume_ne_zero Q)).ne
  have htest := cube_average_test (p := 1) (by norm_num) hf (hbound f hf) Q havg_fin
  simp only [ENNReal.rpow_one, hnorm, lintegral_indicator_fun_one hE, havg] at htest
  calc
    weightAverage w Q * volume E =
        weightMeasure w (cubeSet Q) * (volume E / volume (cubeSet Q)) := by
      simp only [weightAverage_eq_measure_div, div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := htest

private theorem a1Characteristic_le_of_weak_bound (hw : IsWeight w) {C : ℝ≥0∞}
    (hC0 : C ≠ 0) (hC : C < ⊤)
    (hbound : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      MemLp f (ENNReal.ofReal 1) (weightMeasure w) →
      weightedWeakLpNorm 1 w (cubeMaximal f) ≤ C * weightedLpNorm 1 w f) :
    a1Characteristic w ≤ 2 * C := by
  have hDtop : 2 * C < ⊤ := ENNReal.mul_lt_top (by norm_num) hC
  have hD0 : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
  apply (a1Characteristic_le_iff w hw _ hDtop).2
  intro Q
  have hdensity : ∀ᵐ x ∂volume.restrict (cubeSet Q),
      weightAverage w Q ≤ 2 * C * ENNReal.ofReal (w x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ => weightAverage w Q)
      measurable_const
    intro s hs _
    rw [Measure.restrict_restrict hs, setLIntegral_const, lintegral_const_mul' _ _ hDtop.ne,
      ← weightMeasure_apply]
    exact weak_test_indicator hw hbound Q (hs.inter (measurableSet_cubeSet Q)) inter_subset_right
  rw [mul_comm]
  refine (ENNReal.div_le_iff_le_mul (Or.inl hD0) (Or.inl hDtop.ne)).1 ?_
  let : (ae (volume.restrict (cubeSet Q))).NeBot :=
    ae_restrict_neBot.mpr (cubeVolume_ne_zero Q)
  refine le_essInf_of_ae_le _ (hdensity.mono fun _ hx => ?_)
  exact (ENNReal.div_le_iff_le_mul (Or.inl hD0) (Or.inl hDtop.ne)).2 (by simpa only [mul_comm (ENNReal.ofReal (w _)) (2 * C)] using hx)

private noncomputable def truncatedDual (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (max (dualWeight p w x) 0) (n : ℝ)

private theorem truncatedDual_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncatedDual p w n x :=
  le_min (le_max_right _ _) (Nat.cast_nonneg _)

private theorem aemeasurable_truncatedDual (hw : IsWeight w) (n : ℕ) :
    AEMeasurable (truncatedDual p w n) volume :=
  ((hw.2.1.aestronglyMeasurable.aemeasurable.pow_const (-(1 / (p - 1)))).max
    aemeasurable_const).min aemeasurable_const

private theorem truncatedDual_power_mul_le (hp : 1 < p) {n : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < w x) :
    ENNReal.ofReal (w x) * ENNReal.ofReal (truncatedDual p w n x) ^ p ≤
      ENNReal.ofReal (truncatedDual p w n x) := by
  have hq : 0 < p - 1 := sub_pos.mpr hp
  have hdual_pos : 0 < dualWeight p w x := Real.rpow_pos_of_pos hx _
  have hdual : dualWeight p w x ^ (p - 1) = (w x)⁻¹ := by
    unfold dualWeight
    rw [← Real.rpow_mul hx.le, neg_mul, one_div_mul_cancel hq.ne', Real.rpow_neg_one]
  have hcancel :
      ENNReal.ofReal (w x) * ENNReal.ofReal (dualWeight p w x) ^ (p - 1) = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos hdual_pos, hdual, ← ENNReal.ofReal_mul hx.le,
      mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one]
  have htrunc : truncatedDual p w n x ≤ dualWeight p w x := by
    unfold truncatedDual
    rw [max_eq_left hdual_pos.le]
    exact min_le_left _ _
  have hsplit (a : ℝ≥0∞) : a ^ p = a ^ (p - 1) * a := by
    simpa using ENNReal.rpow_add_of_nonneg (x := a) (p - 1) 1 hq.le zero_le_one
  rw [hsplit, ← mul_assoc]
  calc
    _ ≤ (ENNReal.ofReal (w x) * ENNReal.ofReal (dualWeight p w x) ^ (p - 1)) *
        ENNReal.ofReal (truncatedDual p w n x) := by gcongr
    _ = _ := by rw [hcancel, one_mul]

private theorem weak_test_truncatedDual (hp : 1 < p) (hw : IsWeight w) {C : ℝ≥0∞}
    (hbound : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      MemLp f (ENNReal.ofReal p) (weightMeasure w) →
      weightedWeakLpNorm p w (cubeMaximal f) ≤ C * weightedLpNorm p w f)
    (Q : Cube d) (n : ℕ) :
    weightAverage w Q *
        ((∫⁻ x in cubeSet Q, ENNReal.ofReal (truncatedDual p w n x)) /
          volume (cubeSet Q)) ^ (p - 1) ≤ (2 * C) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < p - 1 := sub_pos.mpr hp
  have hQ := measurableSet_cubeSet Q
  let f := (cubeSet Q).indicator (fun x => (truncatedDual p w n x : ℂ))
  let g := fun x => ENNReal.ofReal (truncatedDual p w n x)
  have hg_bound (x : EuclideanSpace ℝ (Fin d)) : truncatedDual p w n x ≤ (n : ℝ) :=
    min_le_right _ _
  have hf : MemLp f (ENNReal.ofReal p) (weightMeasure w) := by
    have hmeas : AEMeasurable (fun x => (truncatedDual p w n x : ℂ)) volume :=
      Complex.continuous_ofReal.measurable.comp_aemeasurable (aemeasurable_truncatedDual hw n)
    have hm : AEStronglyMeasurable (fun x => (truncatedDual p w n x : ℂ)) (weightMeasure w) :=
      (hmeas.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
    let : IsFiniteMeasure ((weightMeasure w).restrict (cubeSet Q)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using weightMeasure_cube_lt_top hw Q⟩
    rw [memLp_indicator_iff_restrict hQ.nullMeasurableSet]
    exact MemLp.of_bound hm.restrict n <| Filter.Eventually.of_forall fun x => by
      rw [Complex.norm_of_nonneg (truncatedDual_nonneg n x)]
      exact hg_bound x
  have hnorm : (fun x => ‖f x‖ₑ) = (cubeSet Q).indicator g := by
    funext x
    by_cases hx : x ∈ cubeSet Q
    · simp only [f, indicator_of_mem hx, ← ofReal_norm,
        Complex.norm_of_nonneg (truncatedDual_nonneg n x), g]
    · simp [f, hx]
  let I := ∫⁻ x in cubeSet Q, g x
  let V := volume (cubeSet Q)
  let A := I / V
  have hI : I < ⊤ := calc
    I ≤ ∫⁻ _ in cubeSet Q, ENNReal.ofReal (n : ℝ) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hg_bound x)
    _ = ENNReal.ofReal (n : ℝ) * V := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (cubeVolume_ne_top Q).lt_top
  have hA : A < ⊤ := ENNReal.div_lt_top hI.ne (cubeVolume_ne_zero Q)
  have havg : absAverage f Q = A := by
    unfold absAverage
    rw [hnorm]
    change (∫⁻ x in cubeSet Q, (cubeSet Q).indicator g x) / V = I / V
    congr 1
    apply lintegral_congr_ae
    exact (ae_restrict_mem hQ).mono fun _ hx => indicator_of_mem hx _
  have henergy : (∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w) ≤ I := by
    have hwmeas := hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    unfold weightMeasure
    rw [lintegral_withDensity_eq_lintegral_mul₀' hwmeas
      (hf.aestronglyMeasurable.enorm.pow_const p)]
    calc
      _ = ∫⁻ x in cubeSet Q, ENNReal.ofReal (w x) * g x ^ p := by
        rw [← lintegral_indicator hQ]
        apply lintegral_congr
        intro x
        rw [Pi.mul_apply, congrFun hnorm x]
        by_cases hx : x ∈ cubeSet Q <;>
          simp [hx, ENNReal.zero_rpow_of_pos hp0]
      _ ≤ I := lintegral_mono_ae <| (ae_restrict_of_ae hw.2.2).mono fun _ hx =>
        truncatedDual_power_mul_le hp hx
  have htest := cube_average_test hp0 hf (hbound f hf) Q (havg ▸ hA.ne)
  rw [havg] at htest
  have htest' : weightMeasure w (cubeSet Q) * A ^ p ≤ (2 * C) ^ p * I :=
    htest.trans (by gcongr)
  change weightAverage w Q * A ^ (p - 1) ≤ (2 * C) ^ p
  have hV0 : V ≠ 0 := cubeVolume_ne_zero Q
  have hVtop : V ≠ ⊤ := cubeVolume_ne_top Q
  apply (ENNReal.mul_le_mul_iff_left hV0 hVtop).mp
  rw [weightAverage_eq_measure_div, mul_right_comm, ENNReal.div_mul_cancel hV0 hVtop]
  by_cases hA0 : A = 0
  · simp [hA0, ENNReal.zero_rpow_of_pos hq]
  apply (ENNReal.mul_le_mul_iff_left hA0 hA.ne).mp
  have hsplit : A ^ p = A ^ (p - 1) * A := by
    simpa using ENNReal.rpow_add_of_nonneg (x := A) (p - 1) 1 hq.le zero_le_one
  calc
    _ = weightMeasure w (cubeSet Q) * A ^ p := by rw [mul_assoc, ← hsplit]
    _ ≤ (2 * C) ^ p * I := htest'
    _ = _ := by
      have hAV : A * V = I := ENNReal.div_mul_cancel hV0 hVtop
      rw [← hAV]
      ac_rfl

private theorem dual_average_eq_iSup (hw : IsWeight w) (Q : Cube d) :
    weightAverage (dualWeight p w) Q =
      ⨆ n : ℕ, (∫⁻ x in cubeSet Q, ENNReal.ofReal (truncatedDual p w n x)) /
        volume (cubeSet Q) := by
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      (⨆ n : ℕ, ENNReal.ofReal (truncatedDual p w n x)) =
        ENNReal.ofReal (dualWeight p w x) := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases hx : 0 ≤ dualWeight p w x
      · exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans_eq (max_eq_left hx))
      · simp [truncatedDual, max_eq_right (le_of_not_ge hx),
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
    · obtain ⟨n, hn⟩ := exists_nat_ge (max (dualWeight p w x) 0)
      calc
        ENNReal.ofReal (dualWeight p w x) ≤ ENNReal.ofReal (truncatedDual p w n x) := by
          exact ENNReal.ofReal_le_ofReal (le_min (le_max_left _ _) ((le_max_left _ _).trans hn))
        _ ≤ _ := le_iSup (fun n : ℕ => ENNReal.ofReal (truncatedDual p w n x)) n
  have hsup :
      (∫⁻ x in cubeSet Q, ENNReal.ofReal (dualWeight p w x)) =
        ⨆ n : ℕ, ∫⁻ x in cubeSet Q, ENNReal.ofReal (truncatedDual p w n x) := by
    rw [← lintegral_iSup' (fun n => (aemeasurable_truncatedDual (p := p) hw n).ennreal_ofReal.restrict)
      (Filter.Eventually.of_forall fun x i j hij =>
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij)))]
    simp only [hpoint]
  rw [weightAverage, hsup, ENNReal.iSup_div]

theorem WeakCubeMaximalBound.isAp (hp : 1 ≤ p) (hw : IsWeight w)
    (h : WeakCubeMaximalBound p w) : IsAp p w := by
  obtain ⟨C₀, hC₀, hweak⟩ := h
  let C := max C₀ 1
  have hC : C < ⊤ := max_lt hC₀ ENNReal.one_lt_top
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le (le_max_right C₀ 1)).ne'
  have hbound (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
      weightedWeakLpNorm p w (cubeMaximal f) ≤ C * weightedLpNorm p w f :=
    (hweak f hf).trans (by dsimp [C]; gcongr; exact le_max_left _ _)
  refine ⟨hp, hw, ?_⟩
  rcases hp.eq_or_lt with rfl | hp'
  · rw [apCharacteristic, ite_eq_left rfl]
    exact (a1Characteristic_le_of_weak_bound hw hC0 hC hbound).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hC)
  · rw [apCharacteristic, ite_eq_right hp'.ne']
    refine (show (⨆ Q : Cube d, weightAverage w Q *
      weightAverage (dualWeight p w) Q ^ (p - 1)) ≤ (2 * C) ^ p from ?_).trans_lt ?_
    · refine iSup_le fun Q => ?_
      let A := fun n : ℕ => (∫⁻ x in cubeSet Q, ENNReal.ofReal (truncatedDual p w n x)) /
        volume (cubeSet Q)
      have hpow : (⨆ n, A n) ^ (p - 1) = ⨆ n, (A n) ^ (p - 1) :=
        map_iSup (ENNReal.orderIsoRpow (p - 1) (sub_pos.mpr hp')) A
      rw [dual_average_eq_iSup hw]
      change weightAverage w Q * (⨆ n, A n) ^ (p - 1) ≤ (2 * C) ^ p
      rw [hpow, ENNReal.mul_iSup]
      exact iSup_le (weak_test_truncatedDual hp' hw hbound Q)
    · exact ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp)
        (ENNReal.mul_lt_top (by norm_num) hC).ne

theorem StrongCubeMaximalBound.isAp (hp : 1 ≤ p) (hw : IsWeight w)
    (h : StrongCubeMaximalBound p w) : IsAp p w :=
  (h.weak hp).isAp hp hw

end AN06.Weighted
