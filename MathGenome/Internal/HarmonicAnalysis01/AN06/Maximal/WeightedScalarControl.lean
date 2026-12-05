import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeCovering
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.WithDensity

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace AN06.Maximal

open AN06.Geometry

private abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private theorem cubeSet_volume_ne_zero (Q : Cube d) : volume (cubeSet Q) ≠ 0 := by
  rw [volume_cubeSet]
  exact ENNReal.pow_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr Q.2.property)) d

private theorem cubeSet_volume_ne_top (Q : Cube d) : volume (cubeSet Q) ≠ ∞ := by
  rw [volume_cubeSet]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem cubeSet_subset_triple (Q : Cube d) :
    cubeSet Q ⊆ cubeSet (cubeDilate 3 (by norm_num) Q) := by
  intro x hx i
  change |x i - Q.1 i| ≤ 3 * (Q.2 : ℝ) / 2
  have h := hx i
  linarith [Q.2.property]

/-- Discarding values at most t leaves more than t times the cube volume
whenever the original average exceeds 2t. -/
private theorem mul_volume_le_high_integral {f : Point d → ℂ}
    (hf : AEMeasurable (fun x => ‖f x‖) volume) {t : ℝ} (Q : Cube d)
    (hQ : ENNReal.ofReal t * 2 < absAverage f Q) :
    ENNReal.ofReal t * volume (cubeSet Q) ≤
      ∫⁻ x in cubeSet Q ∩ {x | t < ‖f x‖}, ‖f x‖ₑ := by
  let V := volume (cubeSet Q)
  let H := {x : Point d | t < ‖f x‖}
  let μ := (volume : Measure (Point d)).restrict (cubeSet Q)
  have hH : NullMeasurableSet H μ := nullMeasurableSet_lt aemeasurable_const hf.restrict
  have hlarge : (ENNReal.ofReal t * 2) * V < ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (cubeSet_volume_ne_zero Q))
      (Or.inl (cubeSet_volume_ne_top Q))).mp hQ
  rw [← lintegral_add_compl₀ (fun x => ‖f x‖ₑ) hH] at hlarge
  have hsmall : (∫⁻ x in Hᶜ, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal t * V := by
    calc
      _ ≤ ∫⁻ _ in Hᶜ, ENNReal.ofReal t ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem₀ hH.compl] with x hx
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt hx)
      _ ≤ ENNReal.ofReal t * V := by
        rw [setLIntegral_const]
        gcongr
        simpa [μ, V] using μ.mono (subset_univ Hᶜ)
  have hhigh : ENNReal.ofReal t * V ≤ ∫⁻ x in H, ‖f x‖ₑ ∂μ := by
    by_contra! h
    have hle := add_le_add h.le hsmall
    have heq : (ENNReal.ofReal t * 2) * V =
        ENNReal.ofReal t * V + ENNReal.ofReal t * V := by rw [mul_comm _ (2 : ℝ≥0∞), two_mul,
          add_mul]
    exact (not_lt_of_ge (heq ▸ hle)) hlarge
  rw [Measure.restrict_restrict₀ hH, inter_comm] at hhigh
  exact hhigh

private theorem cube_weight_le_high_integral {f : Point d → ℂ}
    (hf : AEMeasurable (fun x => ‖f x‖) volume) {t : ℝ}
    {w : Point d → ℝ} (hwn : ∀ᵐ x ∂(volume : Measure (Point d)), 0 ≤ w x)
    (Q : Cube d) (hQ : ENNReal.ofReal t * 2 < absAverage f Q) :
    ENNReal.ofReal t * (volume.withDensity fun x => ENNReal.ofReal (w x))
        (cubeSet (cubeDilate 3 (by norm_num) Q)) ≤
      (ENNReal.ofReal 3) ^ d *
        ∫⁻ x in cubeSet Q ∩ {x | t < ‖f x‖}, ‖f x‖ₑ * cubeMaximal (fun y => (w y : ℂ)) x := by
  let T := cubeDilate 3 (by norm_num) Q
  let W := (volume.withDensity fun x => ENNReal.ofReal (w x)) (cubeSet T)
  let D := (ENNReal.ofReal 3) ^ d
  let H := cubeSet Q ∩ {x | t < ‖f x‖}
  have hmass : W = ∫⁻ x in cubeSet T, ‖(w x : ℂ)‖ₑ := by
    dsimp only [W]
    rw [withDensity_apply _ (measurableSet_cubeSet T)]
    apply lintegral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hwn] with x hx
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx]
  have hvolume : volume (cubeSet T) = D * volume (cubeSet Q) := volume_cubeDilate _ _ _
  have hmax : ∀ x ∈ cubeSet Q, W / volume (cubeSet T) ≤
      cubeMaximal (fun y => (w y : ℂ)) x := by
    intro x hx
    rw [hmass]
    exact le_iSup₂ (f := fun R _ => absAverage (fun y => (w y : ℂ)) R)
      T (cubeSet_subset_triple Q hx)
  have hH : NullMeasurableSet H (volume : Measure (Point d)) :=
    (measurableSet_cubeSet Q).nullMeasurableSet.inter
      (nullMeasurableSet_lt aemeasurable_const hf)
  calc
    ENNReal.ofReal t * W =
        D * ((ENNReal.ofReal t * volume (cubeSet Q)) * (W / volume (cubeSet T))) := by
      rw [← mul_assoc D, mul_left_comm D, mul_assoc, ← hvolume, mul_comm (volume (cubeSet T))]
      rw [ENNReal.div_mul_cancel (cubeSet_volume_ne_zero T) (cubeSet_volume_ne_top T)]
    _ ≤ D * ((∫⁻ x in H, ‖f x‖ₑ) * (W / volume (cubeSet T))) :=
      by gcongr; exact mul_volume_le_high_integral hf Q hQ
    _ ≤ _ := by
      have hfm : AEMeasurable (fun x => ‖f x‖ₑ) volume := by
        simpa only [ofReal_norm] using hf.ennreal_ofReal
      gcongr
      rw [← lintegral_mul_const'' _ hfm.restrict]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ hH] with x hx
      gcongr
      exact hmax x hx.1

private theorem weighted_superlevel {f : Point d → ℂ} (hf : LocallyIntegrable f volume)
    {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (hwn : ∀ᵐ x ∂(volume : Measure (Point d)), 0 ≤ w x) (t : ℝ) :
    ENNReal.ofReal t *
        (volume.withDensity fun x => ENNReal.ofReal (w x))
          {x | ENNReal.ofReal t * 2 < cubeMaximal f x} ≤
      (ENNReal.ofReal 3) ^ d *
        ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ * cubeMaximal (fun y => (w y : ℂ)) x := by
  classical
  let ν := (volume : Measure (Point d)).withDensity fun x => ENNReal.ofReal (w x)
  let E := {x | ENNReal.ofReal t * 2 < cubeMaximal f x}
  let H := {x : Point d | t < ‖f x‖}
  let g := fun x : Point d => ‖f x‖ₑ * cubeMaximal (fun y => (w y : ℂ)) x
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [withDensity_apply _ hK.measurableSet]
    exact (hw.integrableOn_isCompact hK).lintegral_lt_top⟩
  change ENNReal.ofReal t * ν E ≤ (ENNReal.ofReal 3) ^ d * ∫⁻ x in H, g x
  rw [(isOpen_cubeMaximal_superlevel hf _).measure_eq_iSup_isCompact ν]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun K => iSup_le fun hKE => iSup_le fun hK => ?_
  obtain ⟨s, hs, hcover⟩ := exists_finite_cube_cover_of_compact hf _ hK hKE
  obtain ⟨u, hus, hdisj, htriple⟩ := exists_disjoint_cube_triple_cover id s
  let T := fun Q : Cube d => cubeSet (cubeDilate 3 (by norm_num) Q)
  have hcover' : K ⊆ ⋃ Q ∈ u, T Q := by
    intro x hx
    obtain ⟨Q, hQs, hQx⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨R, hRu, hQR⟩ := htriple Q hQs
    exact mem_iUnion₂.mpr ⟨R, hRu, hQR (fun i => (hQx i).le)⟩
  calc
    _ ≤ ENNReal.ofReal t * ∑ Q ∈ u, ν (T Q) :=
      by gcongr; exact (measure_mono hcover').trans (measure_biUnion_finset_le u T)
    _ = ∑ Q ∈ u, ENNReal.ofReal t * ν (T Q) := Finset.mul_sum _ _ _
    _ ≤ ∑ Q ∈ u, (ENNReal.ofReal 3) ^ d * ∫⁻ x in cubeSet Q ∩ H, g x :=
      Finset.sum_le_sum fun Q hQ => cube_weight_le_high_integral
        hf.aestronglyMeasurable.norm.aemeasurable hwn Q (hs Q (hus hQ))
    _ = (ENNReal.ofReal 3) ^ d * ∫⁻ x in ⋃ Q ∈ u, cubeSet Q, g x ∂volume.restrict H := by
      rw [lintegral_biUnion_finset (μ := (volume : Measure (Point d)).restrict H)
        (t := cubeSet) hdisj (fun Q _ => measurableSet_cubeSet Q) g, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      rw [Measure.restrict_restrict (measurableSet_cubeSet Q)]
    _ ≤ _ := by
      gcongr 1
      exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- The upper bound in the power layer-cake formula for an extended-valued function.
Truncating the input allows the real-valued Mathlib formula to be used even at infinite values. -/
private theorem lintegral_rpow_le_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → ℝ≥0∞} (hF : Measurable F) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, F x ^ p ∂μ) ≤
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        μ {x | ENNReal.ofReal t < F x} * ENNReal.ofReal (t ^ (p - 1)) := by
  let Fₙ := fun (n : ℕ) (x : α) => min (F x) (n : ℝ≥0∞)
  have hfin (n : ℕ) (x : α) : Fₙ n x ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_ne_top n).lt_top)
  have hFm (n : ℕ) : Measurable (Fₙ n) := hF.min measurable_const
  have hsup (x : α) : (⨆ n : ℕ, Fₙ n x) = F x := by
    change (⨆ n : ℕ, F x ⊓ (n : ℝ≥0∞)) = F x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hpow (x : α) : F x ^ p = ⨆ n : ℕ, Fₙ n x ^ p := by
    have h := (ENNReal.orderIsoRpow p hp).map_iSup (fun n => Fₙ n x)
    rw [hsup x] at h
    exact h
  simp_rw [hpow]
  rw [lintegral_iSup (fun n => (hFm n).pow_const p)]
  · apply iSup_le
    intro n
    have hreal (x : α) : ENNReal.ofReal ((Fₙ n x).toReal ^ p) = Fₙ n x ^ p := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
        ENNReal.ofReal_toReal (hfin n x)]
    simp_rw [← hreal]
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (ae_of_all μ fun _ => ENNReal.toReal_nonneg) (hFm n).ennreal_toReal.aemeasurable hp]
    gcongr 1
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    gcongr 1
    apply measure_mono
    intro x hx
    exact ((ENNReal.ofReal_lt_iff_lt_toReal ht.le (hfin n x)).2 hx).trans_le (min_le_left _ _)
  · intro n m hnm x
    exact ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hnm)) hp.le

/-- The scalar weighted inequality for the uncentered maximal operator over axis-parallel cubes. -/
theorem weightedScalarControl (d : ℕ) (_hd : 1 ≤ d) (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (w : EuclideanSpace ℝ (Fin d) → ℝ),
        LocallyIntegrable f volume → LocallyIntegrable w volume →
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ w x) →
        (∫⁻ x, cubeMaximal f x ^ r * ENNReal.ofReal (w x)) ≤
          ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ r * cubeMaximal (fun y => (w y : ℂ)) x := by
  have h₁ : 0 < r - 1 := sub_pos.mpr hr
  have hr₀ : 0 < r := zero_lt_one.trans hr
  refine ⟨(2 : ℝ) ^ r * r * (3 : ℝ) ^ d / (r - 1), by positivity, ?_⟩
  intro f w hf hw hwn
  let ν := (volume : Measure (Point d)).withDensity fun x => ENNReal.ofReal (w x)
  let halvedMaximal := fun x => cubeMaximal f x / (2 : ℝ≥0∞)
  let g := fun x : Point d => ‖f x‖ₑ * cubeMaximal (fun y => (w y : ℂ)) x
  let η := (volume : Measure (Point d)).withDensity g
  let D := (ENNReal.ofReal 3) ^ d
  let maximalTail := fun t : ℝ => ν {x | ENNReal.ofReal t < halvedMaximal x}
  let inputTail := fun t : ℝ => η {x | t < ‖f x‖}
  let kernel := fun t : ℝ => ENNReal.ofReal (t ^ (r - 1 - 1))
  have hHalved : Measurable halvedMaximal := (measurable_cubeMaximal hf).div_const _
  have hwc : LocallyIntegrable (fun x => (w x : ℂ)) volume :=
    hw.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (ae_of_all _ fun x => (Complex.norm_real (w x)).le)
  have hfm := hf.aestronglyMeasurable.aemeasurable
  have hg : AEMeasurable g volume := hfm.enorm.mul (measurable_cubeMaximal hwc).aemeasurable
  have hweak (t : ℝ) : ENNReal.ofReal t * maximalTail t ≤ D * inputTail t := by
    have hP : {x | ENNReal.ofReal t < halvedMaximal x} =
        {x | ENNReal.ofReal t * 2 < cubeMaximal f x} := by
      ext x
      exact ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)
    dsimp only [maximalTail, inputTail]
    rw [hP, withDensity_apply' g]
    exact weighted_superlevel hf hw hwn t
  have hInputTail : Measurable inputTail :=
    (show Antitone inputTail from fun _ _ h => measure_mono fun _ hx => h.trans_lt hx).measurable
  have hKernel : Measurable kernel := (measurable_id.pow_const _).ennreal_ofReal
  -- The factor t in the distribution estimate changes the kernel from t^(r-1) to t^(r-2).
  have htail :
      (∫⁻ t in Ioi (0 : ℝ), maximalTail t * ENNReal.ofReal (t ^ (r - 1))) ≤
        D * ∫⁻ t in Ioi (0 : ℝ), inputTail t * kernel t := by
    have hWeightedTail : Measurable (fun t => inputTail t * kernel t) := hInputTail.mul hKernel
    rw [← lintegral_const_mul D hWeightedTail]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    have hpow : ENNReal.ofReal (t ^ (r - 1)) = ENNReal.ofReal t * kernel t := by
      dsimp only [kernel]
      rw [← ENNReal.ofReal_mul ht₀.le]
      congr 1
      calc
        t ^ (r - 1) = t ^ (1 + (r - 1 - 1)) :=
          congrArg (fun a : ℝ => t ^ a) (by ring)
        _ = t * t ^ (r - 1 - 1) := by rw [Real.rpow_add ht₀, Real.rpow_one]
    calc
      _ = (ENNReal.ofReal t * maximalTail t) * kernel t := by rw [hpow]; ac_rfl
      _ ≤ (D * inputTail t) * kernel t := by gcongr 1; exact hweak t
      _ = _ := mul_assoc _ _ _
  have hleft :
      (∫⁻ x, cubeMaximal f x ^ r * ENNReal.ofReal (w x)) =
        ENNReal.ofReal ((2 : ℝ) ^ r) * ∫⁻ x, halvedMaximal x ^ r ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      ((hHalved.pow_const r).aemeasurable (μ := volume)),
      ← lintegral_const_mul'' _ ((hw.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mul
        (hHalved.pow_const r).aemeasurable)]
    apply lintegral_congr
    intro x
    have hAx : (2 : ℝ≥0∞) * halvedMaximal x = cubeMaximal f x :=
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    nth_rw 1 [← hAx]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg zero_le_two hr₀.le]
    simp only [ENNReal.ofReal_ofNat, Pi.mul_apply]
    ac_rfl
  have hnorm : AEMeasurable (fun x => ‖f x‖) η :=
    hfm.norm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hright :
      (∫⁻ x, ‖f x‖ₑ ^ r * cubeMaximal (fun y => (w y : ℂ)) x) =
        ENNReal.ofReal (r - 1) * ∫⁻ t in Ioi (0 : ℝ), inputTail t * kernel t := by
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul η
      (ae_of_all η fun x => norm_nonneg (f x)) hnorm h₁]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hg
      (hfm.norm.pow_const (r - 1)).ennreal_ofReal]
    apply lintegral_congr
    intro x
    change ‖f x‖ₑ ^ r * cubeMaximal (fun y => (w y : ℂ)) x =
      (‖f x‖ₑ * cubeMaximal (fun y => (w y : ℂ)) x) * ENNReal.ofReal (‖f x‖ ^ (r - 1))
    have hpow : ‖f x‖ₑ ^ r = ‖f x‖ₑ * ‖f x‖ₑ ^ (r - 1) := by
      calc
        ‖f x‖ₑ ^ r = ‖f x‖ₑ ^ (1 + (r - 1)) :=
          congrArg (fun a : ℝ => ‖f x‖ₑ ^ a) (by ring)
        _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one h₁.le, ENNReal.rpow_one]
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h₁.le, ofReal_norm, hpow]
    ac_rfl
  rw [hleft, hright]
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) *
        (ENNReal.ofReal r * (∫⁻ t in Ioi (0 : ℝ), maximalTail t * ENNReal.ofReal (t ^ (r - 1)))) := by
      gcongr 1
      exact lintegral_rpow_le_tail ν hHalved hr₀
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) *
        (ENNReal.ofReal r * (D * ∫⁻ t in Ioi (0 : ℝ), inputTail t * kernel t)) := by
      gcongr 2
    _ = _ := by
      have hC :
          ENNReal.ofReal ((2 : ℝ) ^ r * r * (3 : ℝ) ^ d / (r - 1)) *
            ENNReal.ofReal (r - 1) = ENNReal.ofReal ((2 : ℝ) ^ r) * ENNReal.ofReal r * D := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ h₁.ne',
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ r * r),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ r), ENNReal.ofReal_pow (by norm_num)]
      rw [← mul_assoc (ENNReal.ofReal (_ / _)), hC]
      ac_rfl

end AN06.Maximal
