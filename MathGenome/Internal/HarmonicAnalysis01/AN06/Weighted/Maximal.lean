import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalNecessity
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.OpenProperty
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

open Filter MeasureTheory Set
open scoped ENNReal

namespace AN06.Weighted

open AN06.Geometry

variable {d : ℕ} {p q : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℂ}

private theorem eLpNorm_rpow_eq_moment {X F : Type*} [MeasurableSpace X]
    [ENorm F] [TopologicalSpace F] {μ : Measure X} {g : X → F}
    (hg : AEStronglyMeasurable g μ) (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private noncomputable def weakConstant (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ≥0∞ :=
  apCharacteristic p w * ENNReal.ofReal 3 ^ ((d : ℝ) * p) * apCharacteristic p w

private theorem weakConstant_lt_top (hw : IsAp p w) : weakConstant p w < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top hw.2.2
    (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hw.1))
      ENNReal.ofReal_ne_top)) hw.2.2

theorem IsAp.weakCubeMaximalBound (hw : IsAp p w) : WeakCubeMaximalBound p w := by
  have hp : 0 < p := zero_lt_one.trans_le hw.1
  refine ⟨(weakConstant p w) ^ (1 / p), ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (weakConstant_lt_top hw).ne, fun g hg => ?_⟩
  unfold weightedWeakLpNorm weightedLpNorm
  refine iSup_le fun t => iSup_le fun ht => ?_
  have ha : ENNReal.ofReal t ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne'
  have hat : ENNReal.ofReal t ^ p ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne
  apply (ENNReal.rpow_le_rpow_iff hp).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.rpow_one, eLpNorm_rpow_eq_moment hg.aestronglyMeasurable hp]
  change ENNReal.ofReal t ^ p * weightMeasure w {x | ENNReal.ofReal t < cubeMaximal g x} ≤ _
  refine (mul_le_mul_right (hw.cubeMaximal_weak_type hg t ht) _).trans_eq ?_
  change ENNReal.ofReal t ^ p * (weakConstant p w * ENNReal.ofReal t ^ (-p) * _) = _
  rw [ENNReal.rpow_neg]
  calc
    _ = (ENNReal.ofReal t ^ p * (ENNReal.ofReal t ^ p)⁻¹) *
        (weakConstant p w * ∫⁻ x, ‖g x‖ₑ ^ p ∂weightMeasure w) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel ha hat, one_mul]

/-- Weighted weak type, including (p = 1), is equivalent to the (A_p) condition. -/
theorem cubeMaximal_weak_bound_iff (hp : 1 ≤ p) (hw : IsWeight w) :
    WeakCubeMaximalBound p w ↔ IsAp p w :=
  ⟨fun h => h.isAp hp hw, IsAp.weakCubeMaximalBound⟩

private noncomputable def highPart (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  {x | t < ‖f x‖}.indicator f

private theorem highPart_moment (μ : Measure (EuclideanSpace ℝ (Fin d))) {t : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖highPart t f x‖ₑ ^ q ∂μ) = ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator₀ (nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ {x | t < ‖f x‖}
  · simp [highPart, indicator_of_mem hx]
  · simp [highPart, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]

private theorem highPart_memLp {t : ℝ} (ht : 0 < t) (hq : 0 < q) (hqp : q < p)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    MemLp (highPart t f) (ENNReal.ofReal q) (weightMeasure w) := by
  have hp : 0 < p := hq.trans hqp
  have hmeas : AEStronglyMeasurable (highPart t f) (weightMeasure w) :=
    hf.aestronglyMeasurable.indicator₀
      (nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable)
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hmeas).2
  rw [ENNReal.toReal_ofReal hq.le]
  have hmoment : (∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w) < ⊤ := by
    rw [← eLpNorm_rpow_eq_moment hf.aestronglyMeasurable hp]
    exact ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLpNorm_lt_top.ne
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      ‖highPart t f x‖ₑ ^ q ≤ ENNReal.ofReal (t ^ (q - p)) * ‖f x‖ₑ ^ p := by
    by_cases hx : x ∈ {x | t < ‖f x‖}
    · have hx' : t < ‖f x‖ := hx
      have hn : 0 < ‖f x‖ := ht.trans hx'
      rw [highPart, indicator_of_mem hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn (p := q),
        ENNReal.ofReal_rpow_of_pos hn (p := p), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖f x‖ ^ q = ‖f x‖ ^ (q - p) * ‖f x‖ ^ p := by
          rw [← Real.rpow_add hn]
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos ht hx'.le (sub_nonpos.mpr hqp.le))
          (Real.rpow_nonneg hn.le _)
    · simp [highPart, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]
  refine (lintegral_mono hpoint).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmoment

private theorem cubeMaximal_le_highPart_add (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cubeMaximal f x ≤ cubeMaximal (highPart t f) x + ENNReal.ofReal t := by
  have havg (Q : Cube d) :
      absAverage f Q ≤ absAverage (highPart t f) Q + ENNReal.ofReal t := by
    have hv0 : volume (cubeSet Q) ≠ 0 := by
      rw [volume_cubeSet]
      exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.2.property).ne'
    have hvtop : volume (cubeSet Q) ≠ ⊤ := (isCompact_cubeSet Q).measure_lt_top.ne
    have hpoint (y : EuclideanSpace ℝ (Fin d)) :
        ‖f y‖ₑ ≤ ‖highPart t f y‖ₑ + ENNReal.ofReal t := by
      by_cases hy : y ∈ {x | t < ‖f x‖}
      · simp [highPart, indicator_of_mem hy]
      · rw [highPart, indicator_of_notMem hy, enorm_zero, zero_add, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt hy)
    unfold absAverage
    calc
      _ ≤ (∫⁻ y in cubeSet Q, ‖highPart t f y‖ₑ + ENNReal.ofReal t) / volume (cubeSet Q) :=
        ENNReal.div_le_div_right (lintegral_mono hpoint) _
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          Measure.restrict_apply_univ, ENNReal.add_div, ENNReal.mul_div_cancel_right hv0 hvtop]
  apply iSup_le fun Q => iSup_le fun hx => (havg Q).trans ?_
  apply add_le_add_left
  exact le_trans (le_iSup (fun _ : x ∈ cubeSet Q => absAverage (highPart t f) Q) hx)
    (le_iSup (fun R : Cube d => ⨆ (_ : x ∈ cubeSet R), absAverage (highPart t f) R) Q)

private theorem measure_cubeMaximal_gt_twice (hw : IsAp q w) (hqp : q < p)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) {t : ℝ} (ht : 0 < t) :
    weightMeasure w {x | ENNReal.ofReal (2 * t) < cubeMaximal f x} ≤
      weakConstant q w * ENNReal.ofReal t ^ (-q) *
        ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂weightMeasure w := by
  have hq : 0 < q := zero_lt_one.trans_le hw.1
  have hsub :
      {x | ENNReal.ofReal (2 * t) < cubeMaximal f x} ⊆
        {x | ENNReal.ofReal t < cubeMaximal (highPart t f) x} := by
    intro x hx
    change ENNReal.ofReal t < cubeMaximal (highPart t f) x
    by_contra! hx'
    have h := (cubeMaximal_le_highPart_add (f := f) t x).trans (add_le_add_left hx' _)
    rw [← ENNReal.ofReal_add ht.le ht.le, ← two_mul] at h
    exact (not_lt_of_ge h) hx
  refine (measure_mono hsub).trans ?_
  simpa only [weakConstant, ← highPart_moment (weightMeasure w) hq hf.aestronglyMeasurable] using
    hw.cubeMaximal_weak_type (highPart_memLp ht hq hqp hf) t ht


private theorem cubeMaximal_ae_lt_top (hw : IsAp p w)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    ∀ᵐ x ∂weightMeasure w, cubeMaximal f x < ⊤ := by
  have hp : 0 < p := zero_lt_one.trans_le hw.1
  obtain ⟨C, hC, hbound⟩ := hw.weakCubeMaximalBound
  let B := C * weightedLpNorm p w f
  have hB : B < ⊤ := ENNReal.mul_lt_top hC hf.eLpNorm_lt_top
  rw [ae_iff]
  by_contra hne
  let a := (weightMeasure w {x | ¬ cubeMaximal f x < ⊤}) ^ (1 / p)
  have ha : a ≠ 0 := by
    exact fun ha => hne ((ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hp)).mp ha)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hB.ne ha).ne
  have hnp : 0 < (n : ℝ) := by
    have hn0 : (0 : ℝ≥0∞) < n := zero_le.trans_lt hn
    exact ENNReal.ofReal_pos.mp (by simpa only [ENNReal.ofReal_natCast] using hn0)
  have hsub : {x | ¬ cubeMaximal f x < ⊤} ⊆ {x | ENNReal.ofReal n < cubeMaximal f x} := by
    intro x hx
    have htop : cubeMaximal f x = ⊤ := ENNReal.not_lt_top.mp hx
    show ENNReal.ofReal n < cubeMaximal f x
    rw [htop]
    exact ENNReal.ofReal_lt_top
  have hle : ENNReal.ofReal n * a ≤ B := by
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity)) _).trans ?_
    refine le_trans ?_ (hbound f hf)
    unfold weightedWeakLpNorm
    exact le_iSup_of_le (n : ℝ) (le_iSup_of_le hnp le_rfl)
  have : ENNReal.ofReal n ≤ B / a :=
    (ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inr hB.ne)).2 hle
  exact hn.not_ge (by simpa only [ENNReal.ofReal_natCast] using this)

private theorem tail_moment (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hf : AEStronglyMeasurable f μ) (hq : 0 < q) (hqp : q < p) :
    (∫⁻ t in Ioi 0, (∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ) *
      ENNReal.ofReal (t ^ (p - q - 1))) =
      (ENNReal.ofReal (p - q))⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  let ν := μ.withDensity (fun x => ‖f x‖ₑ ^ q)
  have hgap : 0 < p - q := sub_pos.mpr hqp
  have hclass := lintegral_rpow_eq_lintegral_meas_lt_mul ν
    (Eventually.of_forall fun x => norm_nonneg (f x))
    (hf.norm.aemeasurable.mono_ac (withDensity_absolutelyContinuous μ _)) hgap
  have hmoment : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (p - q)) ∂ν) =
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hgap.le, ofReal_norm]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hf.aemeasurable.enorm.pow_const q)
      (hf.aemeasurable.enorm.pow_const (p - q))]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ hq.le hgap.le]
    rw [show q + (p - q) = p by ring]
  simp_rw [← withDensity_apply₀ _ (nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable)]
  change (∫⁻ t in Ioi 0, ν {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p - q - 1))) = _
  rw [← hmoment, hclass, ← mul_assoc, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hgap).ne' ENNReal.ofReal_ne_top, one_mul]

private noncomputable def strongMomentConstant (p q : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal 2 ^ p *
    (ENNReal.ofReal p * (weakConstant q w * (ENNReal.ofReal (p - q))⁻¹))

private theorem cubeMaximal_moment_le (hw : IsAp p w) (hwq : IsAp q w) (hqp : q < p)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    (∫⁻ x, cubeMaximal f x ^ p ∂weightMeasure w) ≤
      strongMomentConstant p q w * ∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w := by
  let μ := weightMeasure w
  let g := fun x => (cubeMaximal f x).toReal / 2
  have hq : 0 < q := zero_lt_one.trans_le hwq.1
  have hp : 0 < p := hq.trans hqp
  have hg : Measurable g :=
    (measurable_cubeMaximal (hw.locallyIntegrable hf)).ennreal_toReal.div_const 2
  have hg0 (x) : 0 ≤ g x := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have hscale : (∫⁻ x, cubeMaximal f x ^ p ∂μ) =
      ENNReal.ofReal 2 ^ p * ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne]
    apply lintegral_congr_ae
    filter_upwards [cubeMaximal_ae_lt_top hw hf] with x hx
    have hscaled : 2 * g x = (cubeMaximal f x).toReal := by
      dsimp [g]
      ring
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p),
      ← Real.mul_rpow (by norm_num) (hg0 x), hscaled,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hx.ne]
  have hlevel {t : ℝ} (ht : 0 < t) :
      μ {x | t < g x} ≤ weakConstant q w * ENNReal.ofReal t ^ (-q) *
        ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ := by
    refine (measure_mono (t := {x | ENNReal.ofReal (2 * t) < cubeMaximal f x}) ?_).trans
      (measure_cubeMaximal_gt_twice hwq hqp hf ht)
    intro x hx
    have hx' : t < (cubeMaximal f x).toReal / 2 := hx
    have hlt : 2 * t < (cubeMaximal f x).toReal := by
      linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hx']
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hlt |>.trans_le
      ENNReal.ofReal_toReal_le
  have hkernel {t : ℝ} (ht : 0 < t) :
      ENNReal.ofReal t ^ (-q) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - q - 1)) := by
    rw [ENNReal.ofReal_rpow_of_pos ht (p := -q), ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← Real.rpow_add ht]
    congr 2
    ring
  have htail_le :
      (∫⁻ t in Ioi 0, μ {x | t < g x} * ENNReal.ofReal (t ^ (p - 1))) ≤
        weakConstant q w *
          ∫⁻ t in Ioi 0, (∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ) *
            ENNReal.ofReal (t ^ (p - q - 1)) := by
    rw [← lintegral_const_mul' _ _ (weakConstant_lt_top hwq).ne]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    calc
      _ ≤ (weakConstant q w * ENNReal.ofReal t ^ (-q) *
          (∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ)) * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_left (hlevel ht) _
      _ = _ := by
        rw [← hkernel ht]
        ac_rfl
  rw [hscale, lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hg0)
    hg.aemeasurable hp]
  refine (mul_le_mul_right (mul_le_mul_right htail_le _) _).trans_eq ?_
  rw [tail_moment μ hf.aestronglyMeasurable hq hqp, strongMomentConstant]
  ac_rfl

theorem IsAp.strongCubeMaximalBound (hp : 1 < p) (hw : IsAp p w) :
    StrongCubeMaximalBound p w := by
  obtain ⟨q, _, hqp, hwq⟩ := hw.open_property hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC : strongMomentConstant p q w < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (weakConstant_lt_top hwq)
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hqp)))))
  refine ⟨strongMomentConstant p q w ^ (1 / p),
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hC.ne, fun g hg => ?_⟩
  have hm := (measurable_cubeMaximal (hw.locallyIntegrable hg)).aestronglyMeasurable
    (μ := weightMeasure w)
  unfold weightedLpNorm
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, eLpNorm_rpow_eq_moment hm hp0,
    eLpNorm_rpow_eq_moment hg.aestronglyMeasurable hp0]
  exact cubeMaximal_moment_le hw hwq hqp hg

/-- For (p>1), the strong (L^p(w)) bound is equivalent to the (A_p) condition. -/
theorem cubeMaximal_strong_bound_iff (hp : 1 < p) (hw : IsWeight w) :
    StrongCubeMaximalBound p w ↔ IsAp p w :=
  ⟨fun h => h.isAp hp.le hw, IsAp.strongCubeMaximalBound hp⟩

/-- The maximal function of a weighted (L^p) input belongs to weighted (L^p)
when (p>1) and the weight is in (A_p). -/
theorem IsAp.memLp_cubeMaximal (hp : 1 < p) (hw : IsAp p w)
    (hf : MemLp f (ENNReal.ofReal p) (weightMeasure w)) :
    MemLp (cubeMaximal f) (ENNReal.ofReal p) (weightMeasure w) := by
  obtain ⟨C, hC, hbound⟩ := hw.strongCubeMaximalBound hp
  exact (hbound f hf).trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)

end AN06.Weighted
