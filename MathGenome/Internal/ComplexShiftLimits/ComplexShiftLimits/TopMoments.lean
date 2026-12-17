import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open MeasureTheory Set
open scoped ENNReal

namespace ComplexShiftLimits

noncomputable section

abbrev fixedTop := TopMomentsSpec.fixedTop
abbrev fixedTopLaw := TopMomentsSpec.fixedTopLaw
abbrev fixedTopPowerLaw := TopMomentsSpec.fixedTopPowerLaw

open TopMomentsSpec (moment uniformUnit circleHaar)

private theorem measurable_fixedTop (η : Circle) (t : ℝ) :
    Measurable (fixedTop η t) :=
  measurable_const.mul (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))

theorem fixedTopMoment : TopMomentsSpec.fixedTopMomentStatement := by
  intro η t j
  let a : ℂ := Complex.I * (j : ℂ) * (t : ℂ)
  have ha : a.re = 0 := by simp [a, Complex.mul_re, Complex.mul_im]
  have ha1 : a + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [ha, Complex.add_re] at this
  change (∫ z : Circle, (z : ℂ) ^ j ∂(TopMomentsSpec.fixedTopLaw η t : Measure Circle)) =
    (η : ℂ) ^ j / (1 + a)
  have hcont : Continuous (fun z : Circle => (z : ℂ) ^ j) :=
    (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).zpow₀ j
      (fun z : Circle => Or.inl (Circle.coe_ne_zero z))
  rw [TopMomentsSpec.fixedTopLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_fixedTop η t).aemeasurable hcont.aestronglyMeasurable]
  change (∫ x in Ioo (0 : ℝ) 1, (fixedTop η t x : ℂ) ^ j) = _
  have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (TopMomentsSpec.fixedTop η t x : ℂ) ^ j = (η : ℂ) ^ j * (x : ℂ) ^ a := by
    rw [TopMomentsSpec.fixedTop, ← Circle.coe_zpow, mul_zpow, Circle.coe_mul,
      ← Circle.exp_intCast_mul, Circle.coe_exp,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne'),
      ← Complex.ofReal_log hx.1.le]
    push_cast
    congr 2
    dsimp [a]
    ring
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, (η : ℂ) ^ j * (x : ℂ) ^ a :=
      setIntegral_congr_fun measurableSet_Ioo he
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by rw [ha]; norm_num))]
      simp only [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
        Complex.zero_cpow ha1, sub_zero, ← mul_div_assoc, mul_one]
      rw [add_comm a 1]

theorem fixedTopZero : TopMomentsSpec.fixedTopZeroStatement := by
  intro η
  have h : TopMomentsSpec.fixedTop η 0 = fun _ => η := by funext x; simp [TopMomentsSpec.fixedTop]
  rw [TopMomentsSpec.fixedTopLaw, h, ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]

private theorem measurable_logAngle (t : ℝ) :
    Measurable (fun u : ℝ => t * Real.log u) :=
  measurable_const.mul Real.measurable_log

theorem fixedTopAngleDensity : TopMomentsSpec.fixedTopAngleDensityStatement := by
  intro t ht
  let H : Set ℝ := {x | x / t < 0}
  let f : ℝ → ℝ := fun x => Real.exp (x / t)
  let g : ℝ → ℝ := fun u => t * Real.log u
  have hH : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hfg (u : ℝ) (hu : 0 < u) : f (g u) = u := by
    dsimp [f, g]
    rw [mul_div_cancel_left₀ _ ht, Real.exp_log hu]
  have hgf (x : ℝ) : g (f x) = x := by
    dsimp [f, g]
    rw [Real.log_exp, mul_div_cancel₀ _ ht]
  have hmaps (x : ℝ) (hx : x ∈ H) : f x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hx⟩
  have hpre (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : g u ∈ H := by
    change t * Real.log u / t < 0
    rw [mul_div_cancel_left₀ _ ht]
    exact Real.log_neg hu.1 hu.2
  apply Measure.ext
  intro S hS
  change Measure.map g (volume.restrict (Ioo 0 1)) S =
    (volume.restrict H).withDensity (fun x => ENNReal.ofReal (|t|⁻¹ * f x)) S
  rw [Measure.map_apply (measurable_logAngle t) hS,
    Measure.restrict_apply ((measurable_logAngle t) hS), withDensity_apply _ hS,
    Measure.restrict_restrict hS]
  have himage : f '' (S ∩ H) = g ⁻¹' S ∩ Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [mem_preimage, hgf] using hx.1, hmaps x hx.2⟩
    · rintro ⟨hu, hu'⟩
      exact ⟨g u, ⟨hu, hpre u hu'⟩, hfg u hu'.1⟩
  have hd (x : ℝ) : HasDerivAt f (f x / t) x := by
    simpa [f, div_eq_mul_inv] using ((hasDerivAt_id x).div_const t).exp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (hS.inter hH)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ y _ hxy => by
      simpa only [hgf] using congrArg g hxy) (fun _ => 1)
  rw [himage, lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  simpa only [mul_one, div_eq_inv_mul, abs_mul, abs_inv, abs_of_pos (Real.exp_pos _), f] using h

private theorem circleHaar_invariant : (circleHaar : Measure Circle).IsMulLeftInvariant := by
  change (Measure.haarMeasure _).IsMulLeftInvariant
  infer_instance

/-- Lebesgue measure on any interval of length one period wraps to a constant
multiple of the normalized Haar measure. -/
private theorem map_exp_restrict_period (a : ℝ) :
    Measure.map Circle.exp (volume.restrict (Ioc a (a + 2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • (circleHaar : Measure Circle) := by
  let P : ℝ := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  have : Fact (0 < P) := ⟨hP⟩
  let q : ℝ → AddCircle P := (↑)
  let e : AddCircle P → Circle := AddCircle.homeomorphCircle'
  have he : Measurable e := AddCircle.homeomorphCircle'.continuous.measurable
  have hq := AddCircle.measurePreserving_mk P a
  let ν := Measure.map e (volume : Measure (AddCircle P))
  have hν : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hνinv : ν.IsMulLeftInvariant := by
    constructor
    intro z
    obtain ⟨w, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
    have he_mul (x y : AddCircle P) : e (x + y) = e x * e y := Real.Angle.toCircle_add x y
    calc
      _ = Measure.map e (Measure.map (w + ·) (volume : Measure (AddCircle P))) := by
        rw [Measure.map_map (measurable_const_mul _) he, Measure.map_map he (measurable_const_add _)]
        congr 1
        funext x
        exact (he_mul w x).symm
      _ = ν := by rw [map_add_left_eq_self]
  have hνuniv : ν univ = ENNReal.ofReal P := by
    rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, AddCircle.measure_univ]
  have hνeq : ν = ENNReal.ofReal P • (circleHaar : Measure Circle) := by
    change ν = ENNReal.ofReal P • Measure.haarMeasure
      ⟨⟨univ, isCompact_univ⟩, by simp⟩
    exact (Measure.haarMeasure_unique ν _).trans (congrArg (· • Measure.haarMeasure _) hνuniv)
  have hcomp : e ∘ q = Circle.exp := funext AddCircle.homeomorphCircle'_apply_mk
  rw [← hcomp, ← Measure.map_map he hq.measurable, hq.map_eq]
  exact hνeq

private theorem map_exp_volume_ac (a : ℝ) :
    Measure.map Circle.exp volume ≪
      Measure.map Circle.exp (volume.restrict (Ioc a (a + 2 * Real.pi))) := by
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let q : ℝ → AddCircle P := (↑)
  let e : AddCircle P → Circle := AddCircle.homeomorphCircle'
  have he : Measurable e := AddCircle.homeomorphCircle'.continuous.measurable
  have hq : Measurable q := AddCircle.measurable_mk'
  have hcomp : e ∘ q = Circle.exp := funext AddCircle.homeomorphCircle'_apply_mk
  have ha : Measure.map q volume ≪ Measure.map q (volume.restrict (Ioc a (a + P))) :=
    (isAddFundamentalDomain_Ioc' hP a).absolutelyContinuous_map
  simpa only [Measure.map_map he hq, hcomp] using ha.map he

theorem fixedTopEquivHaar : TopMomentsSpec.fixedTopEquivHaarStatement := by
  intro η t ht
  let H : Set ℝ := {x | x / t < 0}
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (|t|⁻¹ * Real.exp (x / t))
  let ρ : Measure ℝ := (volume.restrict H).withDensity f
  let μ : Measure Circle := circleHaar
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  have hP' : ENNReal.ofReal P ≠ 0 := by positivity
  have he := Circle.exp.continuous.measurable
  have hρ₁ : ρ ≪ volume.restrict H := withDensity_absolutelyContinuous _ _
  have hρ₂ : volume.restrict H ≪ ρ := by
    apply withDensity_absolutelyContinuous'
    · exact (show Measurable f by fun_prop).aemeasurable
    · exact Filter.Eventually.of_forall fun x => by
        dsimp [f]
        have : 0 < |t| := abs_pos.mpr ht
        positivity
  have hwrap₁ : Measure.map Circle.exp ρ ≪ μ := by
    have h := ((hρ₁.trans Measure.absolutelyContinuous_restrict).map he).trans (map_exp_volume_ac 0)
    rw [map_exp_restrict_period] at h
    exact h.trans Measure.smul_absolutelyContinuous
  have hwrap₂ : μ ≪ Measure.map Circle.exp ρ := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, Ioc a (a + P) ⊆ H := by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · refine ⟨0, fun x hx => ?_⟩
        exact div_neg_of_pos_of_neg hx.1 hneg
      · refine ⟨-(2 * P), fun x hx => ?_⟩
        exact div_neg_of_neg_of_pos (by linarith [hx.2]) hpos
    have h := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono ha (le_refl (volume : Measure ℝ)))).trans hρ₂
    have h' := h.map he
    change Measure.map Circle.exp (volume.restrict (Ioc a (a + 2 * Real.pi))) ≪ _ at h'
    rw [map_exp_restrict_period] at h'
    exact (Measure.absolutelyContinuous_smul hP').trans h'
  have hrot : Measurable (fun z : Circle => η * z) := measurable_const_mul η
  have hμ : Measure.map (fun z : Circle => η * z) μ = μ := by
    have : μ.IsMulLeftInvariant := circleHaar_invariant
    exact map_mul_left_eq_self μ η
  have htop : (fixedTopLaw η t : Measure Circle) =
      Measure.map (fun z : Circle => η * z) (Measure.map Circle.exp ρ) := by
    change (TopMomentsSpec.fixedTopLaw η t : Measure Circle) = _
    rw [TopMomentsSpec.fixedTopLaw, ProbabilityMeasure.toMeasure_map]
    have hd : Measure.map (fun u : ℝ => t * Real.log u) (uniformUnit : Measure ℝ) = ρ :=
      fixedTopAngleDensity t ht
    rw [← hd, Measure.map_map he (measurable_logAngle t),
      Measure.map_map hrot (he.comp (measurable_logAngle t))]
    rfl
  change ((fixedTopLaw η t : Measure Circle) ≪ μ) ∧ (μ ≪ (fixedTopLaw η t : Measure Circle))
  rw [htop, ← hμ]
  exact ⟨hwrap₁.map hrot, hwrap₂.map hrot⟩

private theorem fixedTopPowerLaw_eq (η : Circle) (t : ℝ) (m : ℕ) :
    fixedTopPowerLaw η t m = fixedTopLaw (η ^ m) ((m : ℝ) * t) := by
  change TopMomentsSpec.fixedTopPowerLaw η t m = TopMomentsSpec.fixedTopLaw (η ^ m) _
  apply Subtype.ext
  have hp : Measurable (fun z : Circle => z ^ m) := measurable_id.pow_const m
  change (((uniformUnit : Measure ℝ).map (fixedTop η t)).map (fun z : Circle => z ^ m)) =
    (uniformUnit : Measure ℝ).map (fixedTop (η ^ m) ((m : ℝ) * t))
  rw [Measure.map_map hp (measurable_fixedTop η t)]
  congr 1
  funext x
  simp only [Function.comp_apply, TopMomentsSpec.fixedTop, mul_pow, ← Circle.exp_natCast_mul,
    mul_assoc]

private theorem one_add_I_mul_ne_zero (s : ℝ) : 1 + Complex.I * (s : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [Complex.add_re, Complex.mul_re] at this

private theorem ratio_im (s : ℝ) :
    (((1 + Complex.I * (s : ℂ)) ^ 2) / (1 + 2 * Complex.I * (s : ℂ))).im =
      2 * s ^ 3 / (1 + 4 * s ^ 2) := by
  simp only [Complex.div_im, Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
  ring_nf

theorem fixedTopPowerMoments : TopMomentsSpec.fixedTopPowerMomentsStatement := by
  intro η t m hm
  dsimp only
  let s : ℝ := (m : ℝ) * t
  let c : ℂ := (η : ℂ) ^ m
  have hc : c ≠ 0 := pow_ne_zero _ η.coe_ne_zero
  have h₁ : moment (fixedTopPowerLaw η t m) 1 = c / (1 + Complex.I * (s : ℂ)) := by
    rw [fixedTopPowerLaw_eq, fixedTopMoment]
    simp [c, s]
  have h₂ : moment (fixedTopPowerLaw η t m) 2 = c ^ 2 / (1 + 2 * Complex.I * (s : ℂ)) := by
    rw [fixedTopPowerLaw_eq, fixedTopMoment]
    simp [c, s, Circle.coe_pow, zpow_ofNat]
    ring_nf
  have hd : 1 + Complex.I * (s : ℂ) ≠ 0 := one_add_I_mul_ne_zero s
  have hd₂ : 1 + 2 * Complex.I * (s : ℂ) ≠ 0 := by
    convert one_add_I_mul_ne_zero (2 * s) using 1
    push_cast
    ring
  refine ⟨h₁, ?_, h₁ ▸ div_ne_zero hc hd, ?_, ?_⟩
  · simpa [c, s, pow_mul, Nat.mul_comm 2 m] using h₂
  · change ‖moment (fixedTopPowerLaw η t m) 1‖ ^ 2 = (1 + s ^ 2)⁻¹
    have hn : ‖c‖ = 1 := by simp [c]
    rw [h₁, norm_div, div_pow, hn, one_pow, one_div, Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  · rw [h₁, h₂, show c ^ 2 / (1 + 2 * Complex.I * (s : ℂ)) /
        (c / (1 + Complex.I * (s : ℂ))) ^ 2 =
        (1 + Complex.I * (s : ℂ)) ^ 2 / (1 + 2 * Complex.I * (s : ℂ)) by
      field_simp]
    exact ratio_im s

theorem fixedTopPowerNotHaar : TopMomentsSpec.fixedTopPowerNotHaarStatement := by
  intro η t m hm h
  have hz := (fixedTopPowerMoments η t m hm).2.2.1
  apply hz
  rw [h]
  let μ : Measure Circle := circleHaar
  have : μ.IsMulLeftInvariant := circleHaar_invariant
  have he := integral_mul_left_eq_self (μ := μ) (fun z : Circle => (z : ℂ)) (-1 : Circle)
  simp only [Circle.coe_neg, neg_one_mul, integral_neg] at he
  change (∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂μ) = 0
  simp only [zpow_one]
  linear_combination -(1 / 2 : ℂ) * he

theorem fixedTopPowerEqIff : TopMomentsSpec.fixedTopPowerEqIffStatement := by
  intro η ξ t s m hm
  constructor
  · intro h
    let a : ℝ := (m : ℝ) * t
    let b : ℝ := (m : ℝ) * s
    have hη := fixedTopPowerMoments η t m hm
    have hξ := fixedTopPowerMoments ξ s m hm
    have hn : (1 + a ^ 2)⁻¹ = (1 + b ^ 2)⁻¹ :=
      hη.2.2.2.1.symm.trans (by rw [h]; exact hξ.2.2.2.1)
    have hsq : a ^ 2 = b ^ 2 := by
      have := inv_injective hn
      linarith
    have hi : 2 * a ^ 3 / (1 + 4 * a ^ 2) = 2 * b ^ 3 / (1 + 4 * b ^ 2) :=
      hη.2.2.2.2.symm.trans (by rw [h]; exact hξ.2.2.2.2)
    rw [hsq] at hi
    have hd : 1 + 4 * b ^ 2 ≠ 0 := by positivity
    have hc := (div_left_inj' hd).mp hi
    have hf : a = b := by
      have he : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp he with hsub | hsum
      · linarith
      · nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have ht : t = s := mul_left_cancel₀ hm' hf
    subst s
    refine ⟨rfl, Subtype.ext ?_⟩
    simp only [Circle.coe_pow]
    exact (div_left_inj' (one_add_I_mul_ne_zero a)).mp
      (hη.1.symm.trans (by rw [h]; exact hξ.1))
  · rintro ⟨rfl, h⟩
    change fixedTopPowerLaw η t m = fixedTopPowerLaw ξ t m
    rw [fixedTopPowerLaw_eq, fixedTopPowerLaw_eq, h]

end
end ComplexShiftLimits
