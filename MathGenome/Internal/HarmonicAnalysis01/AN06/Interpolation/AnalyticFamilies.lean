import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.AnalyticFamilies
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AN06.Interpolation

open Complex.HadamardThreeLines (verticalClosedStrip verticalStrip)
open ExpandedFA.Interpolation
open ExpandedFA.Interpolation.RieszThorinSpec (Interpolates)
open ExpandedFA.Interpolation.SimpleInterpolation

private abbrev ClosedStrip := verticalClosedStrip 0 1
private abbrev OpenStrip := verticalStrip 0 1

private def pairing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (T : AnalyticFamily μ ν)
    (hT : T.Admissible) (z : ℂ) (hz : z ∈ ClosedStrip) :
    finiteSimpleSubmodule μ →ₗ[ℂ] finiteSimpleSubmodule ν →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun g := ∫ y, T z f y * g.val y ∂ν
      map_add' := by
        intro g h
        change (∫ y, T z f y * (g.val + h.val) y ∂ν) = _
        simp only [SimpleFunc.coe_add, Pi.add_apply, mul_add]
        exact integral_add ((hT f g).1 z hz) ((hT f h).1 z hz)
      map_smul' := by
        intro c g
        change (∫ y, T z f y * (c • g.val) y ∂ν) = c • _
        simp only [SimpleFunc.coe_smul, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (T z f _) c]
        exact integral_const_mul c _ }
  map_add' := by
    intro f g
    ext h
    change (∫ y, T z (f + g) y * h.val y ∂ν) =
      (∫ y, T z f y * h.val y ∂ν) + (∫ y, T z g y * h.val y ∂ν)
    rw [map_add, ← integral_add ((hT f h).1 z hz) ((hT g h).1 z hz)]
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_add (T z f) (T z g)] with y hy
    simp [hy, add_mul]
  map_smul' := by
    intro c f
    ext h
    change (∫ y, T z (c • f) y * h.val y ∂ν) = c • (∫ y, T z f y * h.val y ∂ν)
    rw [map_smul]
    simp only [smul_eq_mul]
    rw [← integral_const_mul c]
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_smul c (T z f)] with y hy
    simp [hy, mul_assoc]

private def StripRegular (F : ℂ → ℂ) : Prop :=
  ContinuousOn F ClosedStrip ∧ DifferentiableOn ℂ F OpenStrip ∧
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ z ∈ ClosedStrip, ‖F z‖ ≤ C * Real.exp (B * |z.im|)

private theorem StripRegular.add {F G : ℂ → ℂ}
    (hF : StripRegular F) (hG : StripRegular G) : StripRegular (fun z => F z + G z) := by
  obtain ⟨hc, hd, C, A, hC, hA, hb⟩ := hF
  obtain ⟨hc', hd', D, B, hD, hB, hb'⟩ := hG
  refine ⟨hc.add hc', hd.add hd', C + D, max A B, add_nonneg hC hD,
    hA.trans (le_max_left ..), ?_⟩
  intro z hz
  calc
    _ ≤ ‖F z‖ + ‖G z‖ := norm_add_le _ _
    _ ≤ C * Real.exp (A * |z.im|) + D * Real.exp (B * |z.im|) := add_le_add (hb z hz) (hb' z hz)
    _ ≤ _ := by
      rw [add_mul]
      gcongr
      · exact le_max_left .. 
      · exact le_max_right ..

private theorem StripRegular.mul {F G : ℂ → ℂ}
    (hF : StripRegular F) (hG : StripRegular G) : StripRegular (fun z => F z * G z) := by
  obtain ⟨hc, hd, C, A, hC, hA, hb⟩ := hF
  obtain ⟨hc', hd', D, B, hD, hB, hb'⟩ := hG
  refine ⟨hc.mul hc', hd.mul hd', C * D, A + B, mul_nonneg hC hD, add_nonneg hA hB, ?_⟩
  intro z hz
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  gcongr
  · exact hb z hz
  · exact hb' z hz

private theorem StripRegular.sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, StripRegular (F i)) : StripRegular (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using
      (show StripRegular (fun _ => 0) from
        ⟨continuousOn_const, differentiableOn_const _, 0, 0, le_rfl, le_rfl, by simp⟩)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem stripRegular_exp_affine (a b : ℝ) :
    StripRegular (fun z => Complex.exp ((a : ℂ) * z + (b : ℂ))) := by
  refine ⟨by fun_prop, by fun_prop, Real.exp (|a| + |b|), 0, by positivity, le_rfl, ?_⟩
  intro z hz
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  simp only [Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Real.exp_le_exp, Real.exp_zero, mul_one]
  calc
    a * z.re + b ≤ |a| * z.re + |b| :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self a) hz.1) (le_abs_self b)
    _ ≤ |a| + |b| := by
      simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg a)) (le_refl |b|)

private theorem stripRegular_congr {F G : ℂ → ℂ}
    (h : Set.EqOn F G ClosedStrip) (hG : StripRegular G) : StripRegular F := by
  have hsub : OpenStrip ⊆ ClosedStrip := fun _ ⟨ha, hb⟩ => ⟨ha.le, hb.le⟩
  obtain ⟨hc, hd, C, B, hC, hB, hb⟩ := hG
  exact ⟨hc.congr h, hd.congr (fun _ hz => h (hsub hz)), C, B, hC, hB,
    fun z hz => by rw [h hz]; exact hb z hz⟩

private theorem stripRegular_three_lines {F : ℂ → ℂ} (hF : StripRegular F)
    {θ M₀ M₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (h₀ : ∀ t : ℝ, ‖F ((t : ℂ) * Complex.I)‖ ≤ M₀)
    (h₁ : ∀ t : ℝ, ‖F (1 + (t : ℂ) * Complex.I)‖ ≤ M₁) :
    ‖F (θ : ℂ)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  obtain ⟨hc, hd, C, B, hC, _, hb⟩ := hF
  have re_sq (z : ℂ) :
      ((z - (θ : ℂ)) ^ 2).re = (z.re - θ) ^ 2 - z.im ^ 2 := by
    simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have square_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : (x - θ) ^ 2 ≤ 1 := by
    have ha : -1 ≤ x - θ := by linarith
    have hb : x - θ ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have norm_damp (ε : ℝ) (z : ℂ) :
      ‖Complex.exp ((ε : ℂ) * (z - (θ : ℂ)) ^ 2)‖ =
        Real.exp (ε * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
    simp [Complex.norm_exp, Complex.mul_re, re_sq]
  have hεbound (ε : ℝ) (hε : 0 < ε) :
      ‖F (θ : ℂ)‖ ≤ (Real.exp ε * M₀) ^ (1 - θ) * (Real.exp ε * M₁) ^ θ := by
    let D : ℂ → ℂ := fun z => Complex.exp ((ε : ℂ) * (z - (θ : ℂ)) ^ 2)
    have bd (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) : ‖D z‖ ≤ Real.exp ε := by
      rw [show ‖D z‖ = _ from norm_damp ε z, Real.exp_le_exp]
      calc
        _ ≤ ε * 1 := by gcongr; linarith [square_le hz₀ hz₁, sq_nonneg z.im]
        _ = _ := mul_one _
    have hbounded : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖D z * F z‖ ≤ K := by
      refine ⟨C * Real.exp (ε + B ^ 2 / (4 * ε)), ?_⟩
      intro z hz₀ hz₁
      rw [norm_mul, show ‖D z‖ = _ from norm_damp ε z]
      calc
        _ ≤ Real.exp (ε * ((z.re - θ) ^ 2 - z.im ^ 2)) * (C * Real.exp (B * |z.im|)) :=
          mul_le_mul_of_nonneg_left (hb z ⟨hz₀, hz₁⟩) (Real.exp_pos _).le
        _ = C * Real.exp (ε * ((z.re - θ) ^ 2 - z.im ^ 2) + B * |z.im|) := by
          rw [Real.exp_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hC
          rw [Real.exp_le_exp]
          have hsq : (1 - (z.re - θ) ^ 2) * ε ≥ 0 :=
            mul_nonneg (sub_nonneg.mpr (square_le hz₀ hz₁)) hε.le
          have hquad : ε * z.im ^ 2 - B * |z.im| + B ^ 2 / (4 * ε) ≥ 0 := by
            apply (le_of_mul_le_mul_left (a := 4 * ε) _ (by positivity))
            have he : 4 * ε ≠ 0 := by positivity
            have hh := sq_nonneg (2 * ε * |z.im| - B)
            rw [mul_add, mul_div_cancel₀ _ he, mul_zero, ← sq_abs z.im]
            nlinarith only [hh]
          nlinarith only [hsq, hquad]
    have hd' : Differentiable ℂ D := by dsimp [D]; fun_prop
    have h := three_lines (fun z => D z * F z) (Real.exp ε * M₀) (Real.exp ε * M₁) θ
      hbounded (hd'.continuous.continuousOn.mul hc) (hd'.differentiableOn.mul hd)
      (fun t => by
        rw [norm_mul]
        exact mul_le_mul (bd _ (by simp) (by simp)) (h₀ t) (norm_nonneg _) (Real.exp_pos _).le)
      (fun t => by
        rw [norm_mul]
        exact mul_le_mul (bd _ (by simp) (by simp)) (h₁ t) (norm_nonneg _) (Real.exp_pos _).le)
      hθ₀ hθ₁
    simpa [D] using h
  have hlim : Tendsto (fun ε : ℝ => (Real.exp ε * M₀) ^ (1 - θ) *
      (Real.exp ε * M₁) ^ θ) (𝓝[>] 0) (𝓝 (M₀ ^ (1 - θ) * M₁ ^ θ)) := by
    have hcont : Continuous (fun ε : ℝ => (Real.exp ε * M₀) ^ (1 - θ) *
        (Real.exp ε * M₁) ^ θ) := by
      exact ((Real.continuous_exp.mul continuous_const).rpow_const (fun _ => Or.inr (by linarith))).mul
        ((Real.continuous_exp.mul continuous_const).rpow_const (fun _ => Or.inr hθ₀.le))
    simpa only [ContinuousWithinAt, Real.exp_zero, one_mul] using
      hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_nhdsWithin_of_forall hεbound)

private def powerScale (p : ℝ≥0∞) : ℝ := if p = ∞ then 1 else p.toReal

private def powerRecip (p r : ℝ≥0∞) : ℝ := if p = ∞ then 1 else (r⁻¹).toReal

private def powerCurve {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : finiteSimpleSubmodule μ) (p₀ p₁ p : ℝ≥0∞) (z : ℂ) :
    finiteSimpleSubmodule μ :=
  finitePowerFamily μ f (interpolationParam (powerScale p) (powerRecip p p₀) (powerRecip p p₁) z)

private theorem powerCurve_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : finiteSimpleSubmodule μ) (p₀ p₁ : ℝ≥0∞) (z : ℂ) :
    powerCurve f p₀ p₁ ∞ z = f := by
  rw [powerCurve, show interpolationParam (powerScale ∞) (powerRecip ∞ p₀)
      (powerRecip ∞ p₁) z = 1 by simp [powerScale, powerRecip, interpolationParam]]
  exact finitePowerFamily_one μ f

private theorem powerCurve_center {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : finiteSimpleSubmodule μ) {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0)
    (hint : Interpolates p₀ p₁ p θ) : powerCurve f p₀ p₁ p (θ : ℂ) = f := by
  by_cases hpt : p = ∞
  · subst p
    exact powerCurve_top f p₀ p₁ _
  · simpa [powerCurve, powerScale, powerRecip, hpt] using
      finitePowerFamily_center μ f p₀ p₁ p θ hθ₀.le hθ₁.le hp₀ hp₁ hp hpt hint

private theorem powerCurve_left {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : finiteSimpleSubmodule μ) {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hp₀ : p₀ ≠ 0) (hp : p ≠ 0)
    (hint : Interpolates p₀ p₁ p θ) (hf : eLpNorm f.val p μ ≤ 1) (t : ℝ) :
    eLpNorm (powerCurve f p₀ p₁ p ((t : ℂ) * Complex.I)).val p₀ μ ≤ 1 := by
  by_cases hpt : p = ∞
  · subst p
    obtain ⟨rfl, rfl⟩ := (interpolates_top_iff p₀ p₁ θ hθ₀ hθ₁).mp hint
    rwa [powerCurve_top]
  · simpa [powerCurve, powerScale, powerRecip, hpt] using
      finitePowerFamily_left_le_one μ f p₀ p₁ p hp hpt hp₀ hf t

private theorem powerCurve_right {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : finiteSimpleSubmodule μ) {p₀ p₁ p : ℝ≥0∞} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0)
    (hint : Interpolates p₀ p₁ p θ) (hf : eLpNorm f.val p μ ≤ 1) (t : ℝ) :
    eLpNorm (powerCurve f p₀ p₁ p (1 + (t : ℂ) * Complex.I)).val p₁ μ ≤ 1 := by
  by_cases hpt : p = ∞
  · subst p
    obtain ⟨rfl, rfl⟩ := (interpolates_top_iff p₀ p₁ θ hθ₀ hθ₁).mp hint
    rwa [powerCurve_top]
  · simpa [powerCurve, powerScale, powerRecip, hpt] using
      finitePowerFamily_right_le_one μ f p₀ p₁ p hp hpt hp₁ hf t

private def powerWeight (p₀ p₁ p : ℝ≥0∞) (c z : ℂ) : ℂ :=
  Complex.exp
    (((Real.log ‖c‖ * powerScale p * (powerRecip p p₁ - powerRecip p p₀) : ℝ) : ℂ) * z +
      ((Real.log ‖c‖ * (powerScale p * powerRecip p p₀ - 1) : ℝ) : ℂ))

private theorem powerCurve_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : finiteSimpleSubmodule μ) (p₀ p₁ p : ℝ≥0∞) (z : ℂ) :
    powerCurve f p₀ p₁ p z =
      ∑ c ∈ f.val.range, powerWeight p₀ p₁ p c z • finitePowerAtom μ f c :=
  finitePowerFamily_eq_sum μ f _ _ _ z

private theorem powerCurve_pairing_regular {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (T : AnalyticFamily μ ν) (hT : T.Admissible)
    (f : finiteSimpleSubmodule μ) (g : finiteSimpleSubmodule ν)
    (p₀ p₁ p r₀ r₁ r : ℝ≥0∞) :
    StripRegular (fun z => ∫ y,
      T z (powerCurve f p₀ p₁ p z) y * (powerCurve g r₀ r₁ r z).val y ∂ν) := by
  classical
  let A (c d z : ℂ) := ∫ y, T z (finitePowerAtom μ f c) y * (finitePowerAtom ν g d).val y ∂ν
  apply stripRegular_congr (G := fun z => ∑ c ∈ f.val.range, ∑ d ∈ g.val.range,
    powerWeight p₀ p₁ p c z * (powerWeight r₀ r₁ r d z * A c d z))
  · intro z hz
    change pairing T hT z hz (powerCurve f p₀ p₁ p z) (powerCurve g r₀ r₁ r z) = _
    rw [powerCurve_sum, powerCurve_sum]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro d hd
    exact mul_left_comm _ _ _
  · apply StripRegular.sum
    intro c _
    apply StripRegular.sum
    intro d _
    exact (stripRegular_exp_affine _ _).mul ((stripRegular_exp_affine _ _).mul
      (hT (finitePowerAtom μ f c) (finitePowerAtom ν g d)).2)

private theorem pairing_boundary_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (L : finiteSimpleSubmodule μ →ₗ[ℂ] (Y →ₘ[ν] ℂ))
    {p q r : ℝ≥0∞} [ENNReal.HolderConjugate q r] {M : ℝ} (hM : 0 ≤ M)
    (hL : SimpleBound L p q M) (f : finiteSimpleSubmodule μ) (g : finiteSimpleSubmodule ν)
    (hf : eLpNorm f.val p μ ≤ 1) (hg : eLpNorm g.val r ν ≤ 1) :
    ‖∫ y, L f y * g.val y ∂ν‖ ≤ M := by
  have h : ‖∫ y, L f y * g.val y ∂ν‖ₑ ≤ ENNReal.ofReal M := by
    calc
      _ ≤ eLpNorm (L f) q ν * eLpNorm g.val r ν :=
        enorm_integral_mul_le_eLpNorm_mul_eLpNorm ν q r _ _ (hL f).1.aestronglyMeasurable
          g.val.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal M * 1) * 1 :=
        mul_le_mul' ((hL f).2.trans (mul_le_mul' le_rfl hf)) hg
      _ = _ := by simp
  simpa only [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] using h

private theorem exponent_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

private theorem pairing_unit_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (T : AnalyticFamily μ ν) (hT : T.Admissible)
    {p₀ p₁ p q₀ q₁ r₀ r₁ r : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q₀ r₀] [ENNReal.HolderConjugate q₁ r₁]
    {θ M₀ M₁ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hp : Interpolates p₀ p₁ p θ) (hr : Interpolates r₀ r₁ r θ)
    (h₀ : ∀ t : ℝ, SimpleBound (T ((t : ℂ) * Complex.I)) p₀ q₀ M₀)
    (h₁ : ∀ t : ℝ, SimpleBound (T (1 + (t : ℂ) * Complex.I)) p₁ q₁ M₁)
    (f : finiteSimpleSubmodule μ) (g : finiteSimpleSubmodule ν)
    (hf : eLpNorm f.val p μ ≤ 1) (hg : eLpNorm g.val r ν ≤ 1) :
    ‖∫ y, T (θ : ℂ) f y * g.val y ∂ν‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  have h := stripRegular_three_lines (powerCurve_pairing_regular T hT f g p₀ p₁ p r₀ r₁ r)
    hθ₀ hθ₁
    (fun t => pairing_boundary_le _ hM₀ (h₀ t) _ _
      (powerCurve_left f hθ₀ hθ₁ (exponent_ne_zero _) (exponent_ne_zero _) hp hf t)
      (powerCurve_left g hθ₀ hθ₁ (exponent_ne_zero _) (exponent_ne_zero _) hr hg t))
    (fun t => pairing_boundary_le _ hM₁ (h₁ t) _ _
      (powerCurve_right f hθ₀ hθ₁ (exponent_ne_zero _) (exponent_ne_zero _) hp hf t)
      (powerCurve_right g hθ₀ hθ₁ (exponent_ne_zero _) (exponent_ne_zero _) hr hg t))
  simpa only [powerCurve_center f hθ₀ hθ₁ (exponent_ne_zero _) (exponent_ne_zero _)
      (exponent_ne_zero _) hp,
    powerCurve_center g hθ₀ hθ₁ (exponent_ne_zero _) (exponent_ne_zero _)
      (exponent_ne_zero _) hr] using h

private theorem linear_bound_of_unit_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (L : finiteSimpleSubmodule μ →ₗ[ℂ] ℂ) (p : ℝ≥0∞) {C : ℝ}
    (hunit : ∀ f, eLpNorm f.val p μ ≤ 1 → ‖L f‖ ≤ C)
    (f : finiteSimpleSubmodule μ) :
    ‖L f‖ ≤ C * (eLpNorm f.val p μ).toReal := by
  let d := (eLpNorm f.val p μ).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have h (a : ℝ) (ha : d < a) : ‖L f‖ ≤ C * a := by
    have ha₀ : 0 < a := hd.trans_lt ha
    let c : ℂ := a
    have hc : c ≠ 0 := by simpa [c] using ha₀.ne'
    have hcn : ‖c‖ = a := by simp [c, abs_of_pos ha₀]
    have hcn' : ‖c‖ₑ = ENNReal.ofReal a := by rw [← ofReal_norm, hcn]
    have hf : eLpNorm (c⁻¹ • f : finiteSimpleSubmodule μ).val p μ ≤ 1 := by
      change eLpNorm (c⁻¹ • (f.val : X → ℂ)) p μ ≤ 1
      rw [eLpNorm_const_smul, enorm_inv hc, hcn']
      have hn : eLpNorm f.val p μ ≤ ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_toReal (finiteSimple_memLp μ f p).eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal ha.le
      exact (mul_le_mul' le_rfl hn).trans_eq
        (ENNReal.inv_mul_cancel (by simp [ha₀]) ENNReal.ofReal_ne_top)
    calc
      ‖L f‖ = ‖c‖ * ‖L (c⁻¹ • f)‖ := by
        rw [← norm_mul, ← smul_eq_mul, ← map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ ≤ a * C := hcn ▸ mul_le_mul_of_nonneg_left (hunit _ hf) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hlim : Tendsto (fun a : ℝ => C * a) (𝓝[>] d) (𝓝 (C * d)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_nhdsWithin_of_forall h)

private theorem eLpNorm_le_of_simple_tests {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q r] (g : Y →ₘ[ν] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ s : finiteSimpleSubmodule ν,
      ‖∫ y, s.val y * g y ∂ν‖ ≤ C * (eLpNorm s.val r ν).toReal) :
    MemLp g q ν ∧ eLpNorm g q ν ≤ ENNReal.ofReal C := by
  let A (n : ℕ) := spanningSets ν n ∩ {y | ‖g y‖ ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_spanningSets ν n).inter
      (measurableSet_le g.stronglyMeasurable.measurable.norm measurable_const)
  have hAfin (n : ℕ) : ν (A n) < ∞ :=
    (measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top ν n)
  let G (n : ℕ) : Y → ℂ := (A n).indicator g
  have hG (n : ℕ) : MemLp (G n) q ν := by
    rw [show G n = (A n).indicator g from rfl, memLp_indicator_iff_restrict (hA n).nullMeasurableSet]
    let : IsFiniteMeasure (ν.restrict (A n)) := isFiniteMeasure_restrict.mpr (hAfin n).ne
    apply MemLp.of_bound g.stronglyMeasurable.aestronglyMeasurable (n : ℝ)
    exact (ae_restrict_mem (hA n)).mono (fun _ hy => hy.2)
  have hcut (n : ℕ) (s : SimpleFunc Y ℂ) (hs : MemLp s r ν) :
      ‖∫ y, s y * G n y ∂ν‖ ≤ C * (eLpNorm s r ν).toReal := by
    let t := s.restrict (A n)
    have ht : t.FinMeasSupp ν := by
      rw [SimpleFunc.finMeasSupp_iff_support]
      apply lt_of_le_of_lt (measure_mono ?_) (hAfin n)
      intro y hy
      by_contra hn
      exact hy (by simp [t, SimpleFunc.restrict_apply _ (hA n), hn])
    have hint : (∫ y, s y * G n y ∂ν) = ∫ y, t y * g y ∂ν := by
      congr 1
      funext y
      by_cases hy : y ∈ A n <;> simp [t, G, SimpleFunc.restrict_apply _ (hA n), hy]
    rw [hint]
    apply (htest ⟨t, ht⟩).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply ENNReal.toReal_mono hs.eLpNorm_ne_top
    simp only [t, SimpleFunc.coe_restrict s (hA n)]
    exact eLpNorm_indicator_le s (hA n).nullMeasurableSet
  have hnorm (n : ℕ) : eLpNorm (G n) q ν ≤ ENNReal.ofReal C := by
    let k : Lp ℂ q ν := (hG n).toLp (G n)
    have hk (s : SimpleFunc Y ℂ) (hs : MemLp s r ν) :
        ‖∫ y, s y * k y ∂ν‖ ≤ C * (eLpNorm s r ν).toReal := by
      convert hcut n s hs using 2
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hG n)] with y hy
      rw [hy]
    have hkn : ‖k‖ ≤ C := by
      have : ENNReal.HolderConjugate r q := ENNReal.HolderTriple.symm (p := q) (q := r)
      by_cases hr : r = ∞
      · have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one r q).mp hr
        subst r
        subst q
        exact NormDetection.norm_one_le_of_bounded_simple_tests ν k C hC (fun s => hk s (s.memLp_top ν))
      · exact NormDetection.norm_le_of_simple_tests ν r q hr k C hC (fun s hs => hk s (finiteSimple_memLp ν ⟨s, hs⟩ r))
    rw [← ENNReal.ofReal_toReal (hG n).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal ((Lp.norm_toLp (G n) (hG n)).symm.trans_le hkn)
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun n => G n y) atTop (𝓝 (g y)) := by
    apply ae_of_all ν
    intro y
    obtain ⟨N, hN⟩ := exists_nat_ge ‖g y‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets ν y, eventually_ge_atTop N] with n hn hnN
    have hy : y ∈ A n := ⟨hn, hN.trans (by exact_mod_cast hnN)⟩
    exact (Set.indicator_of_mem hy _).symm
  have h := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hnorm)
    (fun n => (hG n).aestronglyMeasurable) g.aestronglyMeasurable hlim
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

private def simpleToLp {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞) :
    finiteSimpleSubmodule μ →ₗ[ℂ] Lp ℂ p μ where
  toFun f := (finiteSimple_memLp μ f p).toLp f.val
  map_add' f g := MemLp.toLp_add (finiteSimple_memLp μ f p) (finiteSimple_memLp μ g p)
  map_smul' c f := MemLp.toLp_const_smul c (finiteSimple_memLp μ f p)

private theorem simpleToLp_dense {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : DenseRange (simpleToLp μ p) := by
  apply (Lp.simpleFunc.dense (E := ℂ) (μ := μ) hp).mono
  rintro f ⟨s, hs⟩
  have hae : (f : X → ℂ) =ᵐ[μ] s := by
    change AEEqFun.mk s s.aestronglyMeasurable = (f : X →ₘ[μ] ℂ) at hs
    rw [← hs]
    exact AEEqFun.coeFn_mk _ _
  have hmem : MemLp s p μ := (Lp.memLp f).ae_eq hae
  have hfin := (SimpleFunc.memLp_iff_finMeasSupp (exponent_ne_zero p) hp).mp hmem
  exact ⟨⟨s, hfin⟩, Subtype.ext hs⟩

private theorem extend_simple_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (L : finiteSimpleSubmodule μ →ₗ[ℂ] (Y →ₘ[ν] ℂ))
    {C : ℝ} (hC : 0 ≤ C) (hL : SimpleBound L p q C) (hp : p ≠ ∞) :
    ∃ S : Lp ℂ p μ →L[ℂ] Lp ℂ q ν,
      let Agrees (U : Lp ℂ p μ → Lp ℂ q ν) := ∀ f : finiteSimpleSubmodule μ,
        (U (simpleToLp μ p f) : Y →ₘ[ν] ℂ) = L f
      Agrees S ∧ ‖S‖ ≤ C ∧
        ∀ U : Lp ℂ p μ → Lp ℂ q ν, Continuous U → Agrees U → U = S := by
  let e := simpleToLp μ p
  let L' : finiteSimpleSubmodule μ →ₗ[ℂ] Lp ℂ q ν :=
    { toFun f := ⟨L f, Lp.mem_Lp_iff_memLp.mpr (hL f).1⟩
      map_add' f g := Subtype.ext (L.map_add f g)
      map_smul' c f := Subtype.ext (L.map_smul c f) }
  have hbound (f : finiteSimpleSubmodule μ) : ‖L' f‖ ≤ C * ‖e f‖ := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finiteSimple_memLp μ f p).eLpNorm_ne_top)
      (hL f).2
    rw [show e f = (finiteSimple_memLp μ f p).toLp f.val from rfl, Lp.norm_toLp, Lp.norm_def]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      show (L' f : Y →ₘ[ν] ℂ) = L f from rfl] using h
  have hdense : DenseRange e := simpleToLp_dense hp
  let S := L'.extendOfNorm e
  have hS (f : finiteSimpleSubmodule μ) : (S (e f) : Y →ₘ[ν] ℂ) = L f :=
    congrArg Subtype.val (LinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩ f)
  refine ⟨S, hS, LinearMap.opNorm_extendOfNorm_le hdense hC hbound, ?_⟩
  intro U hU hUagree
  apply Continuous.ext_on hdense hU S.continuous
  rintro _ ⟨f, rfl⟩
  exact Subtype.ext ((hUagree f).trans (hS f).symm)

/-- Stein interpolation for finite-support simple inputs on sigma-finite measure spaces. -/
theorem analytic_family_interpolation : Specs.AN06.Interpolation.AnalyticFamilyInterpolation := by
  intro X Y _ _ μ ν _ _ p₀ p₁ q₀ q₁ p q _ _ _ _ _ _ θ M₀ M₁ hθ₀ hθ₁ hM₀ hM₁ hp hq
    T hT h₀ h₁
  let r₀ := ENNReal.conjExponent q₀
  let r₁ := ENNReal.conjExponent q₁
  let r := ENNReal.conjExponent q
  have : ENNReal.HolderConjugate q₀ r₀ := inferInstanceAs
    (ENNReal.HolderConjugate q₀ (ENNReal.conjExponent q₀))
  have : ENNReal.HolderConjugate q₁ r₁ := inferInstanceAs
    (ENNReal.HolderConjugate q₁ (ENNReal.conjExponent q₁))
  have : ENNReal.HolderConjugate q r := inferInstanceAs
    (ENNReal.HolderConjugate q (ENNReal.conjExponent q))
  have : Fact (1 ≤ r₀) := ⟨ENNReal.HolderConjugate.one_le r₀ q₀⟩
  have : Fact (1 ≤ r₁) := ⟨ENNReal.HolderConjugate.one_le r₁ q₁⟩
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r q⟩
  have hr := interpolates_conjugates q₀ q₁ q r₀ r₁ r θ hθ₀.le hθ₁.le hq
  let C := M₀ ^ (1 - θ) * M₁ ^ θ
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)
  have hz : (θ : ℂ) ∈ ClosedStrip := ⟨by simpa using hθ₀.le, by simpa using hθ₁.le⟩
  let B := pairing T hT (θ : ℂ) hz
  have hunit (f : finiteSimpleSubmodule μ) (g : finiteSimpleSubmodule ν)
      (hf : eLpNorm f.val p μ ≤ 1) (hg : eLpNorm g.val r ν ≤ 1) : ‖B f g‖ ≤ C :=
    pairing_unit_bound T hT hθ₀ hθ₁ hM₀ hM₁ hp hr h₀ h₁ f g hf hg
  have hpair (f : finiteSimpleSubmodule μ) (g : finiteSimpleSubmodule ν) :
      ‖B f g‖ ≤ (C * (eLpNorm f.val p μ).toReal) * (eLpNorm g.val r ν).toReal := by
    apply linear_bound_of_unit_bound (B f) r _ g
    intro g hg
    exact linear_bound_of_unit_bound (B.flip g) p (fun f hf => hunit f g hf hg) f
  have hsimple : SimpleBound (T (θ : ℂ)) p q C := by
    intro f
    obtain ⟨hm, hn⟩ := eLpNorm_le_of_simple_tests ν (q := q) (r := r) (T (θ : ℂ) f)
      (C := C * (eLpNorm f.val p μ).toReal) (by positivity)
      (fun g => by
        have h := hpair f g
        change ‖∫ y, T (θ : ℂ) f y * g.val y ∂ν‖ ≤ _ at h
        simpa only [mul_comm (g.val _) (T (θ : ℂ) f _)] using h)
    refine ⟨hm, hn.trans_eq ?_⟩
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (finiteSimple_memLp μ f p).eLpNorm_ne_top]
  exact ⟨hsimple, extend_simple_bound _ hC hsimple⟩

end AN06.Interpolation
