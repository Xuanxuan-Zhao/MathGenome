import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.RieszDetectsAp
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.RieszTransforms
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.CalderonZygmund
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalNecessity
import Batteries.Tactic.OpenPrivate

/-! The separated-cube test for the canonical Plancherel Riesz transform. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace FourierAN06.Weighted.RieszDetectsAp

open Specs.FourierAN06.Weighted.RieszDetectsAp (AgreesOnTests characterization)
open Specs.FourierAN06.Testing.RieszTransforms (complexKernel)
open FourierAN06.Testing.RieszTransforms (rieszL2 kernel_representation)
open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals (convolutionKernel)
open Specs.AN06.Weighted (WeightedComplexOperator)
open AN06.Geometry AN06.Weighted
open P102.Specs.U3.Riesz (kernelValue constantValue)

open private cubeVolume_ne_zero cubeVolume_ne_top weightMeasure_cube_lt_top truncatedDual
  truncatedDual_nonneg aemeasurable_truncatedDual truncatedDual_power_mul_le
  dual_average_eq_iSup rpow_one_div_rpow from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalNecessity

variable {d : ℕ} {p : ℝ} {w : Point d → ℝ}

private def separatedCube (j : Fin d) (Q : Cube d) : Cube d :=
  (Q.1 + PiLp.single 2 j (4 * Real.sqrt (d : ℝ) * (Q.2 : ℝ)), Q.2)

private def separationConstant (d : ℕ) : ℝ :=
  constantValue d / (5 * Real.sqrt (d : ℝ)) ^ (d + 1)

private lemma separationConstant_pos (hd : 0 < d) : 0 < separationConstant d := by
  exact div_pos (P102.U3.Riesz.constant_pos d) (pow_pos (by positivity) _)

private lemma cube_norm_sub_center (Q : Cube d) {x : Point d} (hx : x ∈ cubeSet Q) :
    ‖x - Q.1‖ ≤ Real.sqrt (d : ℝ) * ((Q.2 : ℝ) / 2) := by
  have hside : 0 ≤ (Q.2 : ℝ) / 2 := (half_pos Q.2.property).le
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hside, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  apply Real.sqrt_le_sqrt
  calc
    ∑ i : Fin d, ‖(x - Q.1) i‖ ^ 2 ≤ ∑ _i : Fin d, ((Q.2 : ℝ) / 2) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (by simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hx i) _
    _ = (d : ℝ) * ((Q.2 : ℝ) / 2) ^ 2 := by simp

private lemma separated_cube_bounds (j : Fin d) (Q : Cube d) {x y : Point d}
    (hx : x ∈ cubeSet (separatedCube j Q)) (hy : y ∈ cubeSet Q) :
    (Q.2 : ℝ) ≤ (x - y) j ∧ ‖x - y‖ ≤ 5 * Real.sqrt (d : ℝ) * (Q.2 : ℝ) := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hroot : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  have hside := Q.2.property
  let v : Point d := PiLp.single 2 j (4 * Real.sqrt (d : ℝ) * (Q.2 : ℝ))
  have hv : ‖v‖ = 4 * Real.sqrt (d : ℝ) * (Q.2 : ℝ) := by
    rw [PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hside.le)]
  have hxj := (abs_le.mp (hx j)).1
  change -((Q.2 : ℝ) / 2) ≤ x j - (Q.1 + v) j at hxj
  have hyj := (abs_le.mp (hy j)).2
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, v, PiLp.single_eq_same] at hxj
    simp only [PiLp.sub_apply]
    have hmul := mul_le_mul_of_nonneg_right hroot hside.le
    linarith
  · have h1 := cube_norm_sub_center _ hx
    have h2 := cube_norm_sub_center _ hy
    change ‖x - (Q.1 + v)‖ ≤ Real.sqrt (d : ℝ) * ((Q.2 : ℝ) / 2) at h1
    rw [show x - y = ((x - (Q.1 + v)) + v) - (y - Q.1) by abel]
    calc
      _ ≤ ‖(x - (Q.1 + v)) + v‖ + ‖y - Q.1‖ := norm_sub_le _ _
      _ ≤ (‖x - (Q.1 + v)‖ + ‖v‖) + ‖y - Q.1‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by rw [hv]; linarith

private lemma separated_disjoint (j : Fin d) (Q : Cube d) {x : Point d}
    (hx : x ∈ cubeSet (separatedCube j Q)) : x ∉ cubeSet Q := by
  intro h
  have hb := (separated_cube_bounds j Q hx h).1
  simp only [sub_self, PiLp.zero_apply] at hb
  exact Q.2.property.not_ge hb

private lemma kernel_lower (j : Fin d) (Q : Cube d) {x y : Point d}
    (hx : x ∈ cubeSet (separatedCube j Q)) (hy : y ∈ cubeSet Q) :
    separationConstant d / (volume (cubeSet Q)).toReal ≤ kernelValue d j (x - y) := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hside := Q.2.property
  obtain ⟨hcoord, hnorm⟩ := separated_cube_bounds j Q hx hy
  have hz : x - y ≠ 0 := by
    intro he
    rw [he, PiLp.zero_apply] at hcoord
    exact hside.not_ge hcoord
  have hc := P102.U3.Riesz.constant_pos d
  change 0 < constantValue d at hc
  have hv : (volume (cubeSet Q)).toReal = (Q.2 : ℝ) ^ d := by
    rw [volume_cubeSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hside.le]
  rw [hv]
  calc
    _ = (constantValue d * (Q.2 : ℝ)) /
        (5 * Real.sqrt (d : ℝ) * (Q.2 : ℝ)) ^ (d + 1) := by
      unfold separationConstant
      rw [mul_pow (5 * Real.sqrt (d : ℝ)) (Q.2 : ℝ), pow_succ (Q.2 : ℝ) d,
        ← mul_assoc, div_div, mul_div_mul_right _ _ hside.ne']
    _ ≤ _ := by
      unfold kernelValue
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (norm_pos_iff.mpr hz) _)
        (pow_le_pow_left₀ (norm_nonneg _) hnorm _) |>.trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoord hc.le) (by positivity))

private lemma kernel_odd (j : Fin d) (z : Point d) :
    kernelValue d j (-z) = -kernelValue d j z := by
  simp only [kernelValue, PiLp.neg_apply, norm_neg, mul_neg, neg_div]

private lemma sufficient (j : Fin d) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hw : IsAp p w) : ∃ S : WeightedComplexOperator p w, AgreesOnTests (rieszL2 j) S := by
  have hd := hw.2.1.1
  obtain ⟨A, hA⟩ := (kernel_representation d hd j).2.2.2.1
  obtain ⟨S, hS, _, _⟩ :=
    AN06.Weighted.weightedCalderonZygmund.1 hd (rieszL2 j)
      (convolutionKernel (complexKernel j)) 1 A hA p w hp hw
  exact ⟨S, fun f _ _ h₂ hₚ => hS f h₂ hₚ⟩

/-- A signed kernel lower bound transfers a test average on the input cube to
a weighted norm estimate on the disjoint output cube. -/
private lemma cube_test (j : Fin d) (hp : 1 < p) (hw : IsWeight w)
    [Fact (1 ≤ ENNReal.ofReal p)] {S : WeightedComplexOperator p w}
    (hS : AgreesOnTests (rieszL2 j) S)
    (Q R : Cube d) (hsep : Disjoint (cubeSet Q) (cubeSet R))
    (s : ℝ) (hs : |s| = 1)
    (hK : ∀ x ∈ cubeSet R, ∀ y ∈ cubeSet Q,
      separationConstant d / (volume (cubeSet Q)).toReal ≤ s * kernelValue d j (x - y))
    (g : Point d → ℝ) (hg : AEMeasurable g volume) (hg₀ : ∀ x, 0 ≤ g x)
    (B : ℝ) (hgB : ∀ x, g x ≤ B) :
    weightMeasure w (cubeSet R) *
      ((∫⁻ x in cubeSet Q, ENNReal.ofReal (g x)) / volume (cubeSet Q)) ^ p ≤
      (‖S‖ₑ / ENNReal.ofReal (separationConstant d)) ^ p *
        ∫⁻ x in cubeSet Q, ENNReal.ofReal (w x) * (ENNReal.ofReal (g x)) ^ p := by
  have hpos : 0 < p := zero_lt_one.trans hp
  have hpn := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hc := separationConstant_pos hw.1
  have hQ := measurableSet_cubeSet Q
  let G := (cubeSet Q).indicator g
  let f : Point d → ℂ := fun y => (G y : ℂ)
  have hf_eq : f = (cubeSet Q).indicator (fun y => (g y : ℂ)) := by
    ext y
    by_cases hy : y ∈ cubeSet Q <;> simp [f, G, hy]
  have hf_bound (y : Point d) : ‖(g y : ℂ)‖ ≤ B := by
    rw [Complex.norm_of_nonneg (hg₀ y)]
    exact hgB y
  have hb : 0 ≤ B := (hg₀ 0).trans (hgB 0)
  have hm : AEStronglyMeasurable (fun y => (g y : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hg).aestronglyMeasurable
  have hac : weightMeasure w ≪ (volume : Measure (Point d)) := withDensity_absolutelyContinuous _ _
  have h₂ : MemLp f 2 volume := by
    let : IsFiniteMeasure (volume.restrict (cubeSet Q)) :=
      ⟨by simpa using (cubeVolume_ne_top Q).lt_top⟩
    rw [hf_eq, memLp_indicator_iff_restrict hQ.nullMeasurableSet]
    exact MemLp.of_bound hm.restrict B (Eventually.of_forall hf_bound)
  have hₚ : MemLp f (ENNReal.ofReal p) (weightMeasure w) := by
    let : IsFiniteMeasure ((weightMeasure w).restrict (cubeSet Q)) :=
      ⟨by simpa using weightMeasure_cube_lt_top hw Q⟩
    rw [hf_eq, memLp_indicator_iff_restrict hQ.nullMeasurableSet]
    exact MemLp.of_bound (hm.mono_ac hac).restrict B (Eventually.of_forall hf_bound)
  have hsupp (y : Point d) (hy : y ∉ cubeSet Q) : f y = 0 := by simp [f, G, hy]
  have hbounded : ∃ B : ℝ, ∀ y, ‖f y‖ ≤ B := by
    refine ⟨B, fun y => ?_⟩
    by_cases hy : y ∈ cubeSet Q
    · simpa [f, G, hy] using hf_bound y
    · simpa [hsupp y hy] using hb
  have hcomp := HasCompactSupport.intro (isCompact_cubeSet Q) hsupp
  have hAgree := hS f hcomp hbounded h₂ hₚ
  obtain ⟨_, _, _, ⟨A, hA⟩, hOff⟩ := kernel_representation d hw.1 j
  have hOff' := hA.offSupport f h₂ (cubeSet Q) (isCompact_cubeSet Q) (Eventually.of_forall hsupp)
  let V := volume (cubeSet Q)
  let a := separationConstant d / V.toReal
  let I := ∫⁻ y in cubeSet Q, ENNReal.ofReal (g y)
  have ha : 0 ≤ a := div_nonneg hc.le ENNReal.toReal_nonneg
  have hG₀ (y : Point d) : 0 ≤ G y := by
    by_cases hy : y ∈ cubeSet Q <;> simp [G, hy, hg₀ y]
  have hGi : Integrable G volume := by
    let : IsFiniteMeasure (volume.restrict (cubeSet Q)) :=
      ⟨by simpa using (cubeVolume_ne_top Q).lt_top⟩
    have hbg (y : Point d) : ‖g y‖ ≤ B := by
      rw [Real.norm_of_nonneg (hg₀ y)]
      exact hgB y
    change Integrable ((cubeSet Q).indicator g) volume
    rw [integrable_indicator_iff hQ]
    exact (memLp_one_iff_integrable).mp
      (MemLp.of_bound hg.aestronglyMeasurable.restrict B (Eventually.of_forall hbg))
  have hInt : ENNReal.ofReal (∫ y, G y ∂volume) = I := by
    dsimp [G, I]
    rw [integral_indicator hQ]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall hg₀)
    exact (integrable_indicator_iff hQ).mp hGi
  let F := S (hₚ.toLp f)
  have hlower : ∀ᵐ x ∂weightMeasure w, x ∈ cubeSet R → ENNReal.ofReal a * I ≤ ‖F x‖ₑ := by
    apply hac.ae_le
    filter_upwards [hAgree, hOff'] with x hAgreeX hOffX hx
    have hxQ : x ∉ cubeSet Q := fun h => Set.disjoint_left.mp hsep h hx
    have hz := (hOff f h₂ (cubeSet Q) (isCompact_cubeSet Q) (Eventually.of_forall hsupp)).1 x hxQ
    have hmp := (volume : Measure (Point d)).measurePreserving_sub_left x
    have hme := (MeasurableEquiv.subLeft x).measurableEmbedding
    have hi : Integrable (fun y => convolutionKernel (complexKernel j) x y * f y) volume := by
      have := (hmp.integrable_comp_emb hme).2 hz
      simpa [Function.comp_def, convolutionKernel] using this
    let L := fun y => kernelValue d j (x - y) * G y
    have hL : Integrable L volume := by
      simpa only [L, convolutionKernel, complexKernel, f, ← Complex.ofReal_mul,
        Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.integrable_comp hi
    have hF : F x = (↑(∫ y, L y ∂volume) : ℂ) := calc
      _ = ∫ y, convolutionKernel (complexKernel j) x y * f y ∂volume :=
        hAgreeX.trans (hOffX hxQ)
      _ = _ := by
        simpa only [L, f, convolutionKernel, complexKernel, Complex.ofReal_mul] using
          (integral_complex_ofReal (f := L) (μ := volume))
    have hpoint (y : Point d) : a * G y ≤ s * L y := by
      by_cases hy : y ∈ cubeSet Q
      · simpa [a, L, G, hy, mul_assoc] using
          mul_le_mul_of_nonneg_right (hK x hx y hy) (hg₀ y)
      · simp [L, G, hy]
    have hh := integral_mono_ae (hGi.const_mul a) (hL.const_mul s) (Eventually.of_forall hpoint)
    rw [integral_const_mul, integral_const_mul] at hh
    have hh' : a * (∫ y, G y ∂volume) ≤ ‖F x‖ := calc
      _ ≤ s * (∫ y, L y ∂volume) := hh
      _ ≤ |s * (∫ y, L y ∂volume)| := le_abs_self _
      _ = _ := by rw [hF, Complex.norm_real, abs_mul, hs, one_mul, Real.norm_eq_abs]
    have hhE := ENNReal.ofReal_le_ofReal hh'
    rwa [ENNReal.ofReal_mul ha, hInt, ofReal_norm] at hhE
  have hV0 := cubeVolume_ne_zero Q
  have hVtop := cubeVolume_ne_top Q
  have ha' : ENNReal.ofReal a = ENNReal.ofReal (separationConstant d) / V := by
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hV0 hVtop), ENNReal.ofReal_toReal hVtop]
  have henergy :
      (∫⁻ x, ‖f x‖ₑ ^ p ∂weightMeasure w) =
        ∫⁻ x in cubeSet Q, ENNReal.ofReal (w x) * (ENNReal.ofReal (g x)) ^ p := by
    have hwmeas := hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    unfold weightMeasure
    rw [lintegral_withDensity_eq_lintegral_mul₀' hwmeas
      (hₚ.aestronglyMeasurable.enorm.pow_const p), ← lintegral_indicator hQ]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ cubeSet Q
    · simp [Pi.mul_apply, f, G, hx, ← ofReal_norm, abs_of_nonneg (hg₀ x)]
    · simp [Pi.mul_apply, f, G, hx, ENNReal.zero_rpow_of_pos hpos]
  have hnorm : eLpNorm (F : Point d → ℂ) (ENNReal.ofReal p) (weightMeasure w) ≤
      ‖S‖ₑ * eLpNorm f (ENNReal.ofReal p) (weightMeasure w) := by
    have h := S.le_opENorm (hₚ.toLp f)
    rw [Lp.enorm_def, Lp.enorm_def] at h
    change eLpNorm (F : Point d → ℂ) (ENNReal.ofReal p) (weightMeasure w) ≤
      ‖S‖ₑ * eLpNorm (hₚ.toLp f : Point d → ℂ) (ENNReal.ofReal p) (weightMeasure w) at h
    rwa [eLpNorm_congr_ae hₚ.coeFn_toLp] at h
  have hpow := ENNReal.rpow_le_rpow hnorm hpos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hpn ENNReal.ofReal_ne_top
      (show AEStronglyMeasurable (F : Point d → ℂ) (weightMeasure w) from Lp.aestronglyMeasurable F),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hpn ENNReal.ofReal_ne_top hₚ.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpos.le, rpow_one_div_rpow _ hpos, rpow_one_div_rpow _ hpos,
    henergy] at hpow
  have hlow :
      weightMeasure w (cubeSet R) * (ENNReal.ofReal (separationConstant d)) ^ p * (I / V) ^ p ≤
        ∫⁻ x, ‖F x‖ₑ ^ p ∂weightMeasure w := calc
    _ = ∫⁻ _ in cubeSet R, (ENNReal.ofReal a * I) ^ p ∂weightMeasure w := by
      rw [setLIntegral_const, ha']
      have hscale : ENNReal.ofReal (separationConstant d) / V * I =
          ENNReal.ofReal (separationConstant d) * (I / V) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
      ac_rfl
    _ ≤ ∫⁻ x in cubeSet R, ‖F x‖ₑ ^ p ∂weightMeasure w := by
      apply lintegral_mono_ae
      rw [ae_restrict_iff' (measurableSet_cubeSet R)]
      exact hlower.mono fun _ h hx => ENNReal.rpow_le_rpow (h hx) hpos.le
    _ ≤ _ := setLIntegral_le_lintegral _ _
  have hctop := ENNReal.rpow_ne_top_of_nonneg hpos.le
    (ENNReal.ofReal_ne_top (r := separationConstant d))
  have hc0 := (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hc) hpos.le).ne'
  apply (ENNReal.mul_le_mul_iff_left hc0 hctop).mp
  rw [show (‖S‖ₑ / ENNReal.ofReal (separationConstant d)) ^ p =
      ‖S‖ₑ ^ p / (ENNReal.ofReal (separationConstant d)) ^ p by
        rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ENNReal.inv_rpow, div_eq_mul_inv],
    mul_right_comm (‖S‖ₑ ^ p / (ENNReal.ofReal (separationConstant d)) ^ p),
    ENNReal.div_mul_cancel hc0 hctop]
  simpa only [mul_right_comm (weightMeasure w (cubeSet R))] using hlow.trans hpow

private lemma cube_test_indicator (j : Fin d) (hp : 1 < p) (hw : IsWeight w)
    [Fact (1 ≤ ENNReal.ofReal p)] {S : WeightedComplexOperator p w}
    (hS : AgreesOnTests (rieszL2 j) S)
    (Q R : Cube d) (hsep : Disjoint (cubeSet Q) (cubeSet R))
    (s : ℝ) (hs : |s| = 1)
    (hK : ∀ x ∈ cubeSet R, ∀ y ∈ cubeSet Q,
      separationConstant d / (volume (cubeSet Q)).toReal ≤ s * kernelValue d j (x - y)) :
    weightMeasure w (cubeSet R) ≤
      (‖S‖ₑ / ENNReal.ofReal (separationConstant d)) ^ p * weightMeasure w (cubeSet Q) := by
  have ht := cube_test j hp hw hS Q R hsep s hs hK (fun _ => 1)
    aemeasurable_const (fun _ => zero_le_one) 1 (fun _ => le_rfl)
  simpa only [ENNReal.ofReal_one, setLIntegral_const, one_mul,
    ENNReal.div_self (cubeVolume_ne_zero Q) (cubeVolume_ne_top Q), ENNReal.one_rpow,
    mul_one, ← weightMeasure_apply] using ht

private lemma necessary (j : Fin d) (hp : 1 < p) (hw : IsWeight w)
    [Fact (1 ≤ ENNReal.ofReal p)] {S : WeightedComplexOperator p w}
    (hS : AgreesOnTests (rieszL2 j) S) : IsAp p w := by
  let D := (‖S‖ₑ / ENNReal.ofReal (separationConstant d)) ^ p
  have hp₀ := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  have hD : D < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg hp₀.le
    exact (ENNReal.div_lt_top (enorm_ne_top) (ENNReal.ofReal_pos.mpr
      (separationConstant_pos hw.1)).ne').ne
  refine ⟨hp.le, hw, ?_⟩
  rw [apCharacteristic, ite_eq_right hp.ne']
  refine (iSup_le (a := D * D) fun Q => ?_).trans_lt (ENNReal.mul_lt_top hD hD)
  let R := separatedCube j Q
  have hsep : Disjoint (cubeSet Q) (cubeSet R) :=
    Set.disjoint_left.mpr fun _ hx hx' => separated_disjoint j Q hx' hx
  have hvol : volume (cubeSet R) = volume (cubeSet Q) := by
    rw [volume_cubeSet, volume_cubeSet]
    rfl
  have hK_forward (x : Point d) (hx : x ∈ cubeSet R) (y : Point d) (hy : y ∈ cubeSet Q) :
      separationConstant d / (volume (cubeSet Q)).toReal ≤ 1 * kernelValue d j (x - y) := by
    rw [one_mul]
    exact kernel_lower j Q hx hy
  have hK_reverse (x : Point d) (hx : x ∈ cubeSet Q) (y : Point d) (hy : y ∈ cubeSet R) :
      separationConstant d / (volume (cubeSet R)).toReal ≤ -1 * kernelValue d j (x - y) := by
    rw [hvol, ← neg_sub y x, kernel_odd, neg_one_mul, neg_neg]
    exact kernel_lower j Q hy hx
  -- The reverse indicator test moves the output mass back to the input cube.
  have hcompare : weightMeasure w (cubeSet Q) ≤ D * weightMeasure w (cubeSet R) :=
    cube_test_indicator j hp hw hS R Q hsep.symm (-1) (by norm_num) hK_reverse
  let V := volume (cubeSet Q)
  let I (n : ℕ) := ∫⁻ x in cubeSet Q, ENNReal.ofReal (truncatedDual p w n x)
  let A (n : ℕ) := I n / V
  have hV₀ := cubeVolume_ne_zero Q
  have hVtop := cubeVolume_ne_top Q
  have htruncate (n : ℕ) : weightAverage w Q * (A n) ^ (p - 1) ≤ D * D := by
    have hfinite : A n < ⊤ := by
      apply ENNReal.div_lt_top _ hV₀
      apply ne_of_lt
      calc
        I n ≤ ∫⁻ _ in cubeSet Q, ENNReal.ofReal (n : ℝ) :=
          lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal (n : ℝ) * V := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVtop.lt_top
    have henergy : (∫⁻ x in cubeSet Q,
        ENNReal.ofReal (w x) * (ENNReal.ofReal (truncatedDual p w n x)) ^ p) ≤ I n :=
      lintegral_mono_ae <| (ae_restrict_of_ae hw.2.2).mono fun _ hx =>
        truncatedDual_power_mul_le hp hx
    have htest : weightMeasure w (cubeSet R) * (A n) ^ p ≤ D * I n :=
      (cube_test j hp hw hS Q R hsep 1 (abs_one) hK_forward
        (truncatedDual p w n) (aemeasurable_truncatedDual hw n)
        (truncatedDual_nonneg n) n (fun _ => min_le_right _ _)).trans (by gcongr)
    have htest' : weightMeasure w (cubeSet Q) * (A n) ^ p ≤ D * D * I n := calc
      _ ≤ (D * weightMeasure w (cubeSet R)) * (A n) ^ p := by gcongr
      _ = D * (weightMeasure w (cubeSet R) * (A n) ^ p) := mul_assoc _ _ _
      _ ≤ D * (D * I n) := by gcongr
      _ = _ := (mul_assoc _ _ _).symm
    have hrsplit : (A n) ^ p = (A n) ^ (p - 1) * A n := by
      simpa using ENNReal.rpow_add_of_nonneg (x := A n) (p - 1) 1 hq.le zero_le_one
    by_cases hzero : A n = 0
    · simp [hzero, ENNReal.zero_rpow_of_pos hq]
    apply (ENNReal.mul_le_mul_iff_left hV₀ hVtop).mp
    rw [weightAverage_eq_measure_div, mul_right_comm, ENNReal.div_mul_cancel hV₀ hVtop]
    apply (ENNReal.mul_le_mul_iff_left hzero hfinite.ne).mp
    calc
      _ = weightMeasure w (cubeSet Q) * (A n) ^ p := by rw [mul_assoc, ← hrsplit]
      _ ≤ D * D * I n := htest'
      _ = _ := by
        have hAV : A n * V = I n := ENNReal.div_mul_cancel hV₀ hVtop
        rw [← hAV]
        change D * D * (A n * V) = D * D * V * A n
        ac_rfl
  -- Monotone convergence removes the truncation of the dual weight.
  rw [dual_average_eq_iSup hw]
  change weightAverage w Q * (⨆ n, A n) ^ (p - 1) ≤ D * D
  have hpow : (⨆ n, A n) ^ (p - 1) = ⨆ n, (A n) ^ (p - 1) :=
    map_iSup (ENNReal.orderIsoRpow (p - 1) hq) A
  rw [hpow, ENNReal.mul_iSup]
  exact iSup_le htruncate

theorem riesz_detects_ap : characterization := by
  intro d j p hp w hw
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  change (∃ S : WeightedComplexOperator p w, AgreesOnTests (rieszL2 j) S) ↔ IsAp p w
  exact ⟨fun ⟨S, hS⟩ => necessary j hp hw hS, sufficient j hp⟩

end FourierAN06.Weighted.RieszDetectsAp
