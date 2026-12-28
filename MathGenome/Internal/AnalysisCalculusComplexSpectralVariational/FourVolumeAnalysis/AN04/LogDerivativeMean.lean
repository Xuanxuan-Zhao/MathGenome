import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LogDerivativePointwise
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LogDerivativeMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set Filter MeasureTheory Real D12Complex D12Complex.LocalQuotientsArithmetic
open scoped Topology
namespace FourVolumeAnalysis.Nevanlinna

private def major (t : ℝ) := √π * (√|t|)⁻¹

private lemma majorInt : IntervalIntegrable major volume (-π) π := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
    (r := -(1 / 2 : ℝ)) (by norm_num)
  have hp : IntervalIntegrable major volume 0 π := by
    refine IntervalIntegrable.congr ?_ (hi.const_mul (√π))
    intro t ht
    rw [uIoc_of_le pi_pos.le] at ht
    simp only [major, abs_of_pos ht.1, sqrt_eq_rpow, rpow_neg ht.1.le]
  have hn := (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hp
  have he : (fun x => major (-x)) = major := by funext x; simp [major]
  rw [he, neg_zero] at hn
  exact hn.symm.trans hp

private lemma chord {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ π) (a : ℂ) :
    r * (|t| / π) ≤ ‖circleMap 0 r (t + a.arg) - a‖ := by
  let z := circleMap 0 r (t + a.arg)
  let w := circleMap 0 r a.arg
  have e : z - w = (Complex.exp (Complex.I * t) - 1) * w := by
    simp only [z, w, circleMap_zero, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_comm Complex.I (t : ℂ)]
    ring
  have nw : ‖w‖ = r := (norm_circleMap_zero _ _).trans (abs_of_pos hr)
  have d : ‖z - w‖ = 2 * |sin (t / 2)| * r := by
    rw [e, norm_mul, nw, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have v : ‖a - w‖ ≤ ‖z - a‖ := by
    have ea : a - w = ((‖a‖ : ℂ) - r) * Complex.exp (a.arg * Complex.I) := by
      rw [sub_mul, Complex.norm_mul_exp_arg_mul_I]
      rw [show w = _ from circleMap_zero r a.arg]
    rw [ea, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have nz : ‖z‖ = r := (norm_circleMap_zero _ _).trans (abs_of_pos hr)
    simpa only [nz] using abs_norm_sub_norm_le z a
  have hs := mul_abs_le_abs_sin (x := t / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2 / π * (|t| / 2) = |t| / π by ring] at hs
  change _ ≤ ‖z - a‖
  nlinarith [norm_sub_le_norm_sub_add_norm_sub z a w, mul_le_mul_of_nonneg_left hs hr.le]


private def K := max 1 ((2 * π)⁻¹ * ∫ t in -π..π, major t)

private lemma angular (r : ℝ) (hr : 0 < r) (a : ℂ) :
    CircleIntegrable (fun z => (√‖z - a‖)⁻¹) 0 r ∧
    circleAverage (fun z => (√‖z - a‖)⁻¹) 0 r ≤ K * (√r)⁻¹ := by
  let f := fun t => (√‖circleMap 0 r t - a‖)⁻¹
  let g := fun t => f (t + a.arg)
  let b := fun t => (√r)⁻¹ * major t
  have hi : IntervalIntegrable b volume (-π) π := majorInt.const_mul _
  have hle (t : ℝ) (ht : t ∈ Icc (-π) π) (hn : t ≠ 0) : g t ≤ b t := by
    have he : b t = (√(r * (|t| / π)))⁻¹ := by
      rw [sqrt_mul hr.le, sqrt_div (abs_nonneg _)]
      unfold b major
      simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
      ring
    rw [he]
    simpa only [one_div, g, f] using one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (chord hr (abs_le.mpr ht) a))
  have hp : -π ≤ π := by linarith [pi_pos]
  have hg : IntervalIntegrable g volume (-π) π := by
    refine hi.mono_fun (by unfold g f; fun_prop) ?_
    rw [uIoc_of_le hp]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ne _ 0] with t ht hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g t by unfold g f; positivity),
      abs_of_nonneg (show 0 ≤ b t by unfold b major; positivity)]
    exact hle t (Ioc_subset_Icc_self ht) hn
  have per : Function.Periodic f (2 * π) := fun t => by
    simp only [f, periodic_circleMap 0 r t]
  have e : -π + a.arg + 2 * π = π + a.arg := by ring
  constructor
  · have hx := hg.comp_sub_right a.arg
    simp only [g, sub_add_cancel] at hx
    have he := per.intervalIntegrable_iff (t₁ := -π + a.arg) (t₂ := 0)
    rw [e, zero_add] at he
    exact he.mp hx
  · have h := intervalIntegral.integral_mono_ae_restrict hp hg hi (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne _ 0] with t ht hn
      exact hle t ht hn)
    have he := per.intervalIntegral_add_eq 0 (-π + a.arg)
    rw [zero_add, e] at he
    change (∫ t in -π..π, f (t + a.arg)) ≤ ∫ t in -π..π, (√r)⁻¹ * major t at h
    rw [intervalIntegral.integral_comp_add_right, ← he, intervalIntegral.integral_const_mul] at h
    rw [circleAverage_def, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 * π)⁻¹)).trans ?_
    rw [mul_comm (√r)⁻¹, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


private lemma rootAdd (x y : ℝ) : √(x + y) ≤ √x + √y := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [(sqrt_le_iff.mp (le_refl (√x))).2, (sqrt_le_iff.mp (le_refl (√y))).2,
    mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]

private lemma rootSum (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) (d : ℝ) :
    √(∑ a ∈ s, (m a : ℝ) * (1 / ‖z - a‖ + 1 / d)) ≤
    ∑ a ∈ s, (m a : ℝ) * ((√‖z - a‖)⁻¹ + (√d)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (rootAdd _ _).trans (add_le_add ?_ ih)
    rw [sqrt_mul (by positivity)]
    have hm : √(m a : ℝ) ≤ m a := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact_mod_cast (show m a ≤ m a ^ 2 by nlinarith)
    refine mul_le_mul hm ?_ (by positivity) (by positivity)
    simpa only [one_div, sqrt_inv] using rootAdd (1 / ‖z - a‖) (1 / d)

private lemma tangent {x y B : ℝ} (hx : 0 ≤ x) (hy : 1 + √x ≤ y) (hb : 0 < B) :
    posLog x ≤ 2 * (log B - 1 + B⁻¹ * y) := by
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hl : log y ≤ log B - 1 + B⁻¹ * y := by
    have h := log_le_sub_one_of_pos (div_pos yp hb)
    rw [log_div yp.ne' hb.ne', div_eq_mul_inv, mul_comm y] at h
    linarith
  refine le_trans (b := 2 * log y) ?_ (by linarith)
  have h1 : 1 ≤ y := by linarith [sqrt_nonneg x]
  apply max_le (mul_nonneg (by norm_num) (log_nonneg h1))
  rcases hx.eq_or_lt with e | hp
  · rw [← e, log_zero]
    exact mul_nonneg (by norm_num) (log_nonneg h1)
  have h := log_le_log hp (show x ≤ y ^ 2 by nlinarith [sqrt_nonneg x, sq_sqrt hx])
  simpa [log_pow] using h


private lemma meanTangent {r B : ℝ} (hr : 0 < r) (hb : 0 < B) {x y : ℂ → ℝ}
    (hx : CircleIntegrable (fun z => posLog (x z)) 0 r)
    (hy : CircleIntegrable y 0 r) (hB : circleAverage y 0 r ≤ B)
    (hle : ∀ᶠ z in codiscreteWithin (Metric.sphere 0 |r|), 0 ≤ x z ∧ 1 + √(x z) ≤ y z) :
    circleAverage (fun z => posLog (x z)) 0 r ≤ 2 * log B := by
  let c := fun _ : ℂ => log B - 1
  let u := (2 : ℝ) • (c + B⁻¹ • y)
  have hc : CircleIntegrable c 0 r := circleIntegrable_const _ _ _
  have hu : CircleIntegrable u 0 r := (hc.add (hy.const_smul (a := B⁻¹))).const_smul
  have he : (fun z => posLog (x z)) =ᶠ[codiscreteWithin (Metric.sphere 0 |r|)]
      (fun z => min (posLog (x z)) (u z)) := by
    filter_upwards [hle] with z hz
    exact (min_eq_left (show posLog (x z) ≤ u z from tangent hz.1 hz.2 hb)).symm
  rw [circleAverage_congr_codiscreteWithin he hr.ne']
  refine (circleAverage_mono (hx.congr_codiscreteWithin he) hu (fun _ _ => min_le_right _ _)).trans ?_
  unfold u
  rw [circleAverage_smul, circleAverage_add hc (hy.const_smul (a := B⁻¹)), circleAverage_smul,
    show circleAverage c 0 r = _ from circleAverage_const (log B - 1) 0 r, smul_eq_mul, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hb.le)
  rw [inv_mul_cancel₀ hb.ne'] at h
  linarith

private def summand (m : ℂ → ℕ) (d : ℝ) (a : ℂ) : ℂ → ℝ :=
  (m a : ℝ) • ((fun z => (√‖z - a‖)⁻¹) + fun _ => (√d)⁻¹)

private lemma sumMean (m : ℂ → ℕ) (s : Finset ℂ) (d : ℝ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (∑ a ∈ s, summand m d a) 0 r ∧
    circleAverage (∑ a ∈ s, summand m d a) 0 r ≤
      (↑(∑ a ∈ s, m a) : ℝ) * (K * (√r)⁻¹ + (√d)⁻¹) := by
  have hi (a : ℂ) (_ : a ∈ s) : CircleIntegrable (summand m d a) 0 r :=
    ((angular r hr a).1.add (circleIntegrable_const _ _ _)).const_smul
  refine ⟨CircleIntegrable.sum s hi, ?_⟩
  rw [circleAverage_sum hi, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold summand
  rw [circleAverage_smul, circleAverage_add (angular r hr a).1 (circleIntegrable_const _ _ _),
    circleAverage_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (angular r hr a).2 _) (by positivity)


private lemma quotient (F : Map) (h : ScalarMeromorphicOn univ F) :
    ScalarMeromorphicOn univ (meromorphicDiv (derivative F) F) ∧
    scalarFinitePart (meromorphicDiv (derivative F) F) =ᶠ[codiscrete ℂ]
      deriv (scalarFinitePart F) / scalarFinitePart F := by
  have hf : MeromorphicOn (scalarFinitePart F) univ := scalar_meromorphicAt univ F h
  have hd : ScalarMeromorphicOn univ (derivative F) :=
    scalarMeromorphicOn_fill univ isOpen_univ _ hf.deriv
  have hq := (show MeromorphicOn (scalarFinitePart (derivative F)) univ from
    scalar_meromorphicAt univ _ hd).div hf
  refine ⟨scalarMeromorphicOn_fill univ isOpen_univ _ hq, ?_⟩
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro z
  filter_upwards [finitePart_fill_germ (hq z trivial), finitePart_fill_germ (hf.deriv z trivial)]
    with w hw hw'
  change scalarFinitePart (fill (scalarFinitePart (derivative F) / scalarFinitePart F)) w = _
  rw [hw, Pi.div_apply, Pi.div_apply]
  exact congrArg (fun b => b / scalarFinitePart F w) hw'

theorem logDerivativeMean :
  ∃ C : ℝ, 0 < C ∧
    (∀ r : ℝ, 0 < r → ∀ a : ℂ,
      CircleIntegrable (fun z => (√‖z - a‖)⁻¹) 0 r ∧
      circleAverage (fun z => (√‖z - a‖)⁻¹) 0 r ≤ C * (√r)⁻¹) ∧
    ∀ (F : Map), NonzeroMap F → ∀ r R : ℝ, 1 ≤ r → r < R →
    (∀ w : ℂ, ‖w‖ = R → F w ≠ sphereFinite 0 ∧ F w ≠ sphereInfty) →
    ∀ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)) →
    proximity (meromorphicDiv (derivative F) F) r ≤
      2 * Real.log (1 + √(2 * R / (R - r)^2 * (proximity F R + proximity (meromorphicInv F) R)) +
        (↑(∑ a ∈ S, (multiplicity F (sphereFinite 0) a + multiplicity F sphereInfty a)) : ℝ) *
          (C * (√r)⁻¹ + (√(R - r))⁻¹)) := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K, hk, angular, ?_⟩
  intro F hF r R hr hR hb S hs
  have hp : 0 < r := zero_lt_one.trans_le hr
  let m := fun a => multiplicity F (sphereFinite 0) a + multiplicity F sphereInfty a
  let A := 2 * R / (R - r)^2 * (proximity F R + proximity (meromorphicInv F) R)
  let c := fun _ : ℂ => 1 + √A
  let y := c + ∑ a ∈ S, summand m (R - r) a
  let B := 1 + √A + (↑(∑ a ∈ S, m a) : ℝ) * (K * (√r)⁻¹ + (√(R - r))⁻¹)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨hi, hu⟩ := sumMean m S (R - r) hp
  have hc : CircleIntegrable c 0 r := circleIntegrable_const _ _ _
  have hu' : circleAverage y 0 r ≤ B := by
    unfold y B
    rw [circleAverage_add hc hi, show circleAverage c 0 r = _ from circleAverage_const (1 + √A) 0 r]
    exact add_le_add_right hu _
  obtain ⟨hq, he⟩ := quotient F hF.1
  refine meanTangent hp hB (integrable _ hq r).2 (hc.add hi) hu' ?_
  have he' := he.filter_mono ((codiscreteWithin_le_codiscrete_inf_principal
    (Metric.sphere (0 : ℂ) |r|)).trans inf_le_left)
  filter_upwards [he', self_mem_codiscreteWithin _, compl_finite_mem_codiscreteWithin S.finite_toSet]
    with z hz hz' hzs
  refine ⟨norm_nonneg _, ?_⟩
  have hn : ‖z‖ = r := by simpa [Metric.mem_sphere, abs_of_pos hp] using hz'
  have ha : ¬(F z = sphereFinite 0 ∨ F z = sphereInfty) :=
    fun h => hzs ((hs z).mpr ⟨hn.trans_lt hR, h⟩)
  have bound := logDerivativePointwise F hF r R hr hR hb S hs z hn
    (fun h => ha (.inl h)) (fun h => ha (.inr h))
  rw [hz, Pi.div_apply]
  have hroot := (sqrt_le_sqrt bound).trans (rootAdd _ _)
  have hsum := hroot.trans (add_le_add_right (rootSum S m z (R - r)) (√A))
  simpa only [c, Pi.add_apply, Finset.sum_apply, summand, Pi.smul_apply, smul_eq_mul,
    add_assoc] using add_le_add_right hsum 1

end FourVolumeAnalysis.Nevanlinna

