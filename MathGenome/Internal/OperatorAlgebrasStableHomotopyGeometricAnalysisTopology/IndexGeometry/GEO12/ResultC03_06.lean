import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_06
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Filter Real Set Polynomial
open scoped Topology NNReal
noncomputable section
namespace IndexGeometry.GEO12
namespace Tauberian

def z (x : ℝ) := exp (-x)
def test (p : ℝ[X]) (x : ℝ) := z x * p.eval (z x)
def density (α x : ℝ) := x ^ (α - 1) * z x
def J (α : ℝ) (p : ℝ[X]) :=
  ∫ x : ℝ in Ioi 0, density α x * p.eval (z x)

variable {μ : Measure ℝ≥0} {A α : ℝ}

lemma gammaInt (ha : 0 < α) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => x ^ (α - 1) * exp (-(u * x))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := α - 1) (by linarith) one_pos hu

lemma moments (hA : 0 < A) (ha : 0 < α)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x : ℝ≥0 => exp (-t * (x : ℝ))) μ)
    (hl : Tendsto (fun t : ℝ => (∫ x : ℝ≥0, exp (-t * (x : ℝ)) ∂μ) / (A * t ^ (-α)))
      (𝓝[>] 0) (𝓝 1)) (p : ℝ[X]) :
    (∀ R : ℝ, 0 < R → Integrable (fun x : ℝ≥0 => test p (x / R : ℝ)) μ) ∧
    IntegrableOn (fun x : ℝ => density α x * p.eval (z x)) (Ioi 0) ∧
    Tendsto (fun R : ℝ => Gamma α / (A * R ^ α) *
      ∫ x : ℝ≥0, test p (x / R : ℝ) ∂μ) atTop (𝓝 (J α p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [test, J, eval_add, mul_add] at *
    refine ⟨fun R hR => (hp.1 R hR).add (hq.1 R hR), hp.2.1.add hq.2.1, ?_⟩
    rw [integral_add hp.2.1 hq.2.1]
    refine (hp.2.2.add hq.2.2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [integral_add (hp.1 R hR) (hq.1 R hR), mul_add]
  | monomial n a =>
    let u : ℝ := n + 1
    have hu : 0 < u := by unfold u; positivity
    have e (x : ℝ) : test (monomial n a) x = a * exp (-(u * x)) := by
      rw [test, z, eval_monomial, ← Real.exp_nat_mul]
      unfold u
      rw [show -((n + 1 : ℝ) * x) = -x + n * -x by ring, Real.exp_add]
      ring
    have d (x : ℝ) : density α x * (monomial n a).eval (z x) =
        a * (x ^ (α - 1) * exp (-(u * x))) := by
      rw [density, mul_assoc, ← test, e]; ring
    have f (x R : ℝ) : test (monomial n a) (x / R) = a * exp (-(u / R) * x) := by
      rw [e, show -(u * (x / R)) = -(u / R) * x by ring]
    simp only [J, d, f, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hu]
    refine ⟨fun R hR => (hi _ (div_pos hu hR)).const_mul a,
      (gammaInt ha hu).const_mul a, ?_⟩
    have ht : Tendsto (fun R : ℝ => u / R) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
        (eventually_gt_atTop 0).mono fun _ h => div_pos hu h⟩
    have H := (hl.comp ht).const_mul (a * ((1 / u) ^ α * Gamma α))
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Function.comp_apply, Real.rpow_neg (div_pos hu hR).le,
      Real.div_rpow hu.le hR.le, Real.div_rpow zero_le_one hu.le, Real.one_rpow]
    have := Real.rpow_pos_of_pos hu α
    have := Real.rpow_pos_of_pos hR α
    field_simp

def δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
lemma δpos (n : ℕ) : 0 < δ n := by unfold δ; positivity
lemma δlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def c := z 1
lemma cp : 0 < c := Real.exp_pos _
lemma zp (x : ℝ) : 0 < z x := Real.exp_pos _
lemma zmem {x : ℝ} (hx : 0 ≤ x) : z x ∈ Icc (0 : ℝ) 1 :=
  ⟨(zp x).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

def ramp (d : ℝ) (n : ℕ) (y : ℝ) :=
  min 1 (max 0 ((y - c) / δ n + d)) / max y c

lemma approx (d : ℝ) :
    ∃ p : ℕ → ℝ[X], ∀ n y, y ∈ Icc (0 : ℝ) 1 →
      |(p n).eval y - ramp d n y| < δ n := by
  have H (n : ℕ) : Continuous (ramp d n) := by
    unfold ramp
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun y => (lt_of_lt_of_le cp (le_max_right y c)).ne'
  choose p hp using fun n => exists_polynomial_near_of_continuousOn 0 1 (ramp d n)
    (H n).continuousOn _ (δpos n)
  exact ⟨p, hp⟩

def cut (x : ℝ) := if x ≤ 1 then (1 : ℝ) else 0

lemma upper {n : ℕ} {p : ℝ[X]} (hp : ∀ y ∈ Icc (0 : ℝ) 1,
    |p.eval y - ramp 1 n y| < δ n) {x : ℝ} (hx : 0 ≤ x) :
    cut x ≤ test (p + C (δ n)) x := by
  rw [test, eval_add, eval_C]
  have h := (abs_lt.mp (hp _ (zmem hx))).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show ramp 1 n (z x) ≤ p.eval (z x) + δ n by linarith) (zp x).le)
  unfold cut ramp
  split_ifs with h1
  · have h2 : c ≤ z x := Real.exp_le_exp.mpr (neg_le_neg h1)
    have h3 := div_nonneg (sub_nonneg.mpr h2) (δpos n).le
    rw [max_eq_left h2, min_eq_left (le_max_of_le_right (by linarith)),
      mul_one_div, div_self (zp x).ne']
  · have := cp
    have := zp x
    positivity

lemma lower {n : ℕ} {p : ℝ[X]} (hp : ∀ y ∈ Icc (0 : ℝ) 1,
    |p.eval y - ramp 0 n y| < δ n) {x : ℝ} (hx : 0 ≤ x) :
    test (p - C (δ n)) x ≤ cut x := by
  rw [test, eval_sub, eval_C]
  have h := (abs_lt.mp (hp _ (zmem hx))).2
  refine le_trans (mul_le_mul_of_nonneg_left
    (show p.eval (z x) - δ n ≤ ramp 0 n (z x) by linarith) (zp x).le) ?_
  unfold cut ramp
  split_ifs with h1
  · have h2 : c ≤ z x := Real.exp_le_exp.mpr (neg_le_neg h1)
    rw [max_eq_left h2, mul_div_cancel₀ _ (zp x).ne']
    exact min_le_left ..
  · have h2 : z x ≤ c := Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge h1))
    rw [add_zero, max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h2) (δpos n).le)]
    simp

lemma ramp_eq {x d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hx : x ≠ 1) :
    ∀ᶠ n in atTop, z x * ramp d n (z x) = cut x := by
  unfold ramp cut
  rcases hx.lt_or_gt with h|h
  · have h2 : c < z x := Real.exp_lt_exp.mpr (neg_lt_neg h)
    filter_upwards [δlim.eventually (gt_mem_nhds (sub_pos.mpr h2))] with n hn
    have h3 := (one_lt_div (δpos n)).mpr hn
    rw [ite_eq_left h.le, max_eq_left h2.le, min_eq_left (le_max_of_le_right (by linarith)),
      mul_one_div, div_self (zp x).ne']
  · have h2 : z x < c := Real.exp_lt_exp.mpr (neg_lt_neg h)
    filter_upwards [δlim.eventually (gt_mem_nhds (sub_pos.mpr h2))] with n hn
    have h3 : (z x - c) / δ n ≤ -1 := (div_le_iff₀ (δpos n)).mpr (by linarith)
    rw [ite_eq_right h.not_ge, max_eq_left (show (z x - c) / δ n + d ≤ 0 by linarith)]
    simp

lemma cut_integral (ha : 0 < α) :
    (∫ x : ℝ in Ioi 0, x ^ (α - 1) * cut x) = 1 / α := by
  have e : (fun x : ℝ => x ^ (α - 1) * cut x) =
      (Iic (1 : ℝ)).indicator (fun x => x ^ (α - 1)) := by
    ext x
    simp [indicator, cut]
  rw [e, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne',
    Real.one_rpow, sub_zero]

lemma converge (ha : 0 < α) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (p : ℕ → ℝ[X]) (hp : ∀ n y, y ∈ Icc (0 : ℝ) 1 →
      |(p n).eval y - ramp d n y| ≤ 2 * δ n) :
    Tendsto (fun n => J α (p n)) atTop (𝓝 (1 / α)) := by
  rw [← cut_integral ha]
  unfold J
  apply tendsto_integral_of_dominated_convergence
    (fun x => density α x * (1 / c + 2))
  · intro n
    unfold density z
    exact (by fun_prop : Measurable (fun x : ℝ =>
      x ^ (α - 1) * exp (-x) * (p n).eval (exp (-x)))).aestronglyMeasurable
  · have H : Integrable (density α) (volume.restrict (Ioi 0)) := by
      unfold density z
      simpa only [density, z, one_mul, IntegrableOn] using gammaInt ha one_pos
    exact H.mul_const _
  · intro n
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    change 0 < x at hx
    have hdens : 0 ≤ density α x := mul_nonneg (by positivity) (zp x).le
    rw [norm_mul, Real.norm_of_nonneg hdens, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hdens
    have h0 : 0 ≤ ramp d n (z x) := by
      unfold ramp
      have := cp
      positivity
    have h1 : ramp d n (z x) ≤ 1 / c :=
      div_le_div₀ zero_le_one (min_le_left ..) cp (le_max_right ..)
    have h2 : δ n ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp)
    obtain ⟨h3,h4⟩ := abs_le.mp (hp n _ (zmem hx.le))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hne : ∀ᵐ x : ℝ, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))),
      ae_restrict_of_ae hne] with x hx hne'
    change 0 < x at hx
    have H : Tendsto (fun n => (p n).eval (z x) - ramp d n (z x)) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [Real.dist_eq, sub_zero]
      exact squeeze_zero (fun _ => abs_nonneg _) (fun n => hp n _ (zmem hx.le))
        (by simpa using δlim.const_mul 2)
    have H' := (H.const_mul (density α x)).add_const (x ^ (α - 1) * cut x)
    rw [mul_zero, zero_add] at H'
    refine H'.congr' ?_
    filter_upwards [ramp_eq hd hd' hne'] with n hn
    rw [← hn, density]
    ring

lemma cut_mass [IsLocallyFiniteMeasure μ] {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : ℝ≥0 => cut (x / R : ℝ)) μ ∧
    (∫ x : ℝ≥0, cut (x / R : ℝ) ∂μ) = μ.real {x : ℝ≥0 | (x : ℝ) ≤ R} := by
  have e : (fun x : ℝ≥0 => cut (x / R : ℝ)) =
      {x : ℝ≥0 | (x : ℝ) ≤ R}.indicator (1 : ℝ≥0 → ℝ) := by
    ext x
    simp [cut, div_le_one hR, indicator]
  have hm : MeasurableSet {x : ℝ≥0 | (x : ℝ) ≤ R} :=
    measurableSet_le NNReal.continuous_coe.measurable measurable_const
  rw [e, integral_indicator_one hm, integrable_indicator_iff hm]
  refine ⟨integrableOn_const ?_, rfl⟩
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) (isCompact_Icc (a := 0) (b := R.toNNReal)).measure_lt_top
  intro x hx
  exact ⟨bot_le, NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ hR.le])⟩

end Tauberian
open Tauberian

theorem laplaceTauberian : LaplaceTauberianStatement := by
  intro μ _ A α hA ha hi hl
  have hg := Real.Gamma_pos_of_pos ha
  have H : Tendsto (fun R : ℝ => Gamma α / (A * R ^ α) *
      μ.real {x : ℝ≥0 | (x : ℝ) ≤ R}) atTop (𝓝 (1 / α)) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨p,hp⟩ := approx 0
      let q (n : ℕ) := p n - C (δ n)
      have Hq := converge ha le_rfl zero_le_one q (by
        intro n y hy
        simp only [q, eval_sub, eval_C]
        obtain ⟨h1,h2⟩ := abs_lt.mp (hp n y hy)
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨n, hn⟩ := (Hq.eventually (lt_mem_nhds hb)).exists
      obtain ⟨hint, _, ht⟩ := moments hA ha hi hl (q n)
      filter_upwards [ht.eventually (lt_mem_nhds hn), eventually_gt_atTop (0 : ℝ)] with R h hR
      refine lt_of_lt_of_le h (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← (cut_mass (μ := μ) hR).2]
      exact integral_mono (hint R hR) (cut_mass hR).1 fun x =>
        lower (hp n) (div_nonneg x.property hR.le)
    · intro b hb
      obtain ⟨p,hp⟩ := approx 1
      let q (n : ℕ) := p n + C (δ n)
      have Hq := converge ha zero_le_one le_rfl q (by
        intro n y hy
        simp only [q, eval_add, eval_C]
        obtain ⟨h1,h2⟩ := abs_lt.mp (hp n y hy)
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨n, hn⟩ := (Hq.eventually (gt_mem_nhds hb)).exists
      obtain ⟨hint, _, ht⟩ := moments hA ha hi hl (q n)
      filter_upwards [ht.eventually (gt_mem_nhds hn), eventually_gt_atTop (0 : ℝ)] with R h hR
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
      rw [← (cut_mass (μ := μ) hR).2]
      exact integral_mono (cut_mass hR).1 (hint R hR) fun x =>
        upper (hp n) (div_nonneg x.property hR.le)
  have H' := H.const_mul α
  rw [mul_one_div, div_self ha.ne'] at H'
  refine H'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.Gamma_add_one ha.ne']
  field_simp

end IndexGeometry.GEO12
