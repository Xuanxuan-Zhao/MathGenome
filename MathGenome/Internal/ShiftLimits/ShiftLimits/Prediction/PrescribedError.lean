import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.PrescribedError
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.MovingSigns
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PrimeFlow
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.ShiftLimits.ShiftLimits.Examples.ResidueTwist
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.SharedSignLaw
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace ShiftLimits.PrescribedError

open MovingSigns

noncomputable section

open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
open private phase_scaled mean_mul_const from MathGenome.Internal.ShiftLimits.ShiftLimits.Examples.ResidueTwist
open private norm_prod_sub_le norm_divisorMoment divisorMoment_periodic
  mean_norm_sub_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.MovingSigns

private abbrev Test := Σ H : Finset ℤ, H → ℤ

private def sites (T : Test) : Finset ℤ := T.1
private def exponent (T : Test) (h : ℤ) : ℤ := if hh : h ∈ T.1 then T.2 ⟨h, hh⟩ else 0
private def total (T : Test) : ℤ := ∑ h ∈ sites T, exponent T h
private def oddSites (T : Test) : Finset ℤ := (sites T).filter (fun h ↦ exponent T h % 2 = 1)
private def samples (T : Test) (f : Phase) (n : ℕ) : ℂ :=
  MomentsSpec.circleMonomial (sites T) (exponent T) (fun h ↦ f.circleExtend ((n : ℤ) + h))

private theorem norm_samples (T : Test) (f : Phase) (n : ℕ) : ‖samples T f n‖ = 1 := by
  simp [samples, MomentsSpec.circleMonomial, norm_prod, norm_zpow]

private theorem moment_empirical (T : Test) (f : Phase) (N : ℕ+) :
    MomentsSpec.processMoment (ProcessSpec.empiricalLaw f.circleExtend N) (sites T) (exponent T) =
      Phase.mean N (samples T f) := by
  have hc : Continuous (MomentsSpec.circleMonomial (sites T) (exponent T) :
      ProcessSpec.Path Circle → ℂ) := by
    unfold MomentsSpec.circleMonomial
    simp_rw [← Circle.coe_zpow]
    exact continuous_finsetProd _ fun h _ ↦
      continuous_subtype_val.comp ((continuous_apply h).zpow (exponent T h))
  change (∫ x, MomentsSpec.circleMonomial (sites T) (exponent T) x
    ∂((ProcessSpec.uniformPrefix N : Measure ℕ).map (ProcessSpec.shiftedRow f.circleExtend))) = _
  rw [integral_map (measurable_shiftedRow _).aemeasurable hc.aestronglyMeasurable,
    integral_uniformPrefix]
  simp [samples, Phase.mean, Complex.real_smul, div_eq_mul_inv, mul_comm]
  rfl

private theorem sign_fourier (c : Set.Ioo (0 : ℝ) 1) (a : ℤ) :
    MomentsSpec.fourierMoment (SharedSignLawSpec.biasedSignLaw c) a =
      if a % 2 = 1 then ((c : ℝ) : ℂ) else (1 : ℂ) := by
  let q : Set.Icc (0 : ℝ) 1 := ⟨(1 + (c : ℝ)) / 2, by
    exact ⟨by linarith [c.property.1], by linarith [c.property.2]⟩⟩
  change (∫ z, (z : ℂ) ^ a ∂bernoulliMeasure (1 : Circle) (-1) q) = _
  rw [integral_bernoulliMeasure]
  change ((1 + (c : ℝ)) / 2) • (((1 : Circle) : ℂ) ^ a) +
    (1 - (1 + (c : ℝ)) / 2) • (((-1 : Circle) : ℂ) ^ a) = _
  simp only [Circle.coe_one, Circle.coe_neg, one_zpow, Complex.real_smul]
  have he : (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a % 2) := by
    have hh : (-(1 : Circle)) ^ (2 : ℕ) = 1 := by
      apply Subtype.ext
      norm_num
    have hmod : (-(1 : Circle)) ^ a = (-(1 : Circle)) ^ (a % (2 : ℤ)) :=
      zpow_eq_zpow_emod' (n := 2) a hh
    have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hmod
    change (↑((-(1 : Circle)) ^ a) : ℂ) = (↑((-(1 : Circle)) ^ (a % (2 : ℤ))) : ℂ) at hcoe
    rw [Circle.coe_zpow, Circle.coe_zpow, Circle.coe_neg, Circle.coe_one] at hcoe
    exact hcoe
  rw [he]
  have hh : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hh with hh | hh
  all_goals simp [hh]
  all_goals ring

private theorem haar_fourier (a : ℤ) :
    MomentsSpec.fourierMoment ProcessSpec.circleHaar a = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · simp [MomentsSpec.fourierMoment, ha]
  · let z := Circle.exp (Real.pi / (a : ℝ))
    let : (ProcessSpec.circleHaar : Measure Circle).IsMulLeftInvariant := by
      change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
      unfold OrdinaryV89.AffineRecords.circleLaw
      infer_instance
    have hz : (z : ℂ) ^ a = -1 := by
      rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul]
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      rw [mul_div_cancel₀ _ ha']
      simp
    have he := integral_mul_left_eq_self (μ := (ProcessSpec.circleHaar : Measure Circle))
      (fun x : Circle ↦ (x : ℂ) ^ a) z
    simp only [Circle.coe_mul, mul_zpow, integral_const_mul, hz] at he
    change _ = (0 : ℂ)
    unfold MomentsSpec.fourierMoment
    linear_combination -he / 2

private theorem pow_sum {ι : Type*} (S : Finset ι) (e : ι → ℤ) (v : ℂ) (hv : v ≠ 0) :
    v ^ (∑ i ∈ S, e i) = ∏ i ∈ S, v ^ e i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hv, ih]

private theorem shared_moment (c : Set.Ioo (0 : ℝ) 1) (T : Test) :
    MomentsSpec.processMoment (SharedSignLawSpec.sharedSignLaw c) (sites T) (exponent T) =
      if total T = 0 then (c : ℂ) ^ (oddSites T).card else 0 := by
  classical
  let m := MomentsSpec.circleMonomial (sites T) (exponent T) (ι := ℤ)
  have hm : Continuous m := by
    change Continuous (fun x : ℤ → Circle ↦ ∏ i ∈ sites T, (x i : ℂ) ^ exponent T i)
    simp_rw [← Circle.coe_zpow]
    exact continuous_finsetProd _ fun h _ ↦
      continuous_subtype_val.comp ((continuous_apply h).zpow (exponent T h))
  have hconst : Measurable (fun (v : Circle) (_ : ℤ) ↦ v) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  change (∫ x, m x ∂((productRealization (constantPhaseLaw ProcessSpec.circleHaar)
    (biasedSignLaw c)).toMeasure.map multiplyPaths)) = _
  rw [integral_map measurable_multiplyPaths.aemeasurable hm.aestronglyMeasurable]
  have point (p : ProcessSpec.Path Circle × ProcessSpec.Path Circle) :
      m (multiplyPaths p) = m p.1 * m p.2 := by
    change (∏ i ∈ sites T, ((p.1 i * p.2 i : Circle) : ℂ) ^ exponent T i) = _
    simp [m, MomentsSpec.circleMonomial, mul_zpow, Finset.prod_mul_distrib]
  simp_rw [point]
  change (∫ p, m p.1 * m p.2 ∂((constantPhaseLaw ProcessSpec.circleHaar).toMeasure.prod
    (ProcessSpec.iid (biasedSignLaw c)).toMeasure)) = _
  rw [integral_prod_mul]
  change (∫ x, m x ∂(ProcessSpec.circleHaar.toMeasure.map (fun v _ ↦ v))) *
    MomentsSpec.processMoment (ProcessSpec.iid (biasedSignLaw c)) (sites T) (exponent T) = _
  rw [integral_map hconst.aemeasurable hm.aestronglyMeasurable]
  have hid (v : Circle) : m (fun _ ↦ v) = (v : ℂ) ^ total T := by
    exact (pow_sum _ _ _ (Circle.coe_ne_zero v)).symm
  simp_rw [hid]
  change MomentsSpec.fourierMoment ProcessSpec.circleHaar (total T) * _ = _
  have hi := (processLaw_eq_iid_iff_moments (iid (biasedSignLaw c)) (biasedSignLaw c)).mp
    rfl (sites T) (exponent T)
  rw [haar_fourier, show MomentsSpec.processMoment (ProcessSpec.iid (biasedSignLaw c))
    (sites T) (exponent T) = _ from hi]
  split_ifs <;> simp [sign_fourier, ← Finset.prod_filter, oddSites]

open private norm_pow_sub_pow from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost
open private signPhase_sq period_pos range_sum_zmod from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.MovingSigns

private theorem norm_zpow_sub (x y : Circle) (e : ℤ) :
    ‖(x : ℂ) ^ e - (y : ℂ) ^ e‖ ≤ (e.natAbs : ℝ) * ‖(x : ℂ) - (y : ℂ)‖ := by
  cases e with
  | ofNat k =>
      simpa using norm_pow_sub_pow (x : ℂ) (y : ℂ) (Circle.norm_coe x) (Circle.norm_coe y) k
  | negSucc k =>
      have h : ‖(↑x⁻¹ : ℂ) - (↑y⁻¹ : ℂ)‖ = ‖(x : ℂ) - (y : ℂ)‖ := by
        rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, ← map_sub, Complex.norm_conj]
      simpa [zpow_negSucc, ← inv_pow, ← Circle.coe_inv, h] using
        norm_pow_sub_pow (↑x⁻¹ : ℂ) (↑y⁻¹ : ℂ) (Circle.norm_coe x⁻¹)
          (Circle.norm_coe y⁻¹) (k + 1)

private theorem shifted_twist (t : ℝ) (h : ℤ) :
    Tendsto (fun N ↦ ValuationCostSpec.average N (fun n ↦
      ‖((Phase.twist t).circleExtend ((n : ℤ) + h) : ℂ) - (Phase.twist t n : ℂ)‖))
      atTop (𝓝 0) := by
  have hb := tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun N ↦ by
    unfold ValuationCostSpec.average; positivity) ?_
    (by simpa using (ResidueTwist.shiftedMeanError t h).add hb)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [ValuationCostSpec.average, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (‖(Phase.twist t).zeroExtend ((n : ℤ) + h) -
        (Phase.twist t).toArithmeticSequence n‖ + if n ≤ h.natAbs then 1 else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hp : 0 < (n : ℤ) + h
      · rw [Phase.zeroExtend_of_pos _ hp]
        exact le_add_of_nonneg_right (by split <;> norm_num)
      · rw [Phase.circleExtend_of_nonpos _ (le_of_not_gt hp),
          Phase.zeroExtend_of_nonpos _ (le_of_not_gt hp)]
        have hn' : n ≤ h.natAbs := by omega
        simpa [hn', add_comm] using norm_sub_le (1 : ℂ) (Phase.twist t n : ℂ)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      apply add_le_add_right
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (show ((Finset.Icc 1 N).filter (· ≤ h.natAbs)).card ≤ h.natAbs from
        (Finset.card_le_card (t := Finset.Icc 1 h.natAbs) (fun n hn ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
            (Finset.mem_filter.mp hn).2⟩)).trans_eq (by simp))

private def oddShift (T : Test) (i : Fin (oddSites T).card) : ℤ :=
  ((oddSites T).equivFin.symm i).val

private theorem oddShift_injective (T : Test) : Function.Injective (oddShift T) :=
  fun _ _ h ↦ (oddSites T).equivFin.symm.injective (Subtype.ext h)

private def periodicTest (T : Test) (B : Finset ℕ) (n : ℕ) : ℂ :=
  divisorMoment B (oddShift T) (n : ℤ)

private def periodMean (T : Test) (B : Finset ℕ) : ℂ :=
  (∑ n ∈ Finset.range (period B), periodicTest T B n) / (period B : ℂ)

private theorem sign_samples (T : Test) (B : Finset ℕ) (n : ℕ) :
    samples T (signPhase B) n = signMoment B (oddShift T) (fun _ ↦ 1) n := by
  classical
  unfold samples MomentsSpec.circleMonomial signMoment
  simp only [zpow_one]
  let f (i : ℤ) : ℂ := (signPhase B).circleExtend ((n : ℤ) + i)
  change _ = ∏ i, f ((oddSites T).equivFin.symm i).val
  rw [Fintype.prod_equiv (oddSites T).equivFin.symm _ (fun i ↦ f i.val) (fun _ ↦ rfl),
    Finset.prod_coe_sort]
  unfold oddSites
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  let z := (signPhase B).circleExtend ((n : ℤ) + h)
  change (z : ℂ) ^ exponent T h = _
  rw [← Circle.coe_zpow, zpow_eq_zpow_emod' _ (show z ^ (2 : ℕ) = 1 from signPhase_sq B _)]
  have hh : exponent T h % 2 = 0 ∨ exponent T h % 2 = 1 := by omega
  rcases hh with hh | hh <;> simp [hh, z, f]

/-- Apply the normalized twist asymptotic separately to each residue class. -/
private theorem mean_periodic_twist (T : Test) (B : Finset ℕ)
    (hp : ∀ p ∈ B, p.Prime) (t : ℝ) :
    Tendsto (fun N ↦
      Phase.mean N (fun n ↦ periodicTest T B n * ResidueTwistSpec.phase t n) -
      periodMean T B / ResidueTwistSpec.denominator t * ResidueTwistSpec.phase t N)
      atTop (𝓝 0) := by
  classical
  let d := period B
  have hd : 0 < d := period_pos B hp
  let : NeZero d := ⟨hd.ne'⟩
  let w (a : ZMod d) := periodicTest T B a.val
  let p := ResidueTwistSpec.phase t
  have he (n : ℕ) : periodicTest T B n = w (n : ZMod d) := by
    change periodicTest T B n = periodicTest T B (n : ZMod d).val
    rw [show (n : ZMod d).val = n % d from ZMod.val_natCast d n]
    exact ((divisorMoment_periodic B (oddShift T)).map_mod_nat n).symm
  have ht := tendsto_finsetSum (s := (Finset.univ : Finset (ZMod d)))
    (fun a _ ↦ (tendsto_const_nhds (x := w a)).mul (ResidueTwist.residueLimit d hd a t))
  have hsum (N : ℕ) :
      (∑ a : ZMod d, w a * Phase.mean N
        (fun n ↦ if (n : ZMod d) = a then p ((n : ℝ) / N) else 0)) =
      Phase.mean N (fun n ↦ periodicTest T B n * p ((n : ℝ) / N)) := by
    simp only [Phase.mean, Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.sum_eq_single (n : ZMod d)]
    · simp [he n]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have hlim :
      (∑ a : ZMod d, w a * (1 / ((d : ℂ) * ResidueTwistSpec.denominator t))) =
        periodMean T B / ResidueTwistSpec.denominator t := by
    rw [← Finset.sum_mul, ← range_sum_zmod w]
    simp_rw [← he]
    change _ = (∑ n ∈ Finset.range d, periodicTest T B n) / (d : ℂ) / _
    rw [div_div, mul_one_div]
  change Tendsto (fun N ↦ ∑ a : ZMod d, w a * Phase.mean N (fun n ↦
    if (n : ZMod d) = a then p ((n : ℝ) / N) else 0)) atTop (𝓝 _) at ht
  simp_rw [hsum, hlim] at ht
  have hz := ht.sub_const (periodMean T B / ResidueTwistSpec.denominator t)
  rw [sub_self] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hz' := hz.norm
  rw [norm_zero] at hz'
  refine hz'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  nth_rw 1 [← mul_one ‖_‖]
  rw [← show ‖p N‖ = 1 from Circle.norm_coe _, ← norm_mul, sub_mul, ← mean_mul_const]
  have heval : Phase.mean N (fun n ↦ periodicTest T B n * p ((n : ℝ) / N) * p N) =
      Phase.mean N (fun n ↦ periodicTest T B n * p n) := by
    unfold Phase.mean
    congr 1
    exact Finset.sum_congr rfl fun n hn ↦ by
      change periodicTest T B n * p ((n : ℝ) / N) * p N = periodicTest T B n * p n
      rw [mul_assoc]
      exact congrArg (periodicTest T B n * ·)
        (phase_scaled (by have := (Finset.mem_Icc.mp hn).1; omega) hN t)
  rw [heval]


private theorem average_weighted_le {ι : Type*} (N : ℕ) (S : Finset ι)
    (f : ℕ → ℝ) (w : ι → ℝ) (v : ι → ℕ → ℝ)
    (hf : ∀ n ∈ Finset.Icc 1 N, f n ≤ ∑ p ∈ S, w p * v p n) :
    ValuationCostSpec.average N f ≤ ∑ p ∈ S, w p * ValuationCostSpec.average N (v p) := by
  unfold ValuationCostSpec.average
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hf) (by positivity)

private theorem freeze_twist (T : Test) (B : Finset ℕ) (t : ℝ) :
    Tendsto (fun N ↦ ‖Phase.mean N (samples T (Phase.twist t * signPhase B)) -
      Phase.mean N (fun n ↦ samples T (signPhase B) n *
        ResidueTwistSpec.phase ((total T : ℝ) * t) n)‖) atTop (𝓝 0) := by
  let a := Phase.twist t
  let g := signPhase B
  let e := exponent T
  have hphase (n : ℕ) :
      (a n : ℂ) ^ total T = ResidueTwistSpec.phase ((total T : ℝ) * t) n := by
    rw [← Circle.coe_zpow]
    change (↑(Circle.exp (t * Real.log (n : ℝ)) ^ total T) : ℂ) = _
    unfold ResidueTwistSpec.phase
    rw [← Circle.exp_intCast_mul, mul_assoc]
  have hlim := tendsto_finsetSum (s := sites T) fun h _ ↦
    (shifted_twist t h).const_mul ((e h).natAbs : ℝ)
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  refine (mean_norm_sub_le N _ _).trans
    (average_weighted_le N (sites T) _ (fun h ↦ (e h).natAbs)
      (fun h n ↦ ‖(a.circleExtend ((n : ℤ) + h) : ℂ) - (a n : ℂ)‖) ?_)
  intro n _
  change ‖samples T (a * g) n - samples T g n *
    ResidueTwistSpec.phase ((total T : ℝ) * t) n‖ ≤ _
  have hprod : samples T (a * g) n = samples T g n * samples T a n := by
    simp [samples, MomentsSpec.circleMonomial, Phase.circleExtend, mul_zpow,
      Finset.prod_mul_distrib, mul_comm]
  rw [hprod, ← mul_sub, norm_mul, norm_samples, one_mul, ← hphase, total, pow_sum _ _ _ (Circle.coe_ne_zero (a n))]
  refine (norm_prod_sub_le (sites T) (fun h ↦ (a.circleExtend ((n : ℤ) + h) : ℂ) ^ e h)
    (fun h ↦ (a n : ℂ) ^ e h) (fun _ _ ↦ by simp [norm_zpow])
    (fun _ _ ↦ by simp [norm_zpow])).trans (Finset.sum_le_sum fun h _ ↦ norm_zpow_sub _ _ _)

/-- The discrepancy from the periodic model is controlled by the mass of repeated prime divisors. -/
private theorem row_bound (T : Test) (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) (t ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop,
      ‖Phase.mean N (samples T (Phase.twist t * signPhase B)) -
        periodMean T B / ResidueTwistSpec.denominator ((total T : ℝ) * t) *
          ResidueTwistSpec.phase ((total T : ℝ) * t) N‖ ≤
      8 * ((oddSites T).card : ℝ) * squareMass B + ε := by
  let b := (total T : ℝ) * t
  let p := ResidueTwistSpec.phase b
  let s := (oddSites T).card
  let h := oddShift T
  let C := ∑ i : Fin s, (h i).natAbs
  have hC := tendsto_const_div_atTop_nhds_zero_nat (2 * ∑ i : Fin s, ((h i).natAbs : ℝ))
  have hPN := (mean_periodic_twist T B hp b).norm
  rw [norm_zero] at hPN
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop C,
    (Metric.tendsto_nhds.mp (freeze_twist T B t)) (ε / 3) (by positivity),
    (Metric.tendsto_nhds.mp hPN) (ε / 3) (by positivity),
    (Metric.tendsto_nhds.mp hC) (ε / 3) (by positivity)] with N hN hCN h1 h3 hC'
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hC'
  have h2 : ‖Phase.mean N (fun n ↦ samples T (signPhase B) n * p n) -
      Phase.mean N (fun n ↦ periodicTest T B n * p n)‖ ≤
      8 * (s : ℝ) * squareMass B + ε / 3 := by
    refine (mean_norm_sub_le N _ _).trans ?_
    simp_rw [← sub_mul, norm_mul, show ∀ n : ℕ, ‖p n‖ = 1 from
      fun n ↦ Circle.norm_coe _, mul_one, sign_samples]
    refine (multiplicityError B s h N hN hp).trans ?_
    have hratio : (∑ i : Fin s, ((N + (h i).toNat : ℕ) : ℝ) / (N : ℝ)) ≤ s * 2 := by
      rw [show (s : ℝ) * 2 = ∑ _ : Fin s, (2 : ℝ) by simp]
      apply Finset.sum_le_sum
      intro i _
      have hle := (Finset.single_le_sum (f := fun i : Fin s ↦ (h i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hCN
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (show N + (h i).toNat ≤ 2 * N by omega)
    have hm : 0 ≤ squareMass B := Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith [mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4 * squareMass B by positivity)]
  have tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  have ht := tri (Phase.mean N (samples T (Phase.twist t * signPhase B)))
    (Phase.mean N (fun n ↦ samples T (signPhase B) n * p n))
    (periodMean T B / ResidueTwistSpec.denominator b * p N)
  have ht' := tri (Phase.mean N (fun n ↦ samples T (signPhase B) n * p n))
    (Phase.mean N (fun n ↦ periodicTest T B n * p n))
    (periodMean T B / ResidueTwistSpec.denominator b * p N)
  linarith

private def allowance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem allowance_pos (j : ℕ) : 0 < allowance j := by
  unfold allowance
  positivity

private theorem allowance_limit : Tendsto allowance atTop (𝓝 0) := by
  unfold allowance
  simp only [one_div]
  simpa [Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))

private instance : Encodable Test := Encodable.ofCountable _

private def stageTests (j : ℕ) : Finset Test := by
  classical
  exact (Finset.range (j + 1)).image
    (fun n ↦ (Encodable.decode (α := Test) n).getD ⟨∅, fun _ ↦ 0⟩)

private theorem eventually_stageTests (T : Test) : ∀ᶠ j in atTop, T ∈ stageTests j := by
  classical
  filter_upwards [eventually_ge_atTop (Encodable.encode T)] with j hj
  exact Finset.mem_image.mpr ⟨Encodable.encode T, Finset.mem_range.mpr (by omega),
    by simp [Encodable.encodek]⟩

private def row (t : ℝ) (B : Finset ℕ) : Phase := Phase.twist t * signPhase B

private def rowModel (T : Test) (B : Finset ℕ) (t : ℝ) (N : ℕ) : ℂ :=
  let b := (total T : ℝ) * t
  periodMean T B / ResidueTwistSpec.denominator b * ResidueTwistSpec.phase b N

private def mass (c : Set.Ioo (0 : ℝ) 1) : ℝ := -Real.log (c : ℝ) / 2

private structure Stage (c : Set.Ioo (0 : ℝ) 1) (j A : ℕ) (v : Phase) where
  B : Finset ℕ
  hp : ∀ p ∈ B, p.Prime ∧ max A (2 * j) < p
  mass_low : mass c ≤ reciprocalMass B
  mass_high : reciprocalMass B ≤ mass c + allowance j
  t : ℝ
  late : (j : ℝ) < t
  approx : ValuationCostSpec.primeCost A v (row t B) < allowance j
  N : ℕ+
  large : max A j < (N : ℕ)
  primes_below : ∀ p ∈ B, p < (N : ℕ)
  estimate : ∀ T ∈ stageTests j,
    ‖Phase.mean N (samples T (row t B)) - rowModel T B t N‖ ≤
      8 * ((oddSites T).card : ℝ) * squareMass B + allowance j

private def chooseStage (c : Set.Ioo (0 : ℝ) 1) (j A : ℕ) (v : Phase) : Stage c j A v := by
  classical
  apply Classical.choice
  have hm : 0 < mass c := by unfold mass; linarith [Real.log_neg c.property.1 c.property.2]
  obtain ⟨B, hp, hl, hu⟩ := exists_block (max A (2 * j)) (mass c) hm
  let P := ValuationCostSpec.primesUpTo A
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨t, ht, ha⟩ := PrimeFlow.exists_weighted_approx P hP
    (fun p ↦ v p.val) j (allowance j) (allowance_pos j)
  have ha' : ValuationCostSpec.primeCost A v (row t B) < allowance j := by
    change (∑ p ∈ P, ‖(v p : ℂ) - (row t B p : ℂ)‖ / ((p : ℝ) - 1)) < _
    rw [← Finset.sum_coe_sort P]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl ?_) ha
    intro p _
    have hnot : p.val ∉ B := fun h ↦
      (not_lt_of_ge ((Finset.mem_Icc.mp (Finset.mem_filter.mp p.property).1).2.trans
        (le_max_left _ _))) (hp _ h).2
    have hs : signPhase B p.val = 1 := by
      rw [signPhase, Phase.ofPrimeValues_apply_prime _ _ (hP _ p.property), ite_eq_right hnot]
    change ‖(v p.val : ℂ) - (Phase.twist t p.val * signPhase B p.val : Circle)‖ / _ = _
    rw [hs, mul_one, norm_sub_rev]
    rfl
  have hw : ∀ᶠ N : ℕ in atTop, ∀ T ∈ stageTests j,
      ‖Phase.mean N (samples T (row t B)) - rowModel T B t N‖ ≤
        8 * ((oddSites T).card : ℝ) * squareMass B + allowance j :=
    (stageTests j).eventually_all.mpr fun T _ ↦
      row_bound T B (fun p hp' ↦ (hp p hp').1) t _ (allowance_pos j)
  obtain ⟨N, ⟨hgood, hN⟩, hB⟩ := (hw.and (eventually_gt_atTop (max A j))).and
    (eventually_gt_atTop (B.sup id)) |>.exists
  refine ⟨⟨B, hp, hl, hu.trans ?_, t, ht, ha', ⟨N, by omega⟩, hN,
    fun p hp' ↦ lt_of_le_of_lt (Finset.le_sup (f := id) hp') hB, hgood⟩⟩
  unfold allowance
  gcongr
  exact_mod_cast (show j ≤ max A (2 * j) by omega)

private def patch (A : ℕ) (v w : Phase) : Phase :=
  Phase.ofPrimeValues (fun p ↦ if p ≤ A then v p else w p)

private theorem patch_prime (A : ℕ) (v w : Phase) (p : ℕ) (hp : p.Prime) :
    patch A v w p = if p ≤ A then v p else w p :=
  Phase.ofPrimeValues_apply_prime _ _ hp

/-- At the start of stage \(j\), the first component is the last assigned prime cutoff. -/
private def assigned (c : Set.Ioo (0 : ℝ) 1) : ℕ → ℕ × Phase
  | 0 => (1, 1)
  | j + 1 =>
      let a := assigned c j
      let s := chooseStage c j a.1 a.2
      ((s.N : ℕ) + j, patch a.1 a.2 (row s.t s.B))

private def stage (c : Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    Stage c j (assigned c j).1 (assigned c j).2 :=
  chooseStage c j (assigned c j).1 (assigned c j).2

private theorem assigned_lt (c : Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    (assigned c j).1 < (assigned c (j + 1)).1 := by
  change _ < ((stage c j).N : ℕ) + j
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (stage c j).large) (Nat.le_add_right ..)

private theorem le_assigned (c : Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    j ≤ (assigned c j).1 := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (assigned_lt c j))

private theorem assigned_stable (c : Set.Ioo (0 : ℝ) 1) {j k p : ℕ} (hjk : j ≤ k)
    (hp : p.Prime) (hpa : p ≤ (assigned c j).1) :
    (assigned c k).2 p = (assigned c j).2 p := by
  have hmono := strictMono_nat_of_lt_succ (assigned_lt c)
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
      change patch (assigned c k).1 (assigned c k).2 (row (stage c k).t (stage c k).B) p = _
      rw [patch_prime _ _ _ _ hp, ite_eq_left (hpa.trans (hmono.monotone hjk)), ih]

private def finalPhase (c : Set.Ioo (0 : ℝ) 1) : Phase :=
  Phase.ofPrimeValues fun p ↦ (assigned c p).2 p

private theorem final_prime (c : Set.Ioo (0 : ℝ) 1) {j p : ℕ} (hp : p.Prime)
    (hj : p ≤ (assigned c j).1) :
    finalPhase c p = (assigned c j).2 p := by
  rw [finalPhase, Phase.ofPrimeValues_apply_prime _ _ hp]
  rcases le_total p j with h | h
  · exact (assigned_stable c h hp (le_assigned c p)).symm
  · exact assigned_stable c h hp hj

private theorem final_primeCost (c : Set.Ioo (0 : ℝ) 1) (j N : ℕ)
    (hN : N ≤ ((stage c j).N : ℕ) + j) :
    ValuationCostSpec.primeCost N (finalPhase c) (row (stage c j).t (stage c j).B) ≤
      ValuationCostSpec.primeCost (assigned c j).1 (assigned c j).2
        (row (stage c j).t (stage c j).B) := by
  classical
  let s := stage c j
  let v := (assigned c j).2
  let w := row s.t s.B
  let A := (assigned c j).1
  unfold ValuationCostSpec.primeCost
  have hpiece (p : ℕ) (hp : p ∈ ValuationCostSpec.primesUpTo N) :
      finalPhase c p = if p ≤ A then v p else w p := by
    have hp' := (Finset.mem_filter.mp hp).2
    rw [final_prime c (j := j + 1) hp' ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hN)]
    exact patch_prime _ _ _ _ hp'
  calc
    _ = ∑ p ∈ (ValuationCostSpec.primesUpTo N).filter (· ≤ A),
        ‖(v p : ℂ) - (w p : ℂ)‖ / ((p : ℝ) - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hpiece p hp]
      change ‖((if p ≤ A then v p else w p : Circle) : ℂ) - (w p : ℂ)‖ / _ = _
      split <;> simp_all
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hpA⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1, hpA⟩, (Finset.mem_filter.mp hp).2⟩
      · intro p hp _
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
        positivity

private theorem blocks_valid (c : Set.Ioo (0 : ℝ) 1) :
    IsBlockSequence (fun j ↦ (assigned c j).1) (c : ℝ) (fun j ↦ (stage c j).B) := by
  refine ⟨fun j ↦ (stage c j).hp, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mass] using (tendsto_const_nhds (x := mass c)).add allowance_limit)
    (fun j ↦ (stage c j).mass_low) (fun j ↦ (stage c j).mass_high)

open private eventually_separated from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.MovingSigns

private theorem periodMean_limit (c : Set.Ioo (0 : ℝ) 1) (T : Test) :
    Tendsto (fun j ↦ periodMean T (stage c j).B) atTop
      (𝓝 ((c : ℂ) ^ (oddSites T).card)) := by
  refine (productLimit _ _ _ c.property.1 (blocks_valid c) _).congr' ?_
  filter_upwards [eventually_separated (blocks_valid c) (oddShift T) (oddShift_injective T)] with j hj
  exact (fullPeriodMoment _ _ _ (fun p hp ↦ ((stage c j).hp p hp).1) hj).symm

private theorem norm_periodMean (T : Test) (B : Finset ℕ) : ‖periodMean T B‖ ≤ 1 := by
  unfold periodMean
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  simpa [periodicTest, norm_divisorMoment] using (div_self_le_one (period B : ℝ))

private theorem rowModel_limit (c : Set.Ioo (0 : ℝ) 1) (T : Test) :
    Tendsto (fun j ↦ rowModel T (stage c j).B (stage c j).t (stage c j).N) atTop
      (𝓝 (if total T = 0 then (c : ℂ) ^ (oddSites T).card else 0)) := by
  split_ifs with he
  · simpa [rowModel, he, ResidueTwistSpec.denominator, ResidueTwistSpec.phase] using
      periodMean_limit c T
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 1)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    let t := (stage c j).t
    let b := (total T : ℝ) * t
    let d := ResidueTwistSpec.denominator b
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have ht : (j : ℝ) < t := (stage c j).late
    have ht0 := hj'.trans ht
    have hT : 1 ≤ |(total T : ℝ)| := by
      have hi : 1 ≤ (total T).natAbs := by omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hi
    have hden : (j : ℝ) ≤ ‖d‖ := calc
      _ ≤ t := ht.le
      _ ≤ |b| := by simpa [b, abs_mul, abs_of_pos ht0] using mul_le_mul_of_nonneg_right hT ht0.le
      _ ≤ ‖d‖ := by simpa [d, ResidueTwistSpec.denominator] using Complex.abs_im_le_norm d
    change ‖periodMean T (stage c j).B / d * ResidueTwistSpec.phase b ↑(stage c j).N‖ ≤ _
    rw [norm_mul, show ‖ResidueTwistSpec.phase b ↑(stage c j).N‖ = 1 from
      Circle.norm_coe _, mul_one, norm_div]
    exact (div_le_div_of_nonneg_right (norm_periodMean T _) (norm_nonneg _)).trans
      (one_div_le_one_div_of_le hj' hden)

private theorem increasing_cutoffs (c : Set.Ioo (0 : ℝ) 1) :
    StrictMono (fun j ↦ (stage c j).N) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change ((stage c j).N : ℕ) < ((stage c (j + 1)).N : ℕ)
  apply lt_of_le_of_lt _ (lt_of_le_of_lt (le_max_left _ _) (stage c (j + 1)).large)
  exact Nat.le_add_right ..

private theorem realization : PrescribedErrorSpec.realizationStatement := by
  intro c
  classical
  let N (j : ℕ) := (stage c j).N
  let rows (j : ℕ) := row (stage c j).t (stage c j).B
  let μ := sharedSignLaw c
  have hN : Tendsto (fun j ↦ (N j : ℕ)) atTop atTop := by
    apply StrictMono.tendsto_atTop
    exact fun a b hab ↦ (increasing_cutoffs c hab)
  have hrows : ProcessSpec.IsShiftLimitAlong (fun j ↦ (rows j).circleExtend) N μ := by
    refine ⟨hN, (processLaw_weakConverges_iff_moments _ _).mpr ?_⟩
    intro H a
    let T : Test := ⟨H, fun h ↦ a h.val⟩
    have hcongr (x : ProcessSpec.Path Circle) :
        MomentsSpec.circleMonomial H a x = MomentsSpec.circleMonomial (sites T) (exponent T) x := by
      apply Finset.prod_congr rfl
      intro h hh
      simp [exponent, T, hh]
    simp only [MomentsSpec.processMoment, hcongr]
    change Tendsto (fun j ↦ MomentsSpec.processMoment
      (ProcessSpec.empiricalLaw (rows j).circleExtend (N j)) (sites T) (exponent T))
      atTop (𝓝 (MomentsSpec.processMoment μ (sites T) (exponent T)))
    simp_rw [moment_empirical, show μ = sharedSignLaw c from rfl, shared_moment]
    refine (rowModel_limit c T).congr_dist ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (by simpa using ((squareMassLimit _ _ _ (blocks_valid c)).const_mul
        (8 * ((oddSites T).card : ℝ))).add allowance_limit)
    filter_upwards [eventually_stageTests T] with j hj
    rw [dist_eq_norm, norm_sub_rev]
    exact (stage c j).estimate T hj
  have hclose : Tendsto (fun j ↦ (∑ n ∈ Finset.Icc 1 (N j : ℕ),
      dist ((rows j).circleExtend n) ((finalPhase c).circleExtend n)) / (N j : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ by positivity) (fun j ↦ ?_) allowance_limit
    have hdist (n : ℕ) : dist ((rows j).circleExtend n) ((finalPhase c).circleExtend n) =
        ‖(finalPhase c n : ℂ) - (rows j n : ℂ)‖ := by
      change dist ((rows j n : Circle) : ℂ) (finalPhase c n : ℂ) = _
      rw [dist_eq_norm, norm_sub_rev]
    simp_rw [hdist]
    change ValuationCostSpec.average (N j)
      (fun n ↦ ‖(finalPhase c n : ℂ) - (rows j n : ℂ)‖) ≤ _
    exact ((ValuationCost.phaseMeanError (N j) (finalPhase c) (rows j) (N j).property).trans
      (final_primeCost c j _ (Nat.le_add_right ..))).trans (stage c j).approx.le
  exact ⟨finalPhase c, N, increasing_cutoffs c,
    (PhaseAverage.isShiftLimitAlong_congr _ _ _ μ hclose).mp hrows⟩

end
end ShiftLimits.PrescribedError

namespace ShiftLimits

/-- A fixed completely multiplicative phase realizes the shared-sign law along increasing cutoffs. -/
theorem prescribedErrorRealization : PrescribedErrorSpec.realizationStatement :=
  PrescribedError.realization

/-- The resulting limit has Haar marginals and prediction error \(1-c^2\). -/
theorem prescribedError : PrescribedErrorSpec.predictionStatement := by
  intro c
  obtain ⟨f, N, hN, hl⟩ := prescribedErrorRealization c
  refine ⟨f, N, hN, hl, sharedSignStationary c, sharedSignMarginal c, constantPhaseEntropy _,
    sharedSignPredictionNorm c, sharedSignPastAverage c, ?_, sharedSignSquaredError c⟩
  filter_upwards [sharedSignConditionalMean c] with p hp
  intro i past
  refine ⟨hp i past, ?_⟩
  rw [hp i past, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg c.property.1.le]

end ShiftLimits
