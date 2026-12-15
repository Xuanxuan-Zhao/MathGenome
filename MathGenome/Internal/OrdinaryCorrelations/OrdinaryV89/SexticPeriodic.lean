import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPeriodic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Deriv

namespace OrdinaryV89.SexticPeriodic

open DirichletCharacter SexticPeriodicSpec
open scoped BigOperators
open Filter Topology Finset Set MeasureTheory

noncomputable section

abbrev periodMean : periodMeanType := SexticPeriodicSpec.periodMean
abbrev epsilonTwist : epsilonTwistType := SexticPeriodicSpec.epsilonTwist

theorem epsilonTwistApply : EpsilonTwistApply := by
  intro q ψ n
  by_cases hq : IsUnit (n : ZMod q)
  · by_cases h3 : IsUnit (n : ZMod 3)
    · have hprod : IsUnit (n : ZMod (q * 3)) := by
        rw [ZMod.isUnit_iff_coprime] at *
        exact hq.mul_right h3
      unfold SexticPeriodicSpec.epsilonTwist
      rw [MulChar.mul_apply, ← hprod.unit_spec, changeLevel_eq_cast_of_dvd,
        changeLevel_eq_cast_of_dvd, hprod.unit_spec, ZMod.cast_natCast (dvd_mul_right q 3), ZMod.cast_natCast (dvd_mul_left 3 q)]
    · have hprod : ¬ IsUnit (n : ZMod (q * 3)) := by
        rw [ZMod.isUnit_iff_coprime] at *
        exact fun h => h3 (Nat.coprime_mul_iff_right.mp h).2
      rw [MulChar.map_nonunit _ hprod, MulChar.map_nonunit _ h3, mul_zero]
  · have hprod : ¬ IsUnit (n : ZMod (q * 3)) := by
      rw [ZMod.isUnit_iff_coprime] at *
      exact fun h => hq (Nat.coprime_mul_iff_right.mp h).1
    rw [MulChar.map_nonunit _ hprod, MulChar.map_nonunit _ hq, zero_mul]

theorem meanEqZeroOfNonprincipal : MeanEqZeroOfNonprincipal := by
  intro q _ η hη
  rw [SexticPeriodicSpec.periodMean, MulChar.sum_eq_zero_of_ne_one hη, zero_div]

private theorem norm_periodMean {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) :
    ‖periodMean η‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  change ‖(∑ a : ZMod q, η a) / (q : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hq, one_mul]
  exact (norm_sum_le _ _).trans (by
    simpa using sum_le_sum (s := (univ : Finset (ZMod q))) fun x _ => η.norm_le_one x)

theorem primitiveMeanExceptions : PrimitiveMeanExceptions := by
  classical
  intro q _ ψ hp
  constructor
  · intro hmean
    have hψ : ψ = 1 := by
      by_contra hn
      exact hmean (meanEqZeroOfNonprincipal ψ hn)
    have hq : q = 1 := hp.symm.trans (eq_one_iff_conductor_eq_one.mp hψ)
    subst q
    exact congrArg (Sigma.mk 1) hψ
  · intro hmean
    have htwist : epsilonTwist ψ = 1 := by
      by_contra hn
      exact hmean (meanEqZeroOfNonprincipal (epsilonTwist ψ) hn)
    have hε : epsilonThree⁻¹ = epsilonThree := by
      ext x
      rw [MulChar.inv_apply_eq_inv']
      have hv := epsilonThree_values (ZMod.val (x : ZMod 3))
      change epsilonThree ((ZMod.val (x : ZMod 3) : ℕ) : ZMod 3) = _ at hv
      rw [ZMod.natCast_zmod_val] at hv
      rcases (show epsilonThree (x : ZMod 3) = 0 ∨
          epsilonThree (x : ZMod 3) = 1 ∨ epsilonThree (x : ZMod 3) = -1 by
        rw [hv]
        split_ifs <;> tauto) with h | h | h
      all_goals
        change (epsilonThree (x : ZMod 3))⁻¹ = epsilonThree (x : ZMod 3)
        simp only [h, inv_zero, inv_one, inv_neg_one]
    let hq : q ∣ q * 3 := dvd_mul_right q 3
    let h3 : 3 ∣ q * 3 := dvd_mul_left 3 q
    have heq : changeLevel hq ψ = changeLevel h3 epsilonThree := by
      change changeLevel hq ψ * changeLevel h3 epsilonThree = 1 at htwist
      have heq := eq_inv_of_mul_eq_one_left htwist
      rw [← map_inv, hε] at heq
      exact heq
    obtain ⟨_, _, _, ⟨pair, _, hu⟩⟩ :=
      ApConductor.primitiveInducing (q * 3) (changeLevel hq ψ)
    exact (hu ⟨q, ψ⟩ ⟨hq, hp, rfl⟩).trans
      (hu ⟨3, epsilonThree⟩ ⟨h3, epsilonThree_primitive, heq.symm⟩).symm

private def partialSum {q : ℕ} (η : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, η ((j + 1 : ℕ) : ZMod q)

private theorem partialSum_period {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) :
    partialSum η q = (∑ a : ZMod q, η a) := by
  unfold partialSum
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv
    ((ZMod.finEquiv q).toEquiv.trans (Equiv.addRight (1 : ZMod q))) _ _
    (fun j => by
      change η (((j : ℕ) + 1 : ℕ) : ZMod q) = η (ZMod.finEquiv q j + 1)
      rw [Nat.cast_add, Nat.cast_one]
      have hj : ZMod.finEquiv q j = (j : ℕ) := by
        cases q with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ n =>
          apply ZMod.val_injective
          rw [ZMod.val_natCast_of_lt j.isLt]
          rfl
      rw [hj])

private theorem norm_partialSum {q : ℕ} (η : DirichletCharacter ℂ q) (n : ℕ) :
    ‖partialSum η n‖ ≤ n := by
  exact (norm_sum_le _ _).trans (by
    simpa using sum_le_sum (s := range n) fun j _ =>
      η.norm_le_one ((j + 1 : ℕ) : ZMod q))

private def discrepancy {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  partialSum η ⌊x⌋₊ - periodMean η * (x : ℂ)

private theorem norm_discrepancy {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 ≤ x) : ‖discrepancy η x‖ ≤ 2 * q := by
  let D (n : ℕ) := partialSum η n - periodMean η * (n : ℂ)
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hmean : periodMean η * (q : ℂ) = partialSum η q := by
    rw [partialSum_period]
    exact div_mul_cancel₀ _ hq
  have hper : Function.Periodic D q := by
    intro n
    have hsum : partialSum η (n + q) = partialSum η q + partialSum η n := by
      unfold partialSum
      rw [Nat.add_comm n q, sum_range_add]
      simp [Nat.cast_add]
    simp only [D, hsum, Nat.cast_add, mul_add, hmean]
    ring
  have hfrac : ‖(((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]
  have hsplit : discrepancy η x =
      D ⌊x⌋₊ + periodMean η * (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ) := by
    simp only [discrepancy, D, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [hsplit, ← hper.map_mod_nat ⌊x⌋₊]
  let k := ⌊x⌋₊ % q
  change ‖D k + periodMean η * _‖ ≤ _
  have hk : (k : ℝ) + 1 ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt ⌊x⌋₊ (NeZero.pos q))
  have hD : ‖D k‖ ≤ (k : ℝ) + k := by
    refine (norm_sub_le _ _).trans (add_le_add (norm_partialSum η k) ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (norm_periodMean η)
  have herror : ‖periodMean η * (((⌊x⌋₊ : ℝ) - x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_periodMean η)).trans hfrac
  exact (norm_add_le _ _).trans ((add_le_add hD herror).trans (by linarith))

private def laplaceKernel (a : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-a * (t : ℂ)) * (t : ℂ) ^ k

private theorem norm_laplaceKernel (a : ℂ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖laplaceKernel a k t‖ = Real.exp (-a.re * t) * t ^ k := by
  rw [laplaceKernel, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht]
  simp [Complex.mul_re]

private theorem integrable_laplaceKernel {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (laplaceKernel a k) (Ioi 0) := by
  apply (integrable_norm_iff (by unfold laplaceKernel; fun_prop)).mp
  have hg := Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using hg
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x ^ k) 0 ha).mpr
    (by simpa only [mul_zero] using hbase)
  apply (hscaled.const_mul (a.re ^ k)⁻¹).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with t ht
  rw [norm_laplaceKernel a k (le_of_lt ht), neg_mul, mul_pow]
  field_simp

private theorem tendsto_laplaceKernel {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    Tendsto (laplaceKernel a k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) _ ha).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_laplaceKernel a k ht, Real.rpow_natCast, mul_comm, neg_mul]

private theorem hasDerivAt_laplace (a : ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (laplaceKernel a k)
      (-a * laplaceKernel a k t + (k : ℂ) * laplaceKernel a (k - 1) t) t := by
  have he := ((Complex.hasDerivAt_exp (-a * (t : ℂ))).comp _
    ((hasDerivAt_id (t : ℂ)).const_mul (-a))).comp_ofReal
  have hp := ((hasDerivAt_id (t : ℂ)).pow k).comp_ofReal
  convert he.mul hp using 1
  · rfl
  · simp only [laplaceKernel, id_eq, mul_one, Pi.pow_apply, Function.comp_apply]
    ring

private theorem integral_laplaceKernel {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), laplaceKernel a k t = (k.factorial : ℂ) / a ^ (k + 1) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  induction k with
  | zero =>
    simpa [laplaceKernel] using integral_exp_mul_complex_Ioi
      (a := -a) (by simpa) (0 : ℝ)
  | succ k ih =>
    let F := laplaceKernel a (k + 1)
    let G := laplaceKernel a k
    have hF0 : F 0 = 0 := by simp [F, laplaceKernel, pow_succ]
    have hF : Continuous F := by unfold F laplaceKernel; fun_prop
    have hd : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt F (-a * F t + (k + 1 : ℂ) * G t) t := by
      intro t _
      simpa [F, G, Nat.cast_succ] using hasDerivAt_laplace a (k + 1) t
    have hFi := (integrable_laplaceKernel ha (k + 1)).const_mul (-a)
    have hGi := (integrable_laplaceKernel ha k).const_mul (k + 1 : ℂ)
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto hF.continuousAt.continuousWithinAt
      hd (hFi.add hGi) (tendsto_laplaceKernel ha (k + 1))
    rw [hF0, sub_zero, integral_add hFi hGi, integral_const_mul, integral_const_mul] at hint
    change -a * (∫ t in Ioi (0 : ℝ), F t) + (k + 1 : ℂ) *
      (∫ t in Ioi (0 : ℝ), laplaceKernel a k t) = 0 at hint
    rw [ih] at hint
    change (∫ t in Ioi (0 : ℝ), F t) = _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ a (k + 1)]
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ ha0) ha0)).2
    have h := congrArg (fun z : ℂ => z * a ^ (k + 1)) hint
    change ((-a * (∫ t in Ioi (0 : ℝ), F t)) +
      (k + 1 : ℂ) * ((k.factorial : ℂ) / a ^ (k + 1))) * a ^ (k + 1) = 0 * _ at h
    rw [add_mul, mul_assoc (k + 1 : ℂ), div_mul_cancel₀ _ (pow_ne_zero _ ha0),
      zero_mul] at h
    linear_combination -h

private def logMoment (a : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ((x : ℂ)⁻¹) * laplaceKernel a k (Real.log x)

private theorem mul_logMoment (a : ℂ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * logMoment a k x = laplaceKernel a k (Real.log x) := by
  rw [logMoment, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx), one_mul]

private theorem shift_laplaceKernel (a : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * laplaceKernel a k (Real.log x) = laplaceKernel (a - 1) k (Real.log x) := by
  unfold laplaceKernel
  rw [show -(a - 1) * (Real.log x : ℂ) =
    (Real.log x : ℂ) + -a * (Real.log x : ℂ) by ring, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hx, mul_assoc]

private theorem laplaceKernel_eq_logMoment (a : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    laplaceKernel a k (Real.log x) = logMoment (a - 1) k x := by
  rw [logMoment, ← shift_laplaceKernel a k hx, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]

private theorem integrable_logMoment {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    IntegrableOn (logMoment a k) (Ioi 1) := by
  have h := (integrableOn_comp_log_Ioi (laplaceKernel a k) zero_lt_one).mpr
    (by simpa only [Real.log_one] using integrable_laplaceKernel ha k)
  unfold logMoment
  simpa only [Complex.real_smul, Complex.ofReal_inv] using h

private theorem integral_logMoment {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    ∫ x in Ioi (1 : ℝ), logMoment a k x = (k.factorial : ℂ) / a ^ (k + 1) := by
  simpa only [logMoment, Complex.real_smul, Complex.ofReal_inv, Real.log_one,
    integral_laplaceKernel ha] using integral_comp_log_Ioi (laplaceKernel a k) zero_lt_one

private theorem integral_norm_logMoment {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    ∫ x in Ioi (1 : ℝ), ‖logMoment a k x‖ = (k.factorial : ℝ) / a.re ^ (k + 1) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_logMoment (a := (a.re : ℂ)) (by simpa) k, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx.le
  change ((‖logMoment a k x‖ : ℝ) : ℂ) = logMoment (a.re : ℂ) k x
  rw [logMoment, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le,
    norm_laplaceKernel a k hl]
  push_cast
  rfl

private def logWeight (a : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  laplaceKernel a k (Real.log x)

private def logWeightDeriv (a : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  -a * logMoment a k x + (k : ℂ) * logMoment a (k - 1) x

private theorem hasDerivAt_logWeight (a : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logWeight a k) (logWeightDeriv a k x) x := by
  convert (hasDerivAt_laplace a k (Real.log x)).scomp x (Real.hasDerivAt_log hx.ne') using 1
  · rfl
  · simp only [logWeightDeriv, logMoment, Complex.real_smul, Complex.ofReal_inv]
    ring

private theorem integrable_logWeight {a : ℂ} (ha : 1 < a.re) (k : ℕ) :
    IntegrableOn (logWeight a k) (Ioi 1) := by
  refine (integrable_logMoment (a := a - 1) (by simpa [Complex.sub_re] using sub_pos.mpr ha) k).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))]
    with x hx
  exact (laplaceKernel_eq_logMoment a k (zero_lt_one.trans hx)).symm

private theorem integral_logWeight {a : ℂ} (ha : 1 < a.re) (k : ℕ) :
    ∫ x in Ioi (1 : ℝ), logWeight a k x = (k.factorial : ℂ) / (a - 1) ^ (k + 1) := by
  rw [← integral_logMoment (a := a - 1) (by simpa [Complex.sub_re] using sub_pos.mpr ha) k]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
    laplaceKernel_eq_logMoment a k (zero_lt_one.trans hx)

private theorem tendsto_mul_logWeight {a : ℂ} (ha : 1 < a.re) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) * logWeight a k x) atTop (𝓝 0) := by
  refine ((tendsto_laplaceKernel (a := a - 1)
    (by simpa [Complex.sub_re] using sub_pos.mpr ha) k).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (shift_laplaceKernel a k hx).symm
private theorem sum_Icc_eq_positive_range (F : ℕ → ℂ) (hF : F 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.Icc 0 n, F j = ∑ j ∈ range n, F (j + 1) := by
  rw [show Finset.Icc 0 n = range (n + 1) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega, sum_range_succ', hF, add_zero]

private theorem summable_logWeight {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    {a : ℂ} (ha : 1 < a.re) (k : ℕ) :
    Summable (fun n : ℕ => logWeight a k (n + 1 : ℕ) * η ((n + 1 : ℕ) : ZMod q)) := by
  let c : ℕ → ℂ := fun n => η (n : ZMod q)
  have hc : LSeries.abscissaOfAbsConv c ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => η.norm_le_one n⟩
  have ha' : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] c) < a.re := by
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact hc.trans_lt (by exact_mod_cast ha)
  have hL := LSeriesSummable_of_abscissaOfAbsConv_lt_re ha'
  have hterms (l n : ℕ) :
      (LSeries.logMul^[l] c) n = (Complex.log (n : ℂ)) ^ l * c n := by
    induction l with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']; ring
  refine ((summable_nat_add_iff 1).mpr hL).congr (fun n => ?_)
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), hterms]
  change Complex.log (((n + 1 : ℕ) : ℝ) : ℂ) ^ k * _ /
      ((((n + 1 : ℕ) : ℝ) : ℂ) ^ a) = _
  rw [← Complex.ofReal_log hn.le, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
    div_eq_mul_inv, ← Complex.exp_neg]
  unfold logWeight laplaceKernel
  rw [neg_mul, ← Complex.ofReal_log hn.le]
  unfold c
  simp only [Nat.succ_eq_add_one]
  ring

private theorem abel_logWeight {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    {a : ℂ} (ha : 1 < a.re) (k : ℕ) :
    (∑' n : ℕ, logWeight a k (n + 1 : ℕ) * η ((n + 1 : ℕ) : ZMod q)) =
      periodMean η * ((∫ x in Ioi (1 : ℝ), logWeight a k x) + logWeight a k 1) -
        ∫ x in Ioi (1 : ℝ), logWeightDeriv a k x * discrepancy η x := by
  let f := logWeight a k
  let g := logWeightDeriv a k
  let S (x : ℝ) := partialSum η ⌊x⌋₊
  let c (n : ℕ) := if n = 0 then (0 : ℂ) else η (n : ZMod q)
  have hc : c 0 = 0 := by simp [c]
  have hsum (n : ℕ) : ∑ j ∈ Finset.Icc 0 n, c j = partialSum η n := by
    rw [sum_Icc_eq_positive_range c hc, partialSum]
    simp [c]
  have hder (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) : HasDerivAt f (g x) x :=
    hasDerivAt_logWeight a k (zero_lt_one.trans_le hx)
  have hcont {x : ℝ} (hx : 0 < x) : ContinuousAt g x := by
    have := Real.continuousAt_log hx.ne'
    have : ContinuousAt (fun y : ℝ => (y : ℂ)⁻¹) x :=
      Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr hx.ne')
    unfold g logWeightDeriv logMoment laplaceKernel
    fun_prop
  have hgi : IntegrableOn g (Ioi (1 : ℝ)) :=
    ((integrable_logMoment (zero_lt_one.trans ha) k).const_mul (-a)).add
      ((integrable_logMoment (zero_lt_one.trans ha) (k - 1)).const_mul (k : ℂ))
  have hmul (x : ℝ) (hx : 0 < x) : g x * (x : ℂ) =
      -a * logWeight a k x + (k : ℂ) * logWeight a (k - 1) x := by
    unfold g logWeightDeriv logWeight
    rw [add_mul, mul_assoc, mul_assoc, mul_comm (logMoment a k x), mul_logMoment a k hx.ne',
      mul_comm (logMoment a (k - 1) x), mul_logMoment a (k - 1) hx.ne']
  have hxgi : IntegrableOn (fun x : ℝ => g x * (x : ℂ)) (Ioi 1) := by
    refine (((integrable_logWeight ha k).const_mul (-a)).add
      ((integrable_logWeight ha (k - 1)).const_mul (k : ℂ))).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))]
      with x hx
    exact (hmul x (zero_lt_one.trans hx)).symm
  have hS (x : ℝ) (hx : 0 ≤ x) : ‖S x‖ ≤ x :=
    (norm_partialSum η ⌊x⌋₊).trans (Nat.floor_le hx)
  have hlim : Tendsto (fun n : ℕ => f n * ∑ j ∈ Finset.Icc 0 n, c j) atTop (𝓝 0) := by
    simp_rw [hsum]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [norm_zero] using
        (tendsto_mul_logWeight ha k).norm.comp tendsto_natCast_atTop_atTop)
    filter_upwards with n
    simp only [Function.comp_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (norm_partialSum η n) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hg_dom : (fun t : ℝ => deriv f t * ∑ j ∈ Finset.Icc 0 ⌊t⌋₊, c j)
      =O[atTop] (fun t : ℝ => ‖g t * (t : ℂ)‖) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [(hder t ht).deriv, hsum, norm_mul, norm_norm, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht), one_mul]
    exact mul_le_mul_of_nonneg_left (hS t (zero_le_one.trans ht)) (norm_nonneg _)
  have hg_loc : LocallyIntegrableOn (deriv f) (Ici 1) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ici
    exact (continuousOn_of_forall_continuousAt fun x hx => hcont (zero_lt_one.trans_le hx)).congr
      (fun x hx => (hder x hx).deriv)
  have hlim' := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc
    (fun x hx => (hder x hx).differentiableAt) hg_loc hlim hg_dom
    ⟨Ioi 1, Ioi_mem_atTop 1, hxgi.norm⟩
  have hseries := (summable_logWeight η ha k).hasSum.tendsto_sum_nat
  have hlim'' : (∑' n : ℕ, f (n + 1 : ℕ) * η ((n + 1 : ℕ) : ZMod q)) =
      -(∫ x in Ioi (1 : ℝ), g x * S x) := by
    apply tendsto_nhds_unique hseries
    have he : ∫ x in Ioi (1 : ℝ), deriv f x * ∑ j ∈ Finset.Icc 0 ⌊x⌋₊, c j =
        ∫ x in Ioi (1 : ℝ), g x * S x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [(hder x (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le)).deriv, hsum]
    rw [he, zero_sub] at hlim'
    refine hlim'.congr (fun n => ?_)
    rw [sum_Icc_eq_positive_range (fun j => f j * c j) (by simp [hc])]
    simp [c, f]
  have hparts : ∫ x in Ioi (1 : ℝ), g x * (x : ℂ) =
      -(f 1) - ∫ x in Ioi (1 : ℝ), f x := by
    have hb : Tendsto (fun x : ℝ => (x : ℂ) * f x) (𝓝[>] (1 : ℝ)) (𝓝 (f 1)) := by
      have hh := Complex.continuous_ofReal.continuousAt.mul (hder 1 (Set.mem_Ici.mpr le_rfl)).continuousAt
      have ht := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      change Tendsto (fun x : ℝ => (x : ℂ) * f x) (𝓝[>] (1 : ℝ))
        (𝓝 ((1 : ℝ) * f 1)) at ht
      simpa using ht
    have hi := integral_Ioi_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ => (x : ℂ)) (u' := fun _ => (1 : ℂ))
      (fun x _ => Complex.ofRealCLM.hasDerivAt)
      (fun x hx => hder x (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le))
      (by simpa only [Pi.mul_def, mul_comm] using hxgi)
      (by simpa only [Pi.mul_def, one_mul] using integrable_logWeight ha k)
      hb (tendsto_mul_logWeight ha k)
    simpa only [one_mul, mul_comm _ (g _), zero_sub] using hi
  have hmeasS : Measurable S := (measurable_of_countable (partialSum η)).comp Nat.measurable_floor
  have hmeasD : Measurable (discrepancy η) := hmeasS.sub
    (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hmeasg : Measurable g := by unfold g logWeightDeriv logMoment laplaceKernel; fun_prop
  have hgiD : IntegrableOn (fun x => g x * discrepancy η x) (Ioi (1 : ℝ)) := by
    apply (hgi.norm.const_mul (2 * (q : ℝ))).mono'
      (hmeasg.mul hmeasD).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))]
      with x hx
    rw [Pi.mul_apply, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_discrepancy η (zero_lt_one.trans hx).le) (norm_nonneg _)
  have heq (x : ℝ) : g x * S x =
      periodMean η * (g x * (x : ℂ)) + g x * discrepancy η x := by
    change g x * S x = _ + g x * (S x - _)
    ring
  rw [hlim'', show (∫ x in Ioi (1 : ℝ), g x * S x) =
      ∫ x in Ioi (1 : ℝ), periodMean η * (g x * (x : ℂ)) +
        g x * discrepancy η x from setIntegral_congr_fun measurableSet_Ioi (fun x _ => heq x),
    integral_add (hxgi.const_mul _) hgiD, integral_const_mul, hparts]
  ring

private theorem norm_from_coefficient_estimate (hestimate : PeriodicCoefficientEstimate) :
    NonexceptionalCoeffNorm := by
  obtain ⟨C, hC, hestimate⟩ := hestimate
  refine ⟨8 * (1 + C), by positivity, ?_⟩
  intro q _ ψ v hp hv
  let r : ℝ := 3 / 2
  let s : ℝ := 3 + |v|
  have hs : 1 ≤ s := by dsimp [s]; linarith [abs_nonneg v]
  have hbound {d : ℕ} [NeZero d] (η : DirichletCharacter ℂ d)
      (hη : periodMean η = 0 ∨ 2 < |v|) :
      SexticSeriesSpec.HasFiniteCoeffNorm r (SexticSeriesSpec.characterSeries η v) ∧
      SexticSeriesSpec.coeffNorm r (SexticSeriesSpec.characterSeries η v) ≤
        4 * (1 + C) * (d : ℝ) * s := by
    let b := periodMean η
    let w : ℂ := 1 - (v : ℂ) * Complex.I
    have hmain (k : ℕ) : ‖b / w ^ (k + 1)‖ ≤ (1 / 2 : ℝ) ^ k := by
      rcases hη with hz | hlarge
      · simp [b, hz, pow_nonneg]
      · have hw : 2 ≤ ‖w‖ := by
          have hi : w.im = -v := by simp [w, Complex.sub_im, Complex.mul_im]
          have hh := Complex.abs_im_le_norm w
          rw [hi, abs_neg] at hh
          exact hlarge.le.trans hh
        rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith : 0 < ‖w‖) _)]
        calc
          ‖b‖ ≤ 1 := norm_periodMean η
          _ ≤ (1 / 2 : ℝ) ^ k * ‖w‖ ^ (k + 1) := by
            calc
              (1 : ℝ) = (1 / 2 : ℝ) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
              _ ≤ (1 / 2 : ℝ) ^ k * ‖w‖ ^ (k + 1) := by
                gcongr
                calc
                  (2 : ℝ) ^ k ≤ ‖w‖ ^ k := by gcongr
                  _ ≤ ‖w‖ ^ (k + 1) := by
                    rw [pow_succ]
                    exact le_mul_of_one_le_right (by positivity) (by linarith)
    let a (k : ℕ) := ‖PowerSeries.coeff k (SexticSeriesSpec.characterSeries η v)‖ * r ^ k
    let M : ℝ := (1 + C) * (d : ℝ) * s
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    have hM : 1 + C * (d : ℝ) * s ≤ M := by
      dsimp [M]
      have hds : 1 ≤ (d : ℝ) * s := one_le_mul_of_one_le_of_one_le hd hs
      linarith
    have ha (k : ℕ) : a k ≤ M * (3 / 4 : ℝ) ^ k := by
      let z := PowerSeries.coeff k (SexticSeriesSpec.characterSeries η v)
      have hn : ‖z‖ ≤ M * (1 / 2 : ℝ) ^ k := calc
        ‖z‖ = ‖(z - b / w ^ (k + 1)) + b / w ^ (k + 1)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ (C * (d : ℝ) * s) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k :=
          add_le_add (hestimate η v k) (hmain k)
        _ = (1 + C * (d : ℝ) * s) * (1 / 2 : ℝ) ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
      calc
        a k ≤ (M * (1 / 2 : ℝ) ^ k) * r ^ k := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [r]
    have hgeom : Summable (fun k : ℕ => M * (3 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    have hsum : Summable a := Summable.of_nonneg_of_le (fun _ => by dsimp [a]; positivity) ha hgeom
    refine ⟨⟨by norm_num [r], hsum⟩, ?_⟩
    change ∑' k, a k ≤ _
    calc
      ∑' k, a k ≤ ∑' k : ℕ, M * (3 / 4 : ℝ) ^ k := hsum.tsum_le_tsum ha hgeom
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                  norm_num [M]
                  ring
  obtain ⟨hex, hext⟩ := primitiveMeanExceptions ψ hp
  have hcases (η : ℂ) (h : η ≠ 0 →
      (⟨q, ψ⟩ : Σ d : ℕ, DirichletCharacter ℂ d) ∈ sexticExceptionalCharacters) :
      η = 0 ∨ 2 < |v| := by
    by_cases hz : η = 0
    · exact Or.inl hz
    · exact Or.inr (lt_of_not_ge fun hle => hv ⟨h hz, hle⟩)
  obtain ⟨hA, hAb⟩ := hbound ψ (hcases _ (fun h => by simp [sexticExceptionalCharacters, hex h]))
  obtain ⟨hB, hBb⟩ := hbound (epsilonTwist ψ)
    (hcases _ (fun h => by simp [sexticExceptionalCharacters, hext h]))
  refine ⟨hA, hB, (add_le_add hAb hBb).trans ?_⟩
  simp only [sexticHeight, show ψ.conductor = q from hp, Nat.cast_mul, Nat.cast_ofNat]
  change 4 * (1 + C) * (q : ℝ) * s + 4 * (1 + C) * ((q : ℝ) * 3) * s ≤
    8 * (1 + C) * (2 * (q : ℝ) * s)
  ring_nf
  rfl

private theorem norm_integral_discrepancy_mul {q : ℕ} [NeZero q]
    (η : DirichletCharacter ℂ q) {a : ℂ} (ha : a.re = 2) (k : ℕ) :
    ‖∫ x in Ioi (1 : ℝ), logWeightDeriv a k x * discrepancy η x‖ ≤
      2 * (q : ℝ) * (‖a‖ + 2) * ((k.factorial : ℝ) / 2 ^ (k + 1)) := by
  have ha0 : 0 < a.re := by rw [ha]; norm_num
  let H (x : ℝ) := (2 * (q : ℝ)) *
    (‖a‖ * ‖logMoment a k x‖ + (k : ℝ) * ‖logMoment a (k - 1) x‖)
  have hA := (integrable_logMoment ha0 k).norm.const_mul ‖a‖
  have hB := (integrable_logMoment ha0 (k - 1)).norm.const_mul (k : ℝ)
  have hH : IntegrableOn H (Ioi 1) := (hA.add hB).const_mul _
  have hdom : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)),
      ‖logWeightDeriv a k x * discrepancy η x‖ ≤ H x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))]
      with x hx
    have hder : ‖logWeightDeriv a k x‖ ≤
        ‖a‖ * ‖logMoment a k x‖ + (k : ℝ) * ‖logMoment a (k - 1) x‖ := by
      unfold logWeightDeriv
      exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, norm_neg, Complex.norm_natCast])
    rw [norm_mul]
    have hd := norm_discrepancy η (zero_lt_one.trans hx).le
    exact (mul_le_mul hder hd (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  refine (norm_integral_le_of_norm_le hH hdom).trans ?_
  unfold H
  rw [integral_const_mul, integral_add hA hB, integral_const_mul, integral_const_mul,
    integral_norm_logMoment ha0, integral_norm_logMoment ha0, ha]
  have hstep : (k : ℝ) * ((k - 1).factorial : ℝ) / 2 ^ (k - 1 + 1) ≤
      2 * ((k.factorial : ℝ) / 2 ^ (k + 1)) := by
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, pow_succ (2 : ℝ) (k + 1)]
      field_simp
      exact le_rfl
  rw [mul_assoc (2 * (q : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  apply add_le_add_right
  rw [← mul_div_assoc]
  exact hstep

private theorem logWeight_at_positive (v : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    logWeight (2 - (v : ℂ) * Complex.I) k x =
      Complex.exp ((v : ℂ) * Complex.I * (Real.log x : ℂ)) *
        (Real.log x : ℂ) ^ k / (x : ℂ) ^ 2 := by
  let y : ℂ := Real.log x
  have hexp : Complex.exp y = (x : ℂ) := by
    rw [show y = ((Real.log x : ℝ) : ℂ) from rfl, ← Complex.ofReal_exp, Real.exp_log hx]
  unfold logWeight laplaceKernel
  change Complex.exp (-(2 - (v : ℂ) * Complex.I) * y) * y ^ k = _
  rw [show -(2 - (v : ℂ) * Complex.I) * y =
    (v : ℂ) * Complex.I * y + -(y + y) by ring, Complex.exp_add, Complex.exp_neg,
    Complex.exp_add, hexp, pow_two]
  ring

theorem periodicCoefficientEstimate : PeriodicCoefficientEstimate := by
  refine ⟨3, by norm_num, ?_⟩
  intro q _ η v k
  let a : ℂ := 2 - (v : ℂ) * Complex.I
  have ha : a.re = 2 := by simp [a, Complex.sub_re, Complex.mul_re]
  have ha' : 1 < a.re := by rw [ha]; norm_num
  have haNorm : ‖a‖ ≤ 2 + |v| := by
    simpa [a, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sub_le (2 : ℂ) ((v : ℂ) * Complex.I)
  let b := periodMean η
  let T := ∫ x in Ioi (1 : ℝ), logWeightDeriv a k x * discrepancy η x
  let F : ℂ := k.factorial
  have hF : F ≠ 0 := by dsimp [F]; exact_mod_cast k.factorial_ne_zero
  have heq :
      PowerSeries.coeff k (SexticSeriesSpec.characterSeries η v) -
        b / (1 - (v : ℂ) * Complex.I) ^ (k + 1) = (b * logWeight a k 1 - T) / F := by
    have hcoeff : PowerSeries.coeff k (SexticSeriesSpec.characterSeries η v) =
        (∑' n : ℕ, logWeight a k (n + 1 : ℕ) * η ((n + 1 : ℕ) : ZMod q)) / F := by
      unfold SexticSeriesSpec.characterSeries
      rw [PowerSeries.coeff_mk]
      congr 1
      apply tsum_congr
      intro n
      dsimp only
      rw [logWeight_at_positive v k (by positivity)]
      push_cast
      ring
    rw [hcoeff, abel_logWeight η ha' k, integral_logWeight ha' k]
    have hbase : a - 1 = 1 - (v : ℂ) * Complex.I := by dsimp [a]; ring
    rw [← hbase]
    change (b * (F / (a - 1) ^ (k + 1) + logWeight a k 1) - T) / F - _ = _
    field_simp [hF, show a - 1 ≠ 0 from fun h => by
      have hh := congrArg Complex.re h
      norm_num [Complex.sub_re, ha] at hh]
    ring
  rw [heq, norm_div]
  have hFNorm : ‖F‖ = (k.factorial : ℝ) := Complex.norm_natCast _
  rw [hFNorm]
  have hFPos : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hboundary : ‖b * logWeight a k 1‖ ≤ (k.factorial : ℝ) * (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => simpa [logWeight, laplaceKernel] using norm_periodMean η
    | succ k => simp [logWeight, laplaceKernel, pow_succ]
  apply (div_le_iff₀ hFPos).2
  refine (norm_sub_le _ _).trans
    ((add_le_add hboundary (norm_integral_discrepancy_mul η ha k)).trans ?_)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqv : 1 + (q : ℝ) * (‖a‖ + 2) ≤ 3 * (q : ℝ) * (3 + |v|) := by
    calc
      _ ≤ 1 + (q : ℝ) * (4 + |v|) := by
        have hh : ‖a‖ + 2 ≤ 4 + |v| := by linarith only [haNorm]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q)) 1
      _ ≤ (q : ℝ) * (5 + |v|) := by linarith only [hq]
      _ ≤ (q : ℝ) * (3 * (3 + |v|)) :=
        mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg v]) (Nat.cast_nonneg q)
      _ = _ := by ring
  rw [show 2 ^ (k + 1) = 2 ^ k * (2 : ℝ) from pow_succ _ _, one_div, inv_pow]
  rw [show (k.factorial : ℝ) * (2 ^ k)⁻¹ +
        2 * (q : ℝ) * (‖a‖ + 2) * ((k.factorial : ℝ) / (2 ^ k * 2)) =
      (1 + (q : ℝ) * (‖a‖ + 2)) * ((2 ^ k)⁻¹ * (k.factorial : ℝ)) by
    rw [div_eq_mul_inv, mul_inv]; ring]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hqv (by positivity)

theorem nonexceptionalCoeffNorm : NonexceptionalCoeffNorm :=
  norm_from_coefficient_estimate periodicCoefficientEstimate
end
end OrdinaryV89.SexticPeriodic
